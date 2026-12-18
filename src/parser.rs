// Copyright 2023 Datafuse Labs.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

use std::borrow::Cow;

use super::error::Error;
use super::error::ParseErrorCode;
use super::error::Result;
use super::number::Number;
use super::util::append_or_restore;
use super::util::parse_string_with;
use super::util::Escapes;
use super::value::Object;
use super::value::Value;

use crate::core::ArrayFrame;
use crate::core::JsonbTextWriter;
use crate::core::NodeId;
use crate::core::ObjectFrame;
use crate::core::TapeText;
#[cfg(feature = "arbitrary_precision")]
use crate::Decimal128;
#[cfg(feature = "arbitrary_precision")]
use crate::Decimal256;
#[cfg(feature = "arbitrary_precision")]
use crate::Decimal64;
use crate::OwnedJsonb;
use crate::RawJsonb;
#[cfg(feature = "arbitrary_precision")]
use ethnum::i256;

use crate::constants::enter_container;
use crate::constants::MAX_DECIMAL128_PRECISION;
use crate::constants::MAX_DECIMAL256_PRECISION;
#[cfg(feature = "arbitrary_precision")]
use crate::constants::MAX_DECIMAL64_PRECISION;

#[cfg(feature = "arbitrary_precision")]
use crate::constants::DECIMAL128_MAX;
#[cfg(feature = "arbitrary_precision")]
use crate::constants::DECIMAL128_MIN;
#[cfg(feature = "arbitrary_precision")]
use crate::constants::DECIMAL64_MAX;
#[cfg(feature = "arbitrary_precision")]
use crate::constants::DECIMAL64_MIN;

use crate::constants::INT64_MAX;
use crate::constants::INT64_MIN;
use crate::constants::UINT64_MAX;
use crate::constants::UINT64_MIN;

// JSON literal constants
const NULL_LOWERCASE: [u8; 4] = *b"null";
const NULL_UPPERCASE: [u8; 4] = *b"NULL";
const TRUE_LOWERCASE: [u8; 4] = *b"true";
const TRUE_UPPERCASE: [u8; 4] = *b"TRUE";
const FALSE_LOWERCASE: [u8; 5] = *b"false";
const FALSE_UPPERCASE: [u8; 5] = *b"FALSE";

const NAN_LOWERCASE: [u8; 3] = *b"nan";
const NAN_UPPERCASE: [u8; 3] = *b"NAN";
const UNDEFINED_LOWERCASE: [u8; 9] = *b"undefined";
const UNDEFINED_UPPERCASE: [u8; 9] = *b"UNDEFINED";
const INFINITY_LOWERCASE: [u8; 8] = *b"infinity";
const INFINITY_UPPERCASE: [u8; 8] = *b"INFINITY";

#[cfg(feature = "arbitrary_precision")]
static POWER_TABLE: std::sync::LazyLock<[i256; 39]> = std::sync::LazyLock::new(|| {
    [
        i256::from(1_i128),
        i256::from(10_i128),
        i256::from(100_i128),
        i256::from(1000_i128),
        i256::from(10000_i128),
        i256::from(100000_i128),
        i256::from(1000000_i128),
        i256::from(10000000_i128),
        i256::from(100000000_i128),
        i256::from(1000000000_i128),
        i256::from(10000000000_i128),
        i256::from(100000000000_i128),
        i256::from(1000000000000_i128),
        i256::from(10000000000000_i128),
        i256::from(100000000000000_i128),
        i256::from(1000000000000000_i128),
        i256::from(10000000000000000_i128),
        i256::from(100000000000000000_i128),
        i256::from(1000000000000000000_i128),
        i256::from(10000000000000000000_i128),
        i256::from(100000000000000000000_i128),
        i256::from(1000000000000000000000_i128),
        i256::from(10000000000000000000000_i128),
        i256::from(100000000000000000000000_i128),
        i256::from(1000000000000000000000000_i128),
        i256::from(10000000000000000000000000_i128),
        i256::from(100000000000000000000000000_i128),
        i256::from(1000000000000000000000000000_i128),
        i256::from(10000000000000000000000000000_i128),
        i256::from(100000000000000000000000000000_i128),
        i256::from(1000000000000000000000000000000_i128),
        i256::from(10000000000000000000000000000000_i128),
        i256::from(100000000000000000000000000000000_i128),
        i256::from(1000000000000000000000000000000000_i128),
        i256::from(10000000000000000000000000000000000_i128),
        i256::from(100000000000000000000000000000000000_i128),
        i256::from(1000000000000000000000000000000000000_i128),
        i256::from(10000000000000000000000000000000000000_i128),
        i256::from(100000000000000000000000000000000000000_i128),
    ]
});

/// A scalar other than a string that [`Parser`] passes to its [`Sink`];
/// strings go through [`Sink::input_text`] and [`Sink::escaped_text`].
#[derive(Debug)]
enum Scalar {
    Null,
    Bool(bool),
    Number(Number),
}

/// The binary `JSONB` contains three parts, `Header`, `JEntry` and `RawData`.
/// This structure can be nested. Each group of structures starts with a `Header`.
/// The upper-level `Value` will store the `Header` length or offset of
/// the lower-level `Value`.
///
/// `Header` stores the type of the `Value`, include `Array`, `Object` and `Scalar`,
/// `Scalar` has only one `Value`, and a corresponding `JEntry`.
/// `Array` and `Object` are nested type, they have multiple lower-level `Values`.
/// So the `Header` also stores the number of lower-level `Values`.
///
/// `JEntry` stores the types of `Scalar Value`, including `Null`, `True`, `False`,
/// `Number`, `String` and `Container`. They have three different decode methods.
/// 1. `Null`, `True` and `False` can be obtained by `JEntry`, no extra work required.
/// 2. `Number` and `String` has related `RawData`, `JEntry` store the length
///    or offset of this data, the `Value` can be read out and then decoded.
/// 3. `Container` is actually a nested `Array` or `Object` with the same structure,
///    `JEntry` store the length or offset of the lower-level `Header`,
///    from where the same decode process can begin.
///
///    `RawData` is the encoded `Value`.
///    `Number` is a variable-length `Decimal`, store both int and float value.
///    `String` is the original string, can be borrowed directly without extra decode.
///    `Array` and `Object` is a lower-level encoded `JSONB` value.
///    The upper-level doesn't care about the specific content.
///    Decode can be executed recursively.
///
///    Decode `JSONB` Value from binary bytes.
pub fn from_slice(buf: &[u8]) -> Result<Value<'_>> {
    match RawJsonb::new(buf).to_value() {
        Ok(value) => Ok(value),
        // Valid JSONB nested too deeply would otherwise surface as a syntax
        // error from parsing the bytes as JSON text.
        Err(Error::RecursionLimitExceeded) => Err(Error::RecursionLimitExceeded),
        // for compatible with the first version of `JSON` text, parse it again
        Err(_) => parse_value(buf),
    }
}

/// Parse JSON text to JSONB Value with extended mode.
/// The parser will follow extended JSON syntax rules like leading plus signs,
/// multiple leading zeros, decimal points without digits, and empty array elements.
/// Numeric values are preferentially parsed as decimal values to ensure that precision is not lost.
///
/// This is `ParseOptions::new().parse_value(buf)`; see [`ParseOptions`] for
/// standard syntax and other options.
pub fn parse_value(buf: &[u8]) -> Result<Value<'_>> {
    ParseOptions::new().parse_value(buf)
}

/// Parse JSON text to JSONB Value with standard mode.
/// The parser will follow standard JSON syntax rules.
#[deprecated(
    since = "0.6.0",
    note = "use `ParseOptions::new().standard_mode(true).parse_value(buf)`"
)]
pub fn parse_value_standard_mode(buf: &[u8]) -> Result<Value<'_>> {
    ParseOptions::new().standard_mode(true).parse_value(buf)
}

/// Parses JSON text into an owned JSONB binary representation.
/// The parser will follow extended JSON syntax rules.
///
/// This is `ParseOptions::new().parse_owned_jsonb(buf)`; see [`ParseOptions`].
pub fn parse_owned_jsonb(buf: &[u8]) -> Result<OwnedJsonb> {
    ParseOptions::new().parse_owned_jsonb(buf)
}

/// Parses JSON text into an owned JSONB binary representation using standard JSON syntax rules.
/// The parser will follow standard JSON syntax rules.
#[deprecated(
    since = "0.6.0",
    note = "use `ParseOptions::new().standard_mode(true).parse_owned_jsonb(buf)`"
)]
pub fn parse_owned_jsonb_standard_mode(buf: &[u8]) -> Result<OwnedJsonb> {
    ParseOptions::new()
        .standard_mode(true)
        .parse_owned_jsonb(buf)
}

/// Parses JSON text into a provided buffer as JSONB binary representation.
/// The parser will follow extended JSON syntax rules.
///
/// This is `ParseOptions::new().parse_owned_jsonb_with_buf(buf, result_buf)`;
/// see [`ParseOptions`].
pub fn parse_owned_jsonb_with_buf(buf: &[u8], result_buf: &mut Vec<u8>) -> Result<()> {
    ParseOptions::new().parse_owned_jsonb_with_buf(buf, result_buf)
}

/// Parses JSON text into a provided buffer as JSONB binary representation using standard JSON syntax rules.
/// The parser will follow standard JSON syntax rules.
#[deprecated(
    since = "0.6.0",
    note = "use `ParseOptions::new().standard_mode(true).parse_owned_jsonb_with_buf(buf, result_buf)`"
)]
pub fn parse_owned_jsonb_standard_mode_with_buf(
    buf: &[u8],
    result_buf: &mut Vec<u8>,
) -> Result<()> {
    ParseOptions::new()
        .standard_mode(true)
        .parse_owned_jsonb_with_buf(buf, result_buf)
}

/// Options for parsing JSON text.
///
/// [`ParseOptions::new`] selects extended syntax with every option off, as
/// [`parse_value`], [`parse_owned_jsonb`] and [`parse_owned_jsonb_with_buf`]
/// use. Each setter turns one option on or off.
///
/// Syntax errors count bytes in the original input, starting at 1 (not Unicode
/// characters or columns). At end of input the position is the input length,
/// or 0 for empty input.
///
/// # Examples
///
/// ```
/// use jsonb::ParseOptions;
///
/// let options = ParseOptions::new()
///     .standard_mode(true)
///     .reject_out_of_range_numbers(true);
/// assert!(options.parse_value(b"18446744073709551615").is_ok());
/// assert!(options.parse_value(b"18446744073709551616").is_err());
/// ```
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ParseOptions {
    standard_mode: bool,
    reject_out_of_range_numbers: bool,
    allow_duplicate_keys: bool,
}

impl ParseOptions {
    /// Extended JSON syntax with every option off. Same as `default()`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Sets whether to follow standard JSON syntax (RFC 8259) instead of
    /// extended syntax. Off by default.
    ///
    /// Extended syntax also accepts leading plus signs, leading zeros, decimal
    /// points without digits, `NaN`, `Infinity` and `inf`, literals in any
    /// case, hexadecimal numbers, single quoted strings, the `\'` escape,
    /// unquoted object keys, empty array elements, a comma after the last
    /// member of an object, and `undefined`, which like an empty array
    /// element is null. It stores numbers that fit as decimals with
    /// `arbitrary_precision`.
    #[must_use]
    pub fn standard_mode(mut self, standard: bool) -> Self {
        self.standard_mode = standard;
        self
    }

    /// Sets whether numbers that would be stored as a different value fail to
    /// parse instead. Off by default.
    ///
    /// Such numbers are integers outside the `i64` and `u64` ranges, which
    /// otherwise become the nearest `f64`, and numbers beyond the `f64` range,
    /// which otherwise become infinity. They fail with an `invalid number`
    /// syntax error at the end of the number. In extended syntax with the
    /// `arbitrary_precision` feature, integers of up to 76 digits are stored
    /// exactly as decimals, so only longer ones fail. Fractions and exponents
    /// within the `f64` range still round to the nearest `f64`, and the
    /// `Infinity` literal of extended syntax is still accepted.
    #[must_use]
    pub fn reject_out_of_range_numbers(mut self, reject: bool) -> Self {
        self.reject_out_of_range_numbers = reject;
        self
    }

    /// Sets whether an object may repeat a key, keeping the value that comes
    /// last. Off by default, where a repeated key fails with a `duplicate
    /// object attribute` syntax error.
    #[must_use]
    pub fn allow_duplicate_keys(mut self, allow: bool) -> Self {
        self.allow_duplicate_keys = allow;
        self
    }

    /// Parses JSON text to a JSONB `Value`.
    pub fn parse_value<'a>(&self, buf: &'a [u8]) -> Result<Value<'a>> {
        Parser::with_options(buf, *self).parse(&mut ValueSink)
    }

    /// Parses JSON text into an owned JSONB binary representation.
    pub fn parse_owned_jsonb(&self, buf: &[u8]) -> Result<OwnedJsonb> {
        let mut result_buf = Vec::new();
        self.parse_owned_jsonb_with_buf(buf, &mut result_buf)?;
        Ok(OwnedJsonb::new(result_buf))
    }

    /// Parses JSON text into `result_buf` as JSONB binary representation.
    pub fn parse_owned_jsonb_with_buf(&self, buf: &[u8], result_buf: &mut Vec<u8>) -> Result<()> {
        append_or_restore(result_buf, |out| {
            let mut sink = JsonbSink(JsonbTextWriter::new(out, buf));
            let value = Parser::with_options(buf, *self).parse(&mut sink)?;
            sink.0.finish(value)
        })
    }
}

/// JSON parser with optimized parsing strategies.
///
/// This parser implements both standard JSON parsing and an extended syntax with additional features.
/// It uses a single-pass approach for better performance and provides detailed error reporting.
struct Parser<'a> {
    /// Input buffer containing the JSON text to parse
    buf: &'a [u8],
    /// Current position in the buffer
    idx: usize,
    /// Whether to follow standard JSON syntax instead of extended syntax
    standard_mode: bool,
    /// Number of arrays and objects currently being parsed
    depth: usize,
    /// Whether numbers that would be stored as a different value fail to parse
    reject_out_of_range_numbers: bool,
    /// Whether an object may repeat a key, keeping the last value
    allow_duplicate_keys: bool,
}

impl<'a> Parser<'a> {
    fn with_options(buf: &'a [u8], options: ParseOptions) -> Self {
        Self {
            buf,
            idx: 0,
            standard_mode: options.standard_mode,
            depth: 0,
            reject_out_of_range_numbers: options.reject_out_of_range_numbers,
            allow_duplicate_keys: options.allow_duplicate_keys,
        }
    }

    /// The error for a number that would be stored as a different value,
    /// if [`ParseOptions::reject_out_of_range_numbers`] is set.
    #[inline]
    fn check_number_in_range(&self, out_of_range: bool) -> Result<()> {
        if out_of_range && self.reject_out_of_range_numbers {
            return Err(self.error(ParseErrorCode::InvalidNumberValue));
        }
        Ok(())
    }

    /// Parse a complete JSON document from the input buffer into `sink`.
    fn parse<S: Sink<'a>>(&mut self, sink: &mut S) -> Result<S::Value> {
        let value = if self.standard_mode {
            self.parse_value::<S, true>(sink)?
        } else {
            self.parse_value::<S, false>(sink)?
        };

        self.skip_unused();
        if self.idx < self.buf.len() {
            self.step();
            return Err(self.error(ParseErrorCode::UnexpectedTrailingCharacters));
        }
        Ok(value)
    }

    /// Parse a JSON value: in standard mode following strict JSON syntax
    /// rules as RFC 8259, otherwise with more lenient syntax rules.
    ///
    /// Inlined into the loops of `parse_array` and `parse_object`, which are
    /// not, so that a scalar element does not cost a call.
    #[inline(always)]
    fn parse_value<S: Sink<'a>, const STANDARD: bool>(&mut self, sink: &mut S) -> Result<S::Value> {
        self.skip_unused();
        let scalar = if STANDARD {
            let c = self.next()?;
            match c {
                b'n' => self.parse_standard_json_null()?,
                b't' => self.parse_standard_json_true()?,
                b'f' => self.parse_standard_json_false()?,
                b'0'..=b'9' | b'-' => self.parse_standard_json_number()?,
                b'"' => return self.parse_standard_json_string(sink),
                b'[' => return self.parse_array::<S, STANDARD>(sink),
                b'{' => return self.parse_object::<S, STANDARD>(sink),
                _ => {
                    self.step();
                    return Err(self.error(ParseErrorCode::ExpectedSomeValue));
                }
            }
        } else {
            // Parse empty string to Null value
            let Ok(c) = self.next() else {
                return Ok(sink.scalar(Scalar::Null));
            };
            match c {
                b'n' | b'N' => self.parse_json_null_or_nan()?,
                b't' | b'T' => self.parse_json_true()?,
                b'f' | b'F' => self.parse_json_false()?,
                b'i' | b'I' => self.parse_json_infinity()?,
                b'u' | b'U' => self.parse_json_undefined()?,
                b'0'..=b'9' | b'-' | b'+' | b'.' => self.parse_json_number()?,
                b'"' | b'\'' => return self.parse_json_string(sink),
                b'[' => return self.parse_array::<S, STANDARD>(sink),
                b'{' => return self.parse_object::<S, STANDARD>(sink),
                _ => {
                    self.step();
                    return Err(self.error(ParseErrorCode::ExpectedSomeValue));
                }
            }
        };
        Ok(sink.scalar(scalar))
    }

    #[inline]
    fn next(&mut self) -> Result<u8> {
        match self.buf.get(self.idx) {
            Some(c) => Ok(*c),
            None => Err(self.error(ParseErrorCode::InvalidEOF)),
        }
    }

    #[inline]
    fn must_is(&mut self, c: &u8) -> Result<()> {
        match self.buf.get(self.idx) {
            Some(v) => {
                self.step();
                if v == c {
                    Ok(())
                } else {
                    Err(self.error(ParseErrorCode::ExpectedSomeIdent))
                }
            }
            None => Err(self.error(ParseErrorCode::InvalidEOF)),
        }
    }

    #[inline]
    fn must_either(&mut self, c1: &u8, c2: &u8) -> Result<u8> {
        match self.buf.get(self.idx) {
            Some(v) => {
                self.step();
                if v == c1 || v == c2 {
                    Ok(*v)
                } else {
                    Err(self.error(ParseErrorCode::ExpectedSomeIdent))
                }
            }
            None => Err(self.error(ParseErrorCode::InvalidEOF)),
        }
    }

    #[inline]
    fn check_next(&mut self, c: &u8) -> bool {
        if let Some(v) = self.buf.get(self.idx) {
            if v == c {
                return true;
            }
        }
        false
    }

    #[inline]
    fn check_next_either(&mut self, c1: &u8, c2: &u8) -> Option<u8> {
        if let Some(v) = self.buf.get(self.idx) {
            if v == c1 || v == c2 {
                return Some(*v);
            }
        }
        None
    }

    #[inline]
    fn check_digit(&mut self) -> Option<u8> {
        if let Some(v) = self.buf.get(self.idx) {
            if v.is_ascii_digit() {
                let digit = v - b'0';
                return Some(digit);
            }
        }
        None
    }

    /// Steps over ASCII digits, eight at a time while it can, and returns
    /// how many there were.
    #[inline]
    fn step_digits(&mut self) -> usize {
        let start = self.idx;
        while let Some(chunk) = self.buf.get(self.idx..self.idx + 8) {
            if !are_eight_digits(u64::from_le_bytes(chunk.try_into().unwrap())) {
                break;
            }
            self.step_by(8);
        }
        while let Some(v) = self.buf.get(self.idx) {
            if !v.is_ascii_digit() {
                break;
            }
            self.step();
        }
        self.idx - start
    }

    #[inline]
    fn step_hexdigits(&mut self) -> usize {
        let mut len = 0;
        while let Some(v) = self.buf.get(self.idx) {
            if !v.is_ascii_hexdigit() {
                break;
            }
            len += 1;
            self.step();
        }
        len
    }

    #[inline]
    fn step(&mut self) {
        self.idx += 1;
    }

    #[inline]
    fn step_by(&mut self, n: usize) {
        self.idx += n;
    }

    fn error(&self, code: ParseErrorCode) -> Error {
        Error::Syntax(code, self.idx)
    }

    /// An unexpected byte we peeked at but haven't consumed, or EOF.
    fn error_at_next(&self, code: ParseErrorCode) -> Error {
        Error::Syntax(code, (self.idx + 1).min(self.buf.len()))
    }

    #[inline]
    fn skip_unused(&mut self) {
        // Compact text has nothing between tokens: return at once when the
        // next byte is neither whitespace, all of which is at most a space,
        // nor the backslash of a `\n`, `\r`, `\t` or `\x0C` skipped as one.
        if let Some(&c) = self.buf.get(self.idx) {
            if c > b' ' && c != b'\\' {
                return;
            }
        }
        while self.idx < self.buf.len() {
            let c = self.buf[self.idx];

            // Fast path: handle common whitespace characters
            if c.is_ascii_whitespace() {
                self.idx += 1;
                continue;
            }

            // Slow path: handle escape sequences
            if c == b'\\' && self.idx + 1 < self.buf.len() {
                let next_c = self.buf[self.idx + 1];

                // Handle simple escapes \n, \r, \t
                let simple_escape = matches!(next_c, b'n' | b'r' | b't');
                if simple_escape {
                    self.idx += 2;
                    continue;
                }

                // Handle \x0C escape
                let hex_escape = self.idx + 3 < self.buf.len()
                    && next_c == b'x'
                    && self.buf[self.idx + 2] == b'0'
                    && self.buf[self.idx + 3] == b'C';
                if hex_escape {
                    self.idx += 4;
                    continue;
                }
            }

            break;
        }
    }

    /// Parse a JSON null literal in standard mode
    #[inline]
    fn parse_standard_json_null(&mut self) -> Result<Scalar> {
        for v in NULL_LOWERCASE.iter() {
            self.must_is(v)?;
        }
        Ok(Scalar::Null)
    }

    /// Parse a JSON null or NaN literal in extended mode with case-insensitivity
    #[inline]
    fn parse_json_null_or_nan(&mut self) -> Result<Scalar> {
        // The bytes of the literal that an attempt matched before it failed
        // at `idx`: a mismatch has stepped over the byte that differs, the
        // end of the input has not.
        let matched = |err: &Error, idx: usize| {
            idx - usize::from(!matches!(err, Error::Syntax(ParseErrorCode::InvalidEOF, _)))
        };
        let start = self.idx;
        let null_err = match self.parse_json_null() {
            Ok(null) => return Ok(null),
            Err(err) => err,
        };
        let null_matched = matched(&null_err, self.idx);
        self.idx = start;
        // Neither literal: report the one that matched further, so that a
        // truncated `nul` ends the input rather than differs from `NaN`.
        self.parse_json_nan().map_err(|nan_err| {
            if matched(&nan_err, self.idx) > null_matched {
                nan_err
            } else {
                null_err
            }
        })
    }

    /// Parse a JSON null literal in extended mode with case-insensitivity
    /// Accepts any case variation of "null" (e.g., "Null", "NULL", "nUlL").
    #[inline]
    fn parse_json_null(&mut self) -> Result<Scalar> {
        for (v1, v2) in NULL_LOWERCASE.iter().zip(NULL_UPPERCASE.iter()) {
            self.must_either(v1, v2)?;
        }
        Ok(Scalar::Null)
    }

    /// Parse a JSON true literal in standard mode
    #[inline]
    fn parse_standard_json_true(&mut self) -> Result<Scalar> {
        for v in TRUE_LOWERCASE.iter() {
            self.must_is(v)?;
        }
        Ok(Scalar::Bool(true))
    }

    /// Parse a JSON true literal in extended mode with case-insensitivity
    /// Accepts any case variation of "true" (e.g., "True", "TRUE", "tRuE").
    #[inline]
    fn parse_json_true(&mut self) -> Result<Scalar> {
        for (v1, v2) in TRUE_LOWERCASE.iter().zip(TRUE_UPPERCASE.iter()) {
            self.must_either(v1, v2)?;
        }
        Ok(Scalar::Bool(true))
    }

    /// Parse a JSON false literal in standard mode
    #[inline]
    fn parse_standard_json_false(&mut self) -> Result<Scalar> {
        for v in FALSE_LOWERCASE.iter() {
            self.must_is(v)?;
        }
        Ok(Scalar::Bool(false))
    }

    /// Parse a JSON false literal in extended mode with case-insensitivity
    /// Accepts any case variation of "false" (e.g., "False", "FALSE", "fAlSe").
    #[inline]
    fn parse_json_false(&mut self) -> Result<Scalar> {
        for (v1, v2) in FALSE_LOWERCASE.iter().zip(FALSE_UPPERCASE.iter()) {
            self.must_either(v1, v2)?;
        }
        Ok(Scalar::Bool(false))
    }

    /// Parse a JSON infinity literal in extended mode with case-insensitivity
    /// Accepts any case variation of "infinity" (e.g., "Infinity", "INFINITY")
    /// and of its short form "inf".
    #[inline]
    fn parse_json_infinity(&mut self) -> Result<Scalar> {
        const SHORT_LEN: usize = "inf".len();
        let letters = INFINITY_LOWERCASE.iter().zip(INFINITY_UPPERCASE.iter());
        for (i, (v1, v2)) in letters.enumerate() {
            // After `inf`, an `i` goes on to `infinity`; any other byte ends
            // the literal.
            if i == SHORT_LEN && self.check_next_either(v1, v2).is_none() {
                break;
            }
            self.must_either(v1, v2)?;
        }
        Ok(Scalar::Number(Number::Float64(f64::INFINITY)))
    }

    /// Parse the `undefined` literal of extended mode, in any case. JSONB has
    /// no undefined value, so it is null, as an empty array element is.
    #[inline]
    fn parse_json_undefined(&mut self) -> Result<Scalar> {
        for (v1, v2) in UNDEFINED_LOWERCASE.iter().zip(UNDEFINED_UPPERCASE.iter()) {
            self.must_either(v1, v2)?;
        }
        Ok(Scalar::Null)
    }

    /// Parse a JSON NaN literal in extended mode with case-insensitivity
    /// Accepts any case variation of "NaN" (e.g., "nan", "NAN").
    #[inline]
    fn parse_json_nan(&mut self) -> Result<Scalar> {
        for (v1, v2) in NAN_LOWERCASE.iter().zip(NAN_UPPERCASE.iter()) {
            self.must_either(v1, v2)?;
        }
        Ok(Scalar::Number(Number::Float64(f64::NAN)))
    }

    /// Parse JSON numbers in standard mode
    ///
    /// This function implements strict parsing according to the standard JSON specification:
    /// 1. No leading plus sign (e.g., `+123`)
    /// 2. No multiple leading zeros (e.g., `000123`)
    /// 3. Decimal point must have digits on both sides (no `.123` or `123.`)
    /// 4. Exponent part must have digits
    ///
    /// Parsing strategy:
    /// 1. First try to parse as integer (i64/u64)
    /// 2. If it contains decimal point or exponent, parse as floating point (f64)
    ///
    /// See [`ParseOptions::reject_out_of_range_numbers`] for the numbers it
    /// may reject.
    fn parse_standard_json_number(&mut self) -> Result<Scalar> {
        let start_idx = self.idx;

        let mut negative = false;
        let mut has_fraction = false;
        let mut has_exponent = false;

        if self.check_next(&b'-') {
            negative = true;
            self.step();
        }
        // The integer part; up to 19 digits fit in a `u64`.
        let mut int_value = 0_u64;
        let mut int_digits = 0_usize;
        if self.check_next(&b'0') {
            self.step();
            int_digits = 1;
            if self.check_digit().is_some() {
                self.step();
                return Err(self.error(ParseErrorCode::InvalidNumberValue));
            }
        } else {
            while let Some(digit) = self.check_digit() {
                if int_digits < 19 {
                    int_value = int_value * 10 + u64::from(digit);
                }
                int_digits += 1;
                self.step();
            }
            if int_digits == 0 {
                return Err(self.error_at_next(ParseErrorCode::InvalidNumberValue));
            }
        }
        // An integer that fits in a `u64` or an `i64`, as `parse::<u64>` or
        // `parse::<i64>` below would read it; `-0` is an `Int64`.
        if int_digits <= 19
            && (!negative || int_value <= 1 << 63)
            && !has_fraction_or_exponent(self.buf.get(self.idx))
        {
            return Ok(Scalar::Number(if negative {
                Number::Int64((int_value as i64).wrapping_neg())
            } else {
                Number::UInt64(int_value)
            }));
        }
        if self.check_next(&b'.') {
            has_fraction = true;
            self.step();
            let len = self.step_digits();
            if len == 0 {
                return Err(self.error_at_next(ParseErrorCode::InvalidNumberValue));
            }
        }
        if self.check_next_either(&b'E', &b'e').is_some() {
            has_exponent = true;
            self.step();
            if self.check_next_either(&b'+', &b'-').is_some() {
                self.step();
            }
            let len = self.step_digits();
            if len == 0 {
                return Err(self.error_at_next(ParseErrorCode::InvalidNumberValue));
            }
        }
        // SAFETY: Every byte in `start_idx..self.idx` was accepted above as an ASCII
        // sign, digit, decimal point, or exponent marker, so the range is valid UTF-8.
        let s = unsafe { std::str::from_utf8_unchecked(&self.buf[start_idx..self.idx]) };

        if !has_fraction && !has_exponent {
            if !negative {
                if let Ok(v) = s.parse::<u64>() {
                    return Ok(Scalar::Number(Number::UInt64(v)));
                }
            } else if let Ok(v) = s.parse::<i64>() {
                return Ok(Scalar::Number(Number::Int64(v)));
            }
            self.check_number_in_range(true)?;
        }

        match fast_float2::parse::<f64, _>(s) {
            Ok(v) => {
                self.check_number_in_range(v.is_infinite())?;
                Ok(Scalar::Number(Number::Float64(v)))
            }
            Err(_) => Err(self.error(ParseErrorCode::InvalidNumberValue)),
        }
    }

    /// Parse extended JSON numbers (supporting non-standard syntax)
    ///
    /// This function implements a high-performance JSON number parsing algorithm with extended syntax:
    /// 1. Support for leading plus sign (e.g., `+123`)
    /// 2. Support for multiple leading zeros (e.g., `000123`)
    /// 3. Support for decimal point without digits on either side (e.g., `.123` or `123.`)
    /// 4. Support for special values like `NaN`, `Infinity`, and `-Infinity` (case-insensitive)
    /// 5. Support for hexadecimal notation with optional fractional part (e.g., `0xFF`, `0x1A.B`)
    ///
    /// Zero-allocation parsing strategy:
    /// 1. Uses direct digit accumulation without intermediate string conversions
    /// 2. For standard numeric types (Int64/UInt64), directly builds the value during parsing
    /// 3. For decimal types (requires `arbitrary_precision` feature), tracks scale and precision during the single-pass parse
    /// 4. For hexadecimal numbers, uses specialized parsing with support for fractional parts
    /// 5. Falls back to Float64 parsing only when necessary
    ///
    /// This implementation prioritizes performance through:
    /// - Single-pass approach with minimal branching
    /// - Avoiding heap allocations and string conversions
    /// - Optimized handling of common number formats
    /// - Specialized handling for extended syntax elements
    fn parse_json_number(&mut self) -> Result<Scalar> {
        // Store the starting position for potential fallback parsing
        let start_idx = self.idx;

        let mut negative = false;
        let mut leading_zeros = 0;

        // Handle sign prefix (+ or -), extending JSON to support leading plus sign
        let c = self.next()?;
        if c == b'-' {
            negative = true;
            self.step();
        } else if c == b'+' {
            // Extended syntax: Support for leading plus sign
            self.step();
        }

        // Extended syntax: Support for multiple leading zeros (e.g., 000123)
        loop {
            if self.check_next(&b'0') {
                leading_zeros += 1;
                self.step();
            } else {
                break;
            }
        }

        // Initialize parsing state
        let mut hi_value: i128; // Stores high digits (for large values)
        let mut lo_value = 0_i128; // Stores low digits (for very large values)
        let mut scale = 0_u32; // Tracks decimal places
        let mut precision = 0; // Count of significant digits
        let mut has_fraction = false; // Whether the number has an fraction part
        let mut has_exponent = false; // Whether the number has an exponent part

        // The first 19 digits fit in a `u64`, which is cheaper to accumulate
        // than the `i128` below; the loop below goes on from where this stops.
        let mut fast_value = 0_u64;
        while precision < 19 {
            match self.buf.get(self.idx) {
                Some(&c) if c.is_ascii_digit() => {
                    fast_value = fast_value * 10 + u64::from(c - b'0');
                    precision += 1;
                    if has_fraction {
                        scale += 1;
                    }
                }
                Some(b'.') if !has_fraction => has_fraction = true,
                _ => break,
            }
            self.step();
        }
        hi_value = fast_value as i128;

        // An integer of up to 18 digits ends here unless an exponent or a
        // hexadecimal `x` follows; it is returned as the code below would.
        if precision < 19
            && (precision > 0 || leading_zeros > 0)
            && !has_fraction
            && !matches!(
                self.buf.get(self.idx),
                Some(b'e' | b'E' | b'x' | b'X' | b'0'..=b'9' | b'.')
            )
        {
            return Ok(Scalar::Number(if negative && fast_value != 0 {
                Number::Int64(-(fast_value as i64))
            } else {
                Number::UInt64(fast_value)
            }));
        }

        // Parse digits, supporting up to MAX_DECIMAL256_PRECISION digits
        while precision < MAX_DECIMAL256_PRECISION {
            if let Some(digit) = self.check_digit() {
                // Parse digit and accumulate value
                // Store in hi_value or lo_value based on precision
                if precision < MAX_DECIMAL128_PRECISION {
                    // SAFETY: At most 38 decimal digits accumulate here, and
                    // 10^38 - 1 is below `i128::MAX`, so neither operation overflows.
                    hi_value = unsafe { hi_value.unchecked_mul(10_i128) };
                    // SAFETY: Same bound as above; `digit` is in `0..=9`.
                    hi_value = unsafe { hi_value.unchecked_add(digit as i128) };
                } else {
                    // SAFETY: Precision is in `38..76`, so at most 38 decimal digits
                    // accumulate here and stay below `i128::MAX`.
                    lo_value = unsafe { lo_value.unchecked_mul(10_i128) };
                    // SAFETY: Same bound as above; `digit` is in `0..=9`.
                    lo_value = unsafe { lo_value.unchecked_add(digit as i128) };
                }
                self.step();
            } else if self.check_next(&b'.') {
                // Handle decimal point - can only appear once
                if has_fraction {
                    return Err(self.error_at_next(ParseErrorCode::InvalidNumberValue));
                }
                has_fraction = true;
                self.step();
                // Continue to next iteration without incrementing precision
                continue;
            } else {
                // Not a digit or decimal point, exit the parsing loop
                break;
            }
            precision += 1;
            // Track scale (number of digits after decimal point)
            if has_fraction {
                scale += 1;
            }
        }

        // Handle numbers that exceed MAX_DECIMAL256_PRECISION
        if precision == MAX_DECIMAL256_PRECISION {
            // If we haven't seen a decimal point yet, continue parsing integer part
            if !has_fraction {
                let len = self.step_digits();
                precision += len;
                if self.check_next(&b'.') {
                    has_fraction = true;
                    self.step();
                }
            }
            // Parse fractional part if decimal point exists
            if has_fraction {
                let len = self.step_digits();
                precision += len;
                scale += len as u32;
            }
        }

        if leading_zeros == 0 && precision == 0 {
            // Handle special values
            if !has_fraction {
                if let Ok(c) = self.next() {
                    match c {
                        b'i' | b'I' => {
                            let val = self.parse_json_infinity()?;
                            if negative {
                                return Ok(Scalar::Number(Number::Float64(f64::NEG_INFINITY)));
                            } else {
                                return Ok(val);
                            }
                        }
                        b'n' | b'N' => {
                            let val = self.parse_json_nan()?;
                            if negative {
                                // `-Nan` is not allowed
                                return Err(self.error(ParseErrorCode::InvalidNumberValue));
                            } else {
                                return Ok(val);
                            }
                        }
                        _ => {}
                    }
                }
            }
            return Err(self.error_at_next(ParseErrorCode::InvalidNumberValue));
        } else if leading_zeros == 1 && precision == 0 && !has_fraction {
            // Handle hexadecimal number (0x...)
            if self.check_next_either(&b'x', &b'X').is_some() {
                self.step();

                // Mark the start position of hex digits
                let hex_start = self.idx;
                let int_len = self.step_hexdigits();
                if int_len == 0 {
                    return Err(self.error_at_next(ParseErrorCode::InvalidNumberValue));
                }

                // Check if we have a fractional part
                if self.check_next(&b'.') {
                    // Skip the decimal point
                    self.step();

                    // Mark the start of fractional digits
                    let frac_start = self.idx;
                    let frac_len = self.step_hexdigits();
                    if frac_len == 0 {
                        return Err(self.error_at_next(ParseErrorCode::InvalidNumberValue));
                    }

                    let int_str = std::str::from_utf8(&self.buf[hex_start..hex_start + int_len])
                        .map_err(|_| self.error(ParseErrorCode::InvalidNumberValue))?;
                    let frac_str =
                        std::str::from_utf8(&self.buf[frac_start..frac_start + frac_len])
                            .map_err(|_| self.error(ParseErrorCode::InvalidNumberValue))?;

                    // Parse integer part
                    let int_val = u128::from_str_radix(int_str, 16)
                        .map_err(|_| self.error(ParseErrorCode::InvalidNumberValue))?;

                    // Parse fractional part and calculate its value
                    let frac_val = u128::from_str_radix(frac_str, 16)
                        .map_err(|_| self.error(ParseErrorCode::InvalidNumberValue))?;
                    let frac_divisor = 16.0_f64.powi(frac_len as i32);

                    // Combine integer and fractional parts
                    let mut final_val = int_val as f64 + (frac_val as f64 / frac_divisor);
                    if negative {
                        final_val = -final_val;
                    }
                    return Ok(Scalar::Number(Number::Float64(final_val)));
                } else {
                    // Integer-only hex value
                    let int_str = std::str::from_utf8(&self.buf[hex_start..self.idx])
                        .map_err(|_| self.error(ParseErrorCode::InvalidNumberValue))?;

                    // Parse the hex value
                    let value = u128::from_str_radix(int_str, 16)
                        .map_err(|_| self.error(ParseErrorCode::InvalidNumberValue))?;

                    // Convert to appropriate number type based on size
                    if negative {
                        // Handle negative values
                        if value <= (i64::MAX as u128 + 1) {
                            // Negate in `i128`: `value` may be 2^63, whose
                            // `i64` cast is `i64::MIN` and cannot be negated.
                            let i_val = -(value as i128) as i64;
                            return Ok(Scalar::Number(Number::Int64(i_val)));
                        }
                        #[cfg(feature = "arbitrary_precision")]
                        {
                            // Unlike `i64`, a `Decimal128` holds 38 digits, so
                            // `-10^38` needs a `Decimal256` as `10^38` does.
                            if value <= DECIMAL128_MAX as u128 {
                                return Ok(Scalar::Number(Number::Decimal128(Decimal128 {
                                    scale: 0,
                                    value: -(value as i128),
                                })));
                            } else {
                                return Ok(Scalar::Number(Number::Decimal256(Decimal256 {
                                    scale: 0,
                                    value: i256::from(value) * -1,
                                })));
                            }
                        }
                        #[cfg(not(feature = "arbitrary_precision"))]
                        {
                            self.check_number_in_range(true)?;
                            return Ok(Scalar::Number(Number::Float64(-(value as f64))));
                        }
                    } else {
                        // Handle positive values
                        if value <= u64::MAX as u128 {
                            return Ok(Scalar::Number(Number::UInt64(value as u64)));
                        }
                        #[cfg(feature = "arbitrary_precision")]
                        {
                            if value <= DECIMAL128_MAX as u128 {
                                return Ok(Scalar::Number(Number::Decimal128(Decimal128 {
                                    scale: 0,
                                    value: value as i128,
                                })));
                            } else {
                                return Ok(Scalar::Number(Number::Decimal256(Decimal256 {
                                    scale: 0,
                                    value: i256::from(value),
                                })));
                            }
                        }
                        #[cfg(not(feature = "arbitrary_precision"))]
                        {
                            self.check_number_in_range(true)?;
                            return Ok(Scalar::Number(Number::Float64(value as f64)));
                        }
                    }
                }
            }
        }

        // Handle exponent notation (e.g., 1e10, 1.5E-7)
        if self.check_next_either(&b'E', &b'e').is_some() {
            has_exponent = true;
            self.step();
            // Handle exponent sign
            if self.check_next_either(&b'+', &b'-').is_some() {
                self.step();
            }
            // Parse exponent digits
            let len = self.step_digits();
            if len == 0 {
                return Err(self.error_at_next(ParseErrorCode::InvalidNumberValue));
            }
        }

        // If no exponent and precision is within limits, try to return the most appropriate numeric type
        if !has_exponent && precision <= MAX_DECIMAL128_PRECISION {
            let value = if negative { -hi_value } else { hi_value };

            // Try to fit the value into the most appropriate numeric type
            if scale == 0 && (UINT64_MIN..=UINT64_MAX).contains(&value) {
                return Ok(Scalar::Number(Number::UInt64(
                    u64::try_from(value).unwrap(),
                )));
            } else if scale == 0 && (INT64_MIN..=INT64_MAX).contains(&value) {
                return Ok(Scalar::Number(Number::Int64(i64::try_from(value).unwrap())));
            }
            #[cfg(feature = "arbitrary_precision")]
            {
                if (DECIMAL64_MIN..=DECIMAL64_MAX).contains(&value)
                    && precision <= MAX_DECIMAL64_PRECISION
                {
                    return Ok(Scalar::Number(Number::Decimal64(Decimal64 {
                        scale: scale as u8,
                        value: i64::try_from(value).unwrap(),
                    })));
                } else if (DECIMAL128_MIN..=DECIMAL128_MAX).contains(&value) {
                    return Ok(Scalar::Number(Number::Decimal128(Decimal128 {
                        scale: scale as u8,
                        value,
                    })));
                }
            }
        }

        // Second parsing strategy: Try to parse as i256 for very large numbers
        #[cfg(feature = "arbitrary_precision")]
        if !has_exponent && precision <= MAX_DECIMAL256_PRECISION {
            // Combine high value and low value to i256 value
            let multiplier = POWER_TABLE[precision - MAX_DECIMAL128_PRECISION];
            let mut i256_value = i256::from(hi_value) * multiplier + i256::from(lo_value);
            if negative {
                i256_value *= -1;
            }

            return Ok(Scalar::Number(Number::Decimal256(Decimal256 {
                scale: scale as u8,
                value: i256_value,
            })));
        }

        // Final fallback strategy: Parse as Float64 using fast_float2 library
        // This handles scientific notation and very large/small numbers
        // SAFETY: Hex and special-value paths return earlier; every byte left in
        // `start_idx..self.idx` is an ASCII sign, digit, decimal point, or exponent marker.
        let s = unsafe { std::str::from_utf8_unchecked(&self.buf[start_idx..self.idx]) };
        match fast_float2::parse::<f64, _>(s) {
            Ok(v) => {
                // An integer that none of the exact types above holds, with or
                // without a trailing `.`, is rounded here.
                let integer = scale == 0 && !has_exponent;
                self.check_number_in_range(integer || v.is_infinite())?;
                Ok(Scalar::Number(Number::Float64(v)))
            }
            Err(_) => Err(self.error(ParseErrorCode::InvalidNumberValue)),
        }
    }

    /// Parse a JSON string in standard mode
    ///
    /// Only supports double quotes (") as string delimiters
    /// and follows strict JSON specification.
    #[inline]
    fn parse_standard_json_string<S: Sink<'a>>(&mut self, sink: &mut S) -> Result<S::Value> {
        self.must_is(&b'"')?;
        let text = self.parse_quoted_string(sink, b'"')?;
        Ok(sink.string(text))
    }

    /// Parse a JSON string with extended syntax support
    ///
    /// Extended syntax allows both double quotes (") and single quotes (')
    /// as string delimiters, which is not allowed in standard JSON.
    #[inline]
    fn parse_json_string<S: Sink<'a>>(&mut self, sink: &mut S) -> Result<S::Value> {
        let end_quote = self.must_either(&b'"', &b'\'')?;
        let text = self.parse_quoted_string(sink, end_quote)?;
        Ok(sink.string(text))
    }

    /// Parse a quoted string with support for escape sequences
    ///
    /// Handles both forms of Unicode escape sequences, each of exactly four
    /// hex digits:
    /// - Standard: \uXXXX
    /// - Extended: \u{XXXX} (the same four digits in braces)
    ///
    /// Uses a two-pass approach for efficiency:
    /// 1. First pass: Find string boundaries and count escapes
    /// 2. Second pass: Process escapes only when necessary
    fn parse_quoted_string<S: Sink<'a>>(&mut self, sink: &mut S, end_quote: u8) -> Result<S::Text> {
        // Mark the starting position (after the opening quote)
        let start_idx = self.idx;
        let mut escapes = 0;
        // Whether the bytes scanned outside escape sequences are all ASCII.
        let mut ascii = self.skip_plain_string_bytes(end_quote);

        // First pass: Scan the string to find the end and count escape sequences
        loop {
            let c = self.next()?;
            match c {
                b'\\' => {
                    // Step over the backslash and the byte it escapes, which
                    // may be a quote. The hex digits and braces of a valid
                    // `\u` escape are plain bytes, so the string ends at the
                    // same quote; a malformed one is left to the second pass,
                    // which reports where it is.
                    self.step();
                    escapes += 1;
                    self.next()?;
                    self.step();
                    // An escape is often `\uXXXX`, or followed by another:
                    // step over the next four bytes at once when none of
                    // them ends the string or starts an escape.
                    if let Some(chunk) = self.buf.get(self.idx..self.idx + 4) {
                        let word = u64::from(u32::from_le_bytes(chunk.try_into().unwrap()));
                        if find_byte(word, end_quote) | find_byte(word, b'\\') == 0 {
                            self.step_by(4);
                        }
                    }
                }
                _ => {
                    self.step();
                    if c == end_quote {
                        break;
                    }
                    // Skip ahead after a plain byte, not after an escape
                    // sequence, which is often followed by another.
                    ascii &= c.is_ascii() & self.skip_plain_string_bytes(end_quote);
                }
            }
        }

        // Get the string data (excluding quotes)
        let data = &self.buf[start_idx..self.idx - 1];

        // Second pass: Process the string based on whether it contains escape sequences
        if escapes > 0 {
            // The sink decodes the escapes into a buffer of its own.
            let len = self.idx - 1 - start_idx - escapes;
            let mut idx = start_idx;
            let escapes = if self.standard_mode {
                Escapes::Standard
            } else {
                Escapes::Extended
            };
            return sink.escaped_text(data, len, escapes, &mut idx);
        }
        let text = if ascii {
            // SAFETY: Without escapes, every byte of `data` was scanned above
            // and is ASCII, so it is valid UTF-8.
            unsafe { std::str::from_utf8_unchecked(data) }
        } else {
            source_str(data, start_idx)?
        };
        Ok(sink.input_text(start_idx, text))
    }

    /// Steps over the bytes of a string up to the next `end_quote` or
    /// backslash, and returns whether they are all ASCII.
    ///
    /// Most strings end within a few bytes, so the first 32 bytes are read
    /// eight at a time as a `u64`; [`find_string_end`] reads the rest of a
    /// longer run with SIMD, which costs more to start.
    #[inline(always)]
    fn skip_plain_string_bytes(&mut self, end_quote: u8) -> bool {
        const HIGH_BITS: u64 = 0x8080_8080_8080_8080;
        let mut ascii = true;
        for _ in 0..4 {
            let Some(chunk) = self.buf.get(self.idx..self.idx + 8) else {
                return ascii;
            };
            let word = u64::from_le_bytes(chunk.try_into().unwrap());
            let found = find_byte(word, end_quote) | find_byte(word, b'\\');
            if found != 0 {
                // The lowest bit found is in the first matching byte.
                let skipped = (found.trailing_zeros() / 8) as usize;
                let skipped_bits = (1_u64 << (skipped * 8)) - 1;
                ascii &= word & skipped_bits & HIGH_BITS == 0;
                self.step_by(skipped);
                return ascii;
            }
            ascii &= word & HIGH_BITS == 0;
            self.step_by(8);
        }
        let (len, rest_ascii) = find_string_end(&self.buf[self.idx..], end_quote);
        self.step_by(len);
        ascii & rest_ascii
    }

    /// Parse an unquoted string literal for object keys
    ///
    /// Extended syntax feature that allows object keys without quotes.
    ///
    /// Restrictions:
    /// - Only letters, numbers, underscore, dollar and UTF-8 multi-byte characters are allowed
    /// - First character cannot be a number
    /// - Must contain at least one character
    fn parse_unquoted_string<S: Sink<'a>>(&mut self, sink: &mut S) -> Result<S::Text> {
        let start_idx = self.idx;

        let c = self.next()?;
        if c.is_ascii_digit() {
            self.step();
            return Err(self.error(ParseErrorCode::ObjectKeyInvalidNumber));
        }

        loop {
            let c = self.next()?;
            if c.is_ascii_alphanumeric() || matches!(c, b'_' | b'$') {
                self.step();
            } else if c >= 0x80 {
                // Handle UTF-8 multi-byte characters (including Chinese)
                // UTF-8 continuation bytes start with binary 10xxxxxx (0x80-0xBF)
                // Determine how many continuation bytes to expect based on the first byte
                let continuation_bytes = if c >= 0xF0 {
                    4 // 4-byte sequence (U+10000 to U+10FFFF)
                } else if c >= 0xE0 {
                    3 // 3-byte sequence (U+0800 to U+FFFF) - includes most Chinese characters
                } else if c >= 0xC0 {
                    2 // 2-byte sequence (U+0080 to U+07FF)
                } else {
                    // Invalid UTF-8 start byte
                    return Err(self.error_at_next(ParseErrorCode::ObjectKeyInvalidCharacter));
                };

                // Step over the continuation bytes. A character that
                // another byte cuts short is invalid where it starts; one
                // that the end of the input cuts short is left to `next`.
                let pos = self.idx + 1;
                self.step();
                for _ in 1..continuation_bytes {
                    match self.buf.get(self.idx) {
                        Some(0x80..=0xBF) => self.step(),
                        Some(_) => {
                            return Err(Error::Syntax(ParseErrorCode::InvalidStringValue, pos))
                        }
                        None => break,
                    }
                }
            } else {
                break;
            }
        }
        if self.idx == start_idx {
            return Err(self.error_at_next(ParseErrorCode::ObjectKeyInvalidCharacter));
        }

        let text = source_str(&self.buf[start_idx..self.idx], start_idx)?;
        Ok(sink.input_text(start_idx, text))
    }

    /// Parse a JSON array with support for both standard and extended syntax
    ///
    /// - Parses arrays enclosed in square brackets [...]
    /// - Handles comma-separated values
    /// - Validates proper syntax for separators and closing brackets
    ///
    /// In extended mode an empty element is null:
    /// - [1,,3] is parsed as [1,null,3]
    /// - [1,2,] is parsed as [1,2,null]
    #[inline(never)]
    fn parse_array<S: Sink<'a>, const STANDARD: bool>(&mut self, sink: &mut S) -> Result<S::Value> {
        // Ensure the array starts with an opening bracket
        self.must_is(&b'[')?;
        // Errors abort the whole parse, so the depth only needs restoring on success.
        self.depth = enter_container(self.depth)?;

        let mut first = true;
        let mut array = sink.begin_array();

        // Parse array elements until closing bracket is found
        loop {
            self.skip_unused();
            let c = self.next()?;

            // Check for end of array
            if c == b']' {
                self.step();
                break;
            }

            // Handle comma separator between elements (not for the first element)
            if !first {
                if c != b',' {
                    return Err(self.error_at_next(ParseErrorCode::ExpectedArrayCommaOrEnd));
                }
                self.step();
            }
            first = false;

            self.skip_unused();
            let value = if !STANDARD && self.check_next_either(&b',', &b']').is_some() {
                sink.scalar(Scalar::Null)
            } else {
                self.parse_value::<S, STANDARD>(sink)?
            };
            sink.push_element(&mut array, value);
        }
        self.depth -= 1;
        Ok(sink.end_array(array))
    }

    /// Parse an object key in standard mode
    ///
    /// Only supports double-quoted strings as keys,
    /// following strict JSON specification.
    #[inline]
    fn parse_standard_object_key<S: Sink<'a>>(&mut self, sink: &mut S) -> Result<S::Text> {
        self.must_is(&b'"')?;
        self.parse_quoted_string(sink, b'"')
    }

    /// Parse an object key with extended syntax support
    ///
    /// Extended syntax allows:
    /// 1. Double-quoted strings (")
    /// 2. Single-quoted strings (')
    /// 3. Unquoted identifiers (letters, numbers, underscore, dollar and UTF-8 characters)
    ///    with the restriction that they cannot start with a number
    #[inline]
    fn parse_object_key<S: Sink<'a>>(&mut self, sink: &mut S) -> Result<S::Text> {
        if let Some(end_quote) = self.check_next_either(&b'"', &b'\'') {
            self.step();
            self.parse_quoted_string(sink, end_quote)
        } else {
            self.parse_unquoted_string(sink)
        }
    }

    /// Parse a JSON object with support for both standard and extended syntax
    ///
    /// - Parses objects enclosed in curly braces {...}
    /// - Handles key-value pairs separated by colons
    /// - Validates proper syntax for separators and closing braces
    /// - Detects and reports duplicate keys, or keeps the last value of each
    ///   key if [`ParseOptions::allow_duplicate_keys`] is set
    ///
    /// Standard mode only accepts double-quoted keys. Extended mode also
    /// accepts single-quoted and unquoted keys, as in:
    /// - {"key": "value"}      (standard JSON)
    /// - {'key': 'value'}      (single quotes)
    /// - {key: "value"}        (unquoted key)
    /// - {_user123: 'value'}   (unquoted key with underscore)
    #[inline(never)]
    fn parse_object<S: Sink<'a>, const STANDARD: bool>(
        &mut self,
        sink: &mut S,
    ) -> Result<S::Value> {
        // Ensure the object starts with an opening brace
        self.must_is(&b'{')?;
        // Errors abort the whole parse, so the depth only needs restoring on success.
        self.depth = enter_container(self.depth)?;

        let mut first = true;
        let mut object = sink.begin_object();

        // Parse key-value pairs until closing brace is found
        loop {
            self.skip_unused();
            let c = self.next()?;

            // Check for end of object
            if c == b'}' {
                self.step();
                break;
            }

            // Handle comma separator between key-value pairs (not for the first pair)
            if !first {
                if c != b',' {
                    return Err(self.error_at_next(ParseErrorCode::ExpectedObjectCommaOrEnd));
                }
                self.step();
                self.skip_unused();
                // Extended syntax: a comma may follow the last member.
                if !STANDARD && self.check_next(&b'}') {
                    self.step();
                    break;
                }
            }
            first = false;

            self.skip_unused();
            let pos = self.idx + 1;
            let key_str = if STANDARD {
                self.parse_standard_object_key(sink)?
            } else {
                self.parse_object_key(sink)?
            };

            self.skip_unused();

            // Ensure key and value are separated by a colon
            let c = self.next()?;
            if c != b':' {
                return Err(self.error_at_next(ParseErrorCode::ExpectedColon));
            }
            self.step();

            // Parse the value
            let value = self.parse_value::<S, STANDARD>(sink)?;
            sink.push_member(&mut object, key_str, pos, value);
        }
        self.depth -= 1;

        sink.end_object(object, self.allow_duplicate_keys)
    }
}

/// The bytes of the input at `start` as a string.
///
/// # Errors
///
/// An `InvalidStringValue` syntax error at the first byte that is not valid
/// UTF-8.
fn source_str(bytes: &[u8], start: usize) -> Result<&str> {
    // `simdutf8` validates long strings several times faster than `std`, and
    // falls back to `std` below 64 bytes. It does not say where an invalid
    // byte is, so `std` validates again to find it.
    if let Ok(text) = simdutf8::basic::from_utf8(bytes) {
        return Ok(text);
    }
    std::str::from_utf8(bytes).map_err(|err| {
        Error::Syntax(
            ParseErrorCode::InvalidStringValue,
            start + err.valid_up_to() + 1,
        )
    })
}

/// The number of bytes before the first `quote` or backslash in `bytes`, or
/// all of them if there is none, and whether those bytes are ASCII.
///
/// Kept out of line: inlined, it slows the scan of short strings.
#[cold]
#[inline(never)]
fn find_string_end(bytes: &[u8], quote: u8) -> (usize, bool) {
    let len = memchr::memchr2(quote, b'\\', bytes).unwrap_or(bytes.len());
    (len, bytes[..len].is_ascii())
}

/// Whether all eight bytes of `word` are ASCII digits: each is `0x30` to
/// `0x39`, so its high nibble is 3, and still 3 after adding 6.
#[inline]
fn are_eight_digits(word: u64) -> bool {
    const HIGH_NIBBLES: u64 = 0xF0F0_F0F0_F0F0_F0F0;
    let plus_six = word.wrapping_add(0x0606_0606_0606_0606);
    (word & HIGH_NIBBLES) | ((plus_six & HIGH_NIBBLES) >> 4) == 0x3333_3333_3333_3333
}

/// Whether a number goes on with a fraction or an exponent after its integer
/// part, given the byte that follows it.
#[inline]
fn has_fraction_or_exponent(next: Option<&u8>) -> bool {
    matches!(next, Some(b'.' | b'e' | b'E'))
}

/// Sets the high bit of each byte of `word` equal to `byte`. Bytes after
/// the first equal one may be marked too, but no byte before it is.
#[inline]
fn find_byte(word: u64, byte: u8) -> u64 {
    const ONES: u64 = 0x0101_0101_0101_0101;
    const HIGH_BITS: u64 = 0x8080_8080_8080_8080;
    let x = word ^ (ONES * u64::from(byte));
    x.wrapping_sub(ONES) & !x & HIGH_BITS
}

/// Receives the values that [`Parser`] parses and builds the result.
///
/// The parser checks the syntax and calls the sink in document order: each
/// scalar, and each array and object from its start, through its members, to
/// its end. A sink builds a value of its own type for each of them.
trait Sink<'a> {
    type Value;
    type Array;
    type Object;
    /// A string value or key, as the sink keeps it.
    type Text;

    fn scalar(&mut self, value: Scalar) -> Self::Value;
    /// A string without escapes: the bytes of the input at `start`.
    fn input_text(&mut self, start: usize, text: &'a str) -> Self::Text;
    /// A string with escapes, whose text between the quotes is `escaped`,
    /// with `len` as a capacity hint (lone surrogates can be preserved verbatim)
    /// and `escapes` as the escape sequences it accepts.
    ///
    /// # Errors
    ///
    /// The syntax errors of `crate::util::parse_string`, at `idx`.
    fn escaped_text(
        &mut self,
        escaped: &'a [u8],
        len: usize,
        escapes: Escapes,
        idx: &mut usize,
    ) -> Result<Self::Text>;
    fn string(&mut self, text: Self::Text) -> Self::Value;
    fn begin_array(&mut self) -> Self::Array;
    fn push_element(&mut self, array: &mut Self::Array, value: Self::Value);
    fn end_array(&mut self, array: Self::Array) -> Self::Value;
    fn begin_object(&mut self) -> Self::Object;
    /// A member, whose key starts at `pos`, the position that a duplicate key
    /// error reports.
    fn push_member(
        &mut self,
        object: &mut Self::Object,
        key: Self::Text,
        pos: usize,
        value: Self::Value,
    );
    /// Ends an object, failing on a duplicate key unless
    /// `allow_duplicate_keys` is set; then the last value of each key is kept.
    fn end_object(
        &mut self,
        object: Self::Object,
        allow_duplicate_keys: bool,
    ) -> Result<Self::Value>;
}

/// Builds a `Value`, for `parse_value`.
struct ValueSink;

impl<'a> Sink<'a> for ValueSink {
    type Value = Value<'a>;
    type Array = Vec<Value<'a>>;
    type Object = Vec<(Cow<'a, str>, Value<'a>, usize)>;
    type Text = Cow<'a, str>;

    fn scalar(&mut self, value: Scalar) -> Value<'a> {
        match value {
            Scalar::Null => Value::Null,
            Scalar::Bool(v) => Value::Bool(v),
            Scalar::Number(v) => Value::Number(v),
        }
    }

    fn input_text(&mut self, _start: usize, text: &'a str) -> Cow<'a, str> {
        Cow::Borrowed(text)
    }

    fn escaped_text(
        &mut self,
        escaped: &'a [u8],
        len: usize,
        escapes: Escapes,
        idx: &mut usize,
    ) -> Result<Cow<'a, str>> {
        parse_string_with(escaped, len, escapes, idx).map(Cow::Owned)
    }

    fn string(&mut self, text: Cow<'a, str>) -> Value<'a> {
        Value::String(text)
    }

    fn begin_array(&mut self) -> Self::Array {
        Vec::new()
    }

    fn push_element(&mut self, array: &mut Self::Array, value: Value<'a>) {
        array.push(value);
    }

    fn end_array(&mut self, array: Self::Array) -> Value<'a> {
        Value::Array(array)
    }

    fn begin_object(&mut self) -> Self::Object {
        Vec::with_capacity(16)
    }

    fn push_member(
        &mut self,
        object: &mut Self::Object,
        key: Cow<'a, str>,
        pos: usize,
        value: Value<'a>,
    ) {
        object.push((key, value, pos));
    }

    fn end_object(
        &mut self,
        mut members: Self::Object,
        allow_duplicate_keys: bool,
    ) -> Result<Value<'a>> {
        // The error names the first duplicate key in key order, so sort the
        // members first. The sort is stable: the members of a key stay in
        // input order, and inserting them in that order keeps the last.
        members.sort_by(|a, b| a.0.cmp(&b.0));
        if !allow_duplicate_keys {
            if let Some(i) = (1..members.len()).find(|&i| members[i - 1].0 == members[i].0) {
                let key = members[i].0.to_string();
                return Err(Error::Syntax(
                    ParseErrorCode::ObjectDuplicateKey(key),
                    members[i].2,
                ));
            }
        }
        let mut object = Object::new();
        for (key, value, _) in members {
            object.insert(key.into_owned(), value);
        }
        Ok(Value::Object(object))
    }
}

/// Records the values on a tape and writes JSONB from it, for
/// `parse_owned_jsonb` and its variants.
struct JsonbSink<'a, 'b>(JsonbTextWriter<'a, 'b>);

impl<'a> Sink<'a> for JsonbSink<'a, '_> {
    type Value = NodeId;
    type Array = ArrayFrame;
    type Object = ObjectFrame;
    type Text = TapeText;

    fn scalar(&mut self, value: Scalar) -> NodeId {
        match value {
            Scalar::Null => self.0.null(),
            Scalar::Bool(v) => self.0.boolean(v),
            Scalar::Number(v) => self.0.number(&v),
        }
    }

    fn input_text(&mut self, start: usize, text: &'a str) -> TapeText {
        self.0.input_text(start, text.len())
    }

    fn escaped_text(
        &mut self,
        escaped: &'a [u8],
        _len: usize,
        escapes: Escapes,
        idx: &mut usize,
    ) -> Result<TapeText> {
        self.0.escaped_text(escaped, escapes, idx)
    }

    fn string(&mut self, text: TapeText) -> NodeId {
        self.0.string(text)
    }

    fn begin_array(&mut self) -> ArrayFrame {
        self.0.begin_array()
    }

    fn push_element(&mut self, array: &mut ArrayFrame, value: NodeId) {
        self.0.push_element(array, value);
    }

    fn end_array(&mut self, array: ArrayFrame) -> NodeId {
        self.0.end_array(array)
    }

    fn begin_object(&mut self) -> ObjectFrame {
        self.0.begin_object()
    }

    fn push_member(&mut self, _object: &mut ObjectFrame, key: TapeText, pos: usize, value: NodeId) {
        self.0.push_member(key, pos, value);
    }

    fn end_object(&mut self, object: ObjectFrame, allow_duplicate_keys: bool) -> Result<NodeId> {
        self.0.end_object(object, allow_duplicate_keys)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;
    use std::collections::BTreeMap;
    use std::fmt::Display;
    use std::fmt::Formatter;

    /// Json5Value represents the extended [JSON5 syntax](https://json5.org/) for testing purposes
    ///
    /// This enum is used to generate test data that conforms to the JSON5 specification,
    /// including features like hexadecimal numbers, single-quoted strings, and unquoted object keys.
    #[derive(Clone, PartialEq, Default, Eq, Debug)]
    pub enum Json5Value {
        #[default]
        Null,
        Bool(bool),
        Number(Number),
        HexNumber(String),
        DoubleQuotedString(String),
        SingleQuotedString(String),
        Array(Vec<Json5Value>),
        DoubleQuotedKeyObject(BTreeMap<String, Json5Value>),
        SingleQuotedKeyObject(BTreeMap<String, Json5Value>),
        UnquotedKeyObject(BTreeMap<String, Json5Value>),
    }

    /// Display implementation for Json5Value that formats values according to JSON5 syntax
    ///
    /// This implementation handles proper escaping of special characters in strings
    /// and ensures the output conforms to the JSON5 specification.
    impl Display for Json5Value {
        fn fmt(&self, f: &mut Formatter) -> std::fmt::Result {
            match self {
                Json5Value::Null => write!(f, "null"),
                Json5Value::Bool(v) => {
                    if *v {
                        write!(f, "true")
                    } else {
                        write!(f, "false")
                    }
                }
                Json5Value::Number(ref v) => write!(f, "{}", v),
                Json5Value::HexNumber(ref v) => write!(f, "{}", v),
                Json5Value::DoubleQuotedString(ref v) => {
                    write!(f, "\"")?;
                    for c in v.chars() {
                        match c {
                            '"' => write!(f, "\\\"")?,
                            '\\' => write!(f, "\\\\")?,
                            c => write!(f, "{}", c)?,
                        }
                    }
                    write!(f, "\"")
                }
                Json5Value::SingleQuotedString(ref v) => {
                    write!(f, "'")?;
                    for c in v.chars() {
                        match c {
                            '\'' => write!(f, "\\\'")?,
                            '\\' => write!(f, "\\\\")?,
                            c => write!(f, "{}", c)?,
                        }
                    }
                    write!(f, "'")
                }
                Json5Value::Array(ref vs) => {
                    write!(f, "[")?;
                    for (i, v) in vs.iter().enumerate() {
                        if i > 0 {
                            write!(f, ",")?;
                        }
                        write!(f, "{v}")?;
                    }
                    write!(f, "]")
                }
                Json5Value::DoubleQuotedKeyObject(ref vs) => {
                    write!(f, "{{")?;
                    for (i, (k, v)) in vs.iter().enumerate() {
                        if i > 0 {
                            write!(f, ",")?;
                        }
                        write!(f, "\"")?;
                        for c in k.chars() {
                            match c {
                                '"' => write!(f, "\\\"")?,
                                '\\' => write!(f, "\\\\")?,
                                c => write!(f, "{}", c)?,
                            }
                        }
                        write!(f, "\"")?;
                        write!(f, ":{v}")?;
                    }
                    write!(f, "}}")
                }
                Json5Value::SingleQuotedKeyObject(ref vs) => {
                    write!(f, "{{")?;
                    for (i, (k, v)) in vs.iter().enumerate() {
                        if i > 0 {
                            write!(f, ",")?;
                        }
                        write!(f, "'")?;
                        for c in k.chars() {
                            match c {
                                '\'' => write!(f, "\\\'")?,
                                '\\' => write!(f, "\\\\")?,
                                c => write!(f, "{}", c)?,
                            }
                        }
                        write!(f, "'")?;
                        write!(f, ":{v}")?;
                    }
                    write!(f, "}}")
                }
                Json5Value::UnquotedKeyObject(ref vs) => {
                    write!(f, "{{")?;
                    for (i, (k, v)) in vs.iter().enumerate() {
                        if i > 0 {
                            write!(f, ",")?;
                        }
                        write!(f, "{k}:{v}")?;
                    }
                    write!(f, "}}")
                }
            }
        }
    }

    /// Strategy to generate standard strings for testing
    ///
    /// Generates strings containing ASCII characters and CJK Unicode characters
    /// for testing standard JSON string handling
    fn string_strategy() -> impl Strategy<Value = String> {
        let ascii = '!'..='~';
        // CJK Unified Ideographs
        let cjk = '\u{4E00}'..='\u{9FFF}';

        let chars: Vec<char> = ascii.chain(cjk).collect();
        prop::collection::vec(prop::sample::select(chars), 1..50)
            .prop_map(|v| v.into_iter().collect())
    }

    /// Strategy to generate strings suitable for quoted keys and values in JSON5
    ///
    /// Excludes quote characters (single and double) and backslashes to simplify testing
    /// while still providing a diverse set of characters including CJK Unicode
    fn quoted_string_strategy() -> impl Strategy<Value = String> {
        // ignore ' " \
        let ascii1 = '('..='[';
        let ascii2 = ']'..='~';
        // CJK Unified Ideographs
        let cjk = '\u{4E00}'..='\u{9FFF}';

        let chars: Vec<char> = ascii1.chain(ascii2).chain(cjk).collect();
        prop::collection::vec(prop::sample::select(chars), 1..50)
            .prop_map(|v| v.into_iter().collect())
    }

    /// Strategy to generate strings suitable for unquoted object keys in JSON5
    ///
    /// Generates strings containing alphanumeric characters, underscores, dollar signs,
    /// and CJK Unicode characters that are valid as unquoted keys in JSON5.
    /// This tests the parser's ability to handle extended syntax for object keys.
    fn unquoted_string_strategy() -> impl Strategy<Value = String> {
        let number = '0'..='9';
        let lowercase = 'a'..='f';
        let uppercase = 'A'..='F';
        let underline = '_';
        let dollar = '$';
        // CJK Unified Ideographs
        let cjk = '\u{4E00}'..='\u{9FFF}';

        let mut chars: Vec<char> = number
            .chain(lowercase)
            .chain(uppercase)
            .chain(cjk)
            .collect();
        chars.push(underline);
        chars.push(dollar);
        prop::collection::vec(prop::sample::select(chars), 1..50)
            .prop_map(|v| v.into_iter().collect())
    }

    /// Strategy to generate standard JSON number values
    ///
    /// Generates integers (signed and unsigned) and floating-point numbers
    /// while excluding special cases like -0.0 that might cause comparison issues
    fn standard_number_strategy() -> impl Strategy<Value = Number> {
        prop_oneof![
            any::<u64>().prop_map(Number::UInt64),
            any::<i64>().prop_map(Number::Int64),
            any::<f64>()
                .prop_filter("Exclude -0.0", |x| *x != -0.0)
                .prop_map(Number::Float64),
        ]
    }

    /// Strategy to generate arbitrary precision number values when the feature is enabled
    ///
    /// Generates various numeric types including:
    /// - Standard integers (i64, u64)
    /// - Floating-point numbers (f64)
    /// - Decimal types with different scales (Decimal64, Decimal128, Decimal256)
    ///   This tests the parser's ability to handle the full range of numeric formats
    #[cfg(feature = "arbitrary_precision")]
    fn number_strategy() -> impl Strategy<Value = Number> {
        use crate::Decimal128;
        use crate::Decimal256;
        use crate::Decimal64;
        use ethnum::i256;
        prop_oneof![
            any::<u64>().prop_map(Number::UInt64),
            any::<i64>().prop_map(Number::Int64),
            any::<f64>().prop_filter("Exclude -0.0", |x| *x != -0.0).prop_map(Number::Float64),
            (0u8..=18u8, any::<i64>()).prop_map(|(scale, value)| Number::Decimal64(Decimal64 { scale, value })),
            (0u8..=38u8, any::<i128>()).prop_map(|(scale, value)| Number::Decimal128(Decimal128 { scale, value })),
            (0u8..=76u8, any::<i128>(), any::<i128>()).prop_filter("Exclude big i256",
                |(_, hi, lo)| {
                    let val = i256::from_words(*hi, *lo);
                    val >= ethnum::int!("-9999999999999999999999999999999999999999999999999999999999999999999999999999") &&
                    val <= ethnum::int!("9999999999999999999999999999999999999999999999999999999999999999999999999999")
                })
            .prop_map(|(scale, hi, lo)| Number::Decimal256(Decimal256 { scale, value: i256::from_words(hi, lo) })),
        ]
    }

    /// Strategy to generate random hexadecimal numbers for testing
    ///
    /// Generates hexadecimal numbers with 0x/0X prefix (e.g., "0xFF", "0X1A3")
    /// to test the parser's ability to handle extended JSON5 hex number syntax
    fn hex_number_strategy() -> impl Strategy<Value = String> {
        let number = '0'..='9';
        let lowercase = 'a'..='f';
        let uppercase = 'A'..='F';

        let hex_digit =
            prop::sample::select(number.chain(lowercase).chain(uppercase).collect::<Vec<_>>());
        let hex_prefix = prop::sample::select(vec!['x', 'X']);
        let int_part = prop::collection::vec(hex_digit.clone(), 1..16)
            .prop_map(|v| v.into_iter().collect::<String>());

        (hex_prefix, int_part).prop_map(|(x, i)| format!("0{}{}", x, i))
    }

    /// Strategy to generate JSON5 values for testing the extended JSON parser
    ///
    /// Creates a comprehensive set of JSON5 values including all extended syntax features:
    /// - Standard JSON literals (null, true, false)
    /// - Numbers (standard format)
    /// - Hexadecimal numbers (with 0x/0X prefix)
    /// - Double-quoted strings
    /// - Single-quoted strings
    /// - Arrays
    /// - Objects with different key styles (double-quoted, single-quoted, and unquoted)
    ///
    /// This strategy is used to verify that our parser correctly handles all JSON5 extensions
    fn json5_strategy() -> impl Strategy<Value = Json5Value> {
        let leaf = prop_oneof![
            Just(Json5Value::Null),
            any::<bool>().prop_map(Json5Value::Bool),
            standard_number_strategy().prop_map(Json5Value::Number),
            hex_number_strategy().prop_map(Json5Value::HexNumber),
            quoted_string_strategy().prop_map(Json5Value::DoubleQuotedString),
            quoted_string_strategy().prop_map(Json5Value::SingleQuotedString),
        ];

        leaf.prop_recursive(8, 256, 30, |inner| {
            prop_oneof![
                prop::collection::vec(inner.clone(), 0..10).prop_map(Json5Value::Array),
                prop::collection::btree_map(quoted_string_strategy(), inner.clone(), 0..20)
                    .prop_map(Json5Value::DoubleQuotedKeyObject),
                prop::collection::btree_map(quoted_string_strategy(), inner.clone(), 0..20)
                    .prop_map(Json5Value::SingleQuotedKeyObject),
                prop::collection::btree_map(unquoted_string_strategy(), inner, 0..20)
                    .prop_map(Json5Value::UnquotedKeyObject),
            ]
        })
    }

    /// Strategy to generate standard JSON values with arbitrary precision when enabled
    ///
    /// Used for testing the parser's compatibility with standard JSON format
    /// while supporting arbitrary precision numbers
    #[cfg(feature = "arbitrary_precision")]
    fn json_strategy() -> impl Strategy<Value = Value<'static>> {
        let leaf = prop_oneof![
            Just(Value::Null),
            any::<bool>().prop_map(Value::Bool),
            number_strategy().prop_map(Value::Number),
            string_strategy().prop_map(|v| Value::String(Cow::Owned(v))),
        ];

        leaf.prop_recursive(8, 256, 30, |inner| {
            prop_oneof![
                prop::collection::vec(inner.clone(), 0..10).prop_map(Value::Array),
                prop::collection::btree_map(string_strategy(), inner, 0..20)
                    .prop_map(Value::Object),
            ]
        })
    }

    /// Strategy to generate standard JSON values without arbitrary precision
    ///
    /// Used for testing the parser in standard mode to ensure it strictly
    /// follows the JSON specification without any extensions
    fn standard_json_strategy() -> impl Strategy<Value = Value<'static>> {
        let leaf = prop_oneof![
            Just(Value::Null),
            any::<bool>().prop_map(Value::Bool),
            standard_number_strategy().prop_map(Value::Number),
            string_strategy().prop_map(|v| Value::String(Cow::Owned(v))),
        ];

        leaf.prop_recursive(8, 256, 30, |inner| {
            prop_oneof![
                prop::collection::vec(inner.clone(), 0..10).prop_map(Value::Array),
                prop::collection::btree_map(string_strategy(), inner, 0..20)
                    .prop_map(Value::Object),
            ]
        })
    }

    proptest! {
        /// Tests the parser's ability to handle JSON5 syntax
        ///
        /// Generates JSON5 values and verifies that our parser produces
        /// the same results as the json_five crate
        #[test]
        fn test_json5_parser(json in json5_strategy()) {
            let source = format!("{}", json);

            let res1 = json_five::from_str::<serde_json::Value>(&source);
            let res2 = parse_value(source.as_bytes());
            let res3 = parse_owned_jsonb(source.as_bytes());
            assert_eq!(res1.is_ok(), res2.is_ok());
            assert_eq!(res1.is_ok(), res3.is_ok());
            if res1.is_ok() {
                let res1 = format!("{}", res1.unwrap());
                let res2 = format!("{}", res2.unwrap());
                let res3 = format!("{}", res3.unwrap());
                assert_eq!(res1, res2);
                assert_eq!(res1, res3);
            }
        }
    }

    proptest! {
        /// Tests the parser's ability to handle standard JSON with arbitrary precision
        ///
        /// Compares our parser's results with serde_json for standard JSON input
        #[test]
        #[cfg(feature = "arbitrary_precision")]
        fn test_json_parser(json in json_strategy()) {
            let source = format!("{}", json);
            let res1 = serde_json::from_slice::<serde_json::Value>(source.as_bytes());
            let res2 = parse_value(source.as_bytes());
            let res3 = parse_owned_jsonb(source.as_bytes());
            assert_eq!(res1.is_ok(), res2.is_ok());
            assert_eq!(res1.is_ok(), res3.is_ok());
            if res1.is_ok() {
                let res1 = format!("{}", res1.unwrap());
                let res2 = format!("{}", res2.unwrap());
                let res3 = format!("{}", res3.unwrap());
                assert_eq!(res1, res2);
                assert_eq!(res1, res3);
            }
        }
    }

    proptest! {
        /// Tests the parser in standard mode with standard JSON input
        ///
        /// Verifies that the parser strictly follows the JSON specification in standard mode
        #[test]
        fn test_standard_json_parser(json in standard_json_strategy()) {
            let source = format!("{}", json);
            let res1 = serde_json::from_slice::<serde_json::Value>(source.as_bytes());
            let standard = ParseOptions::new().standard_mode(true);
            let res2 = standard.parse_value(source.as_bytes());
            let res3 = standard.parse_owned_jsonb(source.as_bytes());
            assert_eq!(res1.is_ok(), res2.is_ok());
            assert_eq!(res1.is_ok(), res3.is_ok());
            if res1.is_ok() {
                let res2 = format!("{}", res2.unwrap());
                let res3 = format!("{}", res3.unwrap());
                assert_eq!(source, res2);
                assert_eq!(source, res3);
            }
        }
    }

    /// The options for the low three bits of `bits`.
    fn options_from_bits(bits: u8) -> ParseOptions {
        ParseOptions::new()
            .standard_mode(bits & 1 != 0)
            .reject_out_of_range_numbers(bits & 2 != 0)
            .allow_duplicate_keys(bits & 4 != 0)
    }

    /// Asserts that the two sinks agree on `input`: writing JSONB directly
    /// gives the bytes that encoding the `Value` of `parse_value` gives, or
    /// both fail with the same error, at a position in the input, and the
    /// buffer is restored.
    fn assert_same_as_value(options: ParseOptions, input: &[u8]) {
        let context = || format!("{options:?}, input {:?}", String::from_utf8_lossy(input));
        let prefix = [0xAA, 0xBB, 0xCC];
        let mut direct = prefix.to_vec();
        let direct_result = options.parse_owned_jsonb_with_buf(input, &mut direct);
        let expected = options.parse_value(input).and_then(|value| value.to_vec());
        match (&direct_result, &expected) {
            (Ok(()), Ok(expected)) => {
                let written = &direct[prefix.len()..];
                assert_eq!(written, expected, "{}", context());
                let owned = options.parse_owned_jsonb(input).unwrap();
                assert_eq!(owned.as_ref(), written);
            }
            (Err(err), Err(expected)) => {
                assert_eq!(err, expected, "{}", context());
                assert_eq!(direct, prefix, "{}", context());
                if let Error::Syntax(_, pos) = err {
                    assert!(
                        *pos <= input.len() && (*pos > 0 || input.is_empty()),
                        "{}",
                        context()
                    );
                }
            }
            _ => panic!("{direct_result:?}, value {expected:?}, {}", context()),
        }
    }

    fn assert_same_as_value_all_options(input: &[u8]) {
        for bits in 0..8 {
            assert_same_as_value(options_from_bits(bits), input);
        }
    }

    #[test]
    fn test_direct_writer_matches_value_cases() {
        let cases: &[&[u8]] = &[
            b"",
            b"  ",
            b"null",
            b"NULL",
            b"True",
            b"false",
            b"NaN",
            b"-NaN",
            b"Infinity",
            b"-Infinity",
            b"0",
            b"-0",
            b"+42",
            b"00123",
            b".25",
            b"12.",
            b"1.2.3",
            b"0x7f",
            b"-0x7f",
            b"0x1a.f",
            b"0x",
            b"1e10",
            b"-2.5E-7",
            b"1e400",
            b"18446744073709551615",
            b"18446744073709551616",
            b"-9223372036854775808",
            b"-9223372036854775809",
            b"9999999999999999999",
            b"-9999999999999999999",
            b"1000000000000000000",
            b"-1000000000000000000",
            b"-9223372036854775807",
            b"[0,-0,7,-7,10,-10,0.5,-0e1,12e3,1.5E-2]",
            b"-",
            b"-a",
            b"01",
            b"1.",
            b"1e",
            b"1e+",
            b"123456789012345678901234567890",
            b"123456789012345678901234567890.1234",
            b"11111111111111111111111111111111111111111111111111111111111111111111111111111111",
            br#""plain""#,
            br#""escaped\n\t\"\\\u0041\uD83D\uDE04""#,
            br#""\u{1F600}""#,
            br#""\u""#,
            br#""\q""#,
            br#""\uD800""#,
            b"\"a\x01b\"",
            b"\"\xff\"",
            b"'single'",
            b"[]",
            b"{}",
            b"[1,2,3,{\"b\":true,\"a\":null}]",
            b"[1,,3,]",
            b"[,]",
            b"[1 2]",
            b"[1,",
            br#"{"z":1,"a":[true,false,null],"s":"text"}"#,
            br#"{z: 1, a: 'value', nested: {beta: true, alpha: null}}"#,
            b"{\xe6\x95: 1}",
            br#"{"a":1,"a":2}"#,
            br#"{"a":1,"b":2,"a":3,"b":4}"#,
            br#"{"x":{"k":1,"k":2},"x":[{"k":3,"k":4}]}"#,
            br#"{"a" 1}"#,
            br#"{"a":1 "b":2}"#,
            br#"{1: 2}"#,
            b"1 2",
            b"[1] x",
            b"\x0c1",
            br#"\n1"#,
            b"[1 \n, \t, 3 \x0C,]",
            b"\"\\u0000\"",
            br#"{"a\q":1}"#,
            br#"{"\u00e9":1,"\u00e9":2}"#,
            br#"{"\u00e9":1,"\u00e8":2,"e":3}"#,
            br#"["\u12"]"#,
            br#"["\u{12"]"#,
            br#"["\u{1F600"]"#,
            br#"["\uD800\u12"]"#,
            br#"["\uD800\uDBFF"]"#,
            br#"["\uDC00"]"#,
            br#"["a\u0000b", "\/\b\f\r"]"#,
            b"[\"\\n\xff\"]",
            b"{\"\\t\xe4\xb8\":1}",
        ];
        for input in cases {
            assert_same_as_value_all_options(input);
        }

        let mut large_object = String::from("{");
        for i in (0..100).rev() {
            if i != 99 {
                large_object.push(',');
            }
            large_object.push_str(&format!(r#""key_{i:03}":[{i},"v{i}"]"#));
        }
        large_object.push('}');
        assert_same_as_value_all_options(large_object.as_bytes());
    }

    #[test]
    fn test_direct_writer_nesting_limit() {
        // The parsers recurse once per level, so keep the default thread stack.
        std::thread::Builder::new()
            .stack_size(2 << 20)
            .spawn(|| {
                for depth in [
                    crate::constants::MAX_NESTING_DEPTH,
                    crate::constants::MAX_NESTING_DEPTH + 1,
                ] {
                    let arrays = format!("{}{}", "[".repeat(depth), "]".repeat(depth));
                    let objects = format!("{}1{}", r#"{"a":"#.repeat(depth), "}".repeat(depth));
                    assert_same_as_value_all_options(arrays.as_bytes());
                    assert_same_as_value_all_options(objects.as_bytes());
                }
                let arrays = format!("{}{}", "[".repeat(100_000), "]".repeat(100_000));
                let err = parse_owned_jsonb(arrays.as_bytes()).unwrap_err();
                assert!(matches!(err, Error::RecursionLimitExceeded));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    #[ignore = "allocates 2 GiB; run with --release --ignored"]
    fn standard_integer_digit_count_exceeds_i32_max() {
        let len = i32::MAX as usize + 1;
        let input = vec![b'9'; len];
        let options = ParseOptions::new()
            .standard_mode(true)
            .reject_out_of_range_numbers(true);
        assert_eq!(
            options.parse_value(&input).unwrap_err(),
            Error::Syntax(ParseErrorCode::InvalidNumberValue, len)
        );
    }

    /// Allocates about 1.5 GiB, so it runs only with `--ignored`.
    #[test]
    #[ignore]
    fn test_direct_writer_value_too_large() {
        let max = (1 << 28) - 1;
        for len in [max, max + 1] {
            let mut input = b"[\"".to_vec();
            input.resize(2 + len, b'a');
            input.extend_from_slice(b"\"]");
            assert_same_as_value(ParseOptions::new(), &input);
            let result = parse_owned_jsonb(&input);
            assert_eq!(result.is_ok(), len == max);

            // A syntax error after the long string is reported first.
            let n = input.len();
            input[n - 1] = b'}';
            assert_same_as_value(ParseOptions::new(), &input);
            assert!(matches!(
                parse_owned_jsonb(&input),
                Err(Error::Syntax(ParseErrorCode::ExpectedArrayCommaOrEnd, _))
            ));
        }

        let long = |len: usize| {
            let mut s = b"\"".to_vec();
            s.resize(1 + len, b'a');
            s.push(b'"');
            s
        };
        let join = |parts: &[&[u8]]| parts.concat();
        let too_large = long(max + 1);
        let keep_last = ParseOptions::new().allow_duplicate_keys(true);
        let ok = |options: &ParseOptions, input: &[u8]| {
            assert_same_as_value(*options, input);
            options.parse_owned_jsonb(input).is_ok()
        };

        // A value dropped as a duplicate key is not encoded, so its size does
        // not matter, nor does the size of a value nested in it.
        for dropped in [
            join(&[b"{\"a\":", &too_large, b",\"a\":1}"]),
            join(&[b"{\"a\":[", &too_large, b"],\"a\":1}"]),
            join(&[b"{\"a\":{\"b\":", &too_large, b"},\"a\":1}"]),
        ] {
            assert!(ok(&keep_last, &dropped));
            // Without `allow_duplicate_keys`, the duplicate is a syntax error.
            assert!(!ok(&ParseOptions::new(), &dropped));
        }
        // The value kept is encoded.
        assert!(!ok(
            &keep_last,
            &join(&[b"{\"a\":1,\"a\":", &too_large, b"}"])
        ));
        // So are keys.
        assert!(ok(&ParseOptions::new(), &join(&[b"{", &long(max), b":1}"])));
        assert!(!ok(
            &ParseOptions::new(),
            &join(&[b"{", &too_large, b":1}"])
        ));

        // The top-level container has no `JEntry`, so only its members must
        // fit; a nested container must fit as a whole.
        let half = long((1 << 27) + 1);
        let two_halves = join(&[b"[", &half, b",", &half, b"]"]);
        assert!(ok(&ParseOptions::new(), &two_halves));
        assert!(!ok(&ParseOptions::new(), &join(&[b"[", &two_halves, b"]"])));
        let object = join(&[b"{\"a\":", &half, b",\"b\":", &half, b"}"]);
        assert!(ok(&ParseOptions::new(), &object));
        assert!(!ok(
            &ParseOptions::new(),
            &join(&[b"{\"o\":", &object, b"}"])
        ));
    }

    #[test]
    fn test_are_eight_digits() {
        for byte in 0..=u8::MAX {
            for at in 0..8 {
                let mut word = *b"01234567";
                word[at] = byte;
                let expected = word.iter().all(u8::is_ascii_digit);
                assert_eq!(
                    are_eight_digits(u64::from_le_bytes(word)),
                    expected,
                    "{word:?}"
                );
            }
        }
        // Numbers whose digits run across the eight-byte steps.
        for len in 0..40 {
            let digits: String = "1234567890".chars().cycle().take(len).collect();
            for text in [
                digits.clone(),
                format!("1.{digits}"),
                format!("-1.{digits}e{digits}"),
                format!("[1.{digits}x]"),
                format!("1.{digits}:"),
            ] {
                assert_same_as_value_all_options(text.as_bytes());
            }
        }
    }

    /// Strings whose end, escapes, non-ASCII and invalid bytes fall at each
    /// position of the eight-byte words, the first 32 bytes and the rest
    /// that `find_string_end` scans.
    #[test]
    fn test_direct_writer_string_scan() {
        let mut lengths: Vec<usize> = (0..80).collect();
        lengths.extend([127, 128, 129, 255, 256, 1000]);
        let markers: &[(&str, &[u8])] = &[
            ("escape", br"\n"),
            ("unicode escape", br"\u00e9"),
            ("quote escape", br#"\""#),
            ("two bytes", "é".as_bytes()),
            ("three bytes", "中".as_bytes()),
            ("invalid", b"\xff"),
            ("truncated", b"\xe4\xb8"),
            ("control", b"\x01"),
            ("single quote", b"'"),
        ];
        for &len in &lengths {
            let plain = vec![b'x'; len];
            let mut inputs = vec![
                [b"\"", &plain[..], b"\""].concat(),
                // Unterminated.
                [b"[\"", &plain[..]].concat(),
                // Followed by bytes that a word read past the end would see.
                [b"[\"", &plain[..], b"\",\"\\n\\u00e9\xff\"]"].concat(),
                [b"{\"", &plain[..], b"\":\"", &plain[..], b"\"}"].concat(),
                [b"'", &plain[..], b"\"'"].concat(),
            ];
            let positions = if len < 80 {
                (0..=len).collect::<Vec<_>>()
            } else {
                vec![0, 7, 8, 31, 32, 33, len / 2, len - 1, len]
            };
            for &(_, marker) in markers {
                for &at in &positions {
                    let text = [&plain[..at], marker, &plain[at..]].concat();
                    inputs.push([b"\"", &text[..], b"\""].concat());
                    inputs.push([b"'", &text[..], b"'"].concat());
                    inputs.push([b"{\"", &text[..], b"\":1}"].concat());
                }
            }
            for input in &inputs {
                assert_same_as_value_all_options(input);
            }
        }
    }

    /// An object text whose keys come from a small set, so that some repeat.
    fn duplicate_key_object_strategy() -> impl Strategy<Value = String> {
        let leaf = prop_oneof![
            Just("1".to_string()),
            Just("\"s\"".to_string()),
            Just("null".to_string()),
            Just("[1,2]".to_string()),
        ];
        leaf.prop_recursive(3, 32, 6, |inner| {
            prop::collection::vec(("[abc]{1,2}", inner), 0..6).prop_map(|members| {
                let members = members
                    .into_iter()
                    .map(|(key, value)| format!("\"{key}\":{value}"))
                    .collect::<Vec<_>>();
                format!("{{{}}}", members.join(","))
            })
        })
    }

    proptest! {
        #[test]
        fn test_direct_writer_matches_value_json5(json in json5_strategy(), bits in 0u8..8) {
            assert_same_as_value(options_from_bits(bits), json.to_string().as_bytes());
        }

        #[test]
        #[cfg(feature = "arbitrary_precision")]
        fn test_direct_writer_matches_value_json(json in json_strategy(), bits in 0u8..8) {
            assert_same_as_value(options_from_bits(bits), json.to_string().as_bytes());
        }

        #[test]
        fn test_direct_writer_matches_value_standard_json(
            json in standard_json_strategy(),
            bits in 0u8..8,
        ) {
            assert_same_as_value(options_from_bits(bits), json.to_string().as_bytes());
        }

        #[test]
        fn test_direct_writer_matches_value_duplicate_keys(
            text in duplicate_key_object_strategy(),
            bits in 0u8..8,
        ) {
            assert_same_as_value(options_from_bits(bits), text.as_bytes());
        }

        /// Texts with one byte changed, which mostly fail at different places.
        #[test]
        fn test_direct_writer_matches_value_mutated(
            json in json5_strategy(),
            at in any::<prop::sample::Index>(),
            byte in any::<u8>(),
            bits in 0u8..8,
        ) {
            let mut text = json.to_string().into_bytes();
            if !text.is_empty() {
                let i = at.index(text.len());
                text[i] = byte;
            }
            assert_same_as_value(options_from_bits(bits), &text);
        }

        #[test]
        fn test_direct_writer_matches_value_bytes(
            bytes in prop::collection::vec(any::<u8>(), 0..48),
            bits in 0u8..8,
        ) {
            assert_same_as_value(options_from_bits(bits), &bytes);
        }
    }
}
