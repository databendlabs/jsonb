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

use core::ops::Range;
use std::borrow::Cow;
use std::io::Write;

use ethnum::i256;

use super::constants::*;
use super::jentry::JEntry;
use crate::constants::enter_container;
use crate::core::Entries;
use crate::core::JsonbItem;
use crate::core::JsonbItemType;
use crate::core::RawEntry;
use crate::error::*;
use crate::extension::Date;
use crate::extension::ExtensionValue;
use crate::extension::Interval;
use crate::extension::Timestamp;
use crate::extension::TimestampNtz;
use crate::extension::TimestampTz;
use crate::number::Decimal128;
use crate::number::Decimal256;
use crate::number::Decimal64;
use crate::Number;
use crate::Object;
use crate::RawJsonb;
use crate::Value;

impl<'a> JsonbItem<'a> {
    pub(crate) fn from_raw_jsonb(raw_jsonb: RawJsonb<'a>) -> Result<JsonbItem<'a>> {
        // A container decodes to itself, as `JsonbItem::Raw`.
        RawEntry::from_jsonb(raw_jsonb)?.into_item()
    }
}

impl<'a> RawJsonb<'a> {
    /// Returns the type information of a JSONB data item
    ///
    /// # Returns
    ///
    /// Returns `Result<JsonbItemType>`, where `JsonbItemType` can be one of:
    /// - `JsonbItemType::Null` - represents a null value
    /// - `JsonbItemType::Boolean` - represents a boolean value (true or false)
    /// - `JsonbItemType::Number` - represents a numeric type
    /// - `JsonbItemType::String` - represents a string type
    /// - `JsonbItemType::Extension` - represents an extension type
    /// - `JsonbItemType::Array(n)` - represents an array type, where n is the number of array elements
    /// - `JsonbItemType::Object(n)` - represents an object type, where n is the number of key-value pairs
    ///
    /// # Errors
    ///
    /// Returns `Error::InvalidJsonb` if the JSONB data format is invalid
    ///
    /// # Examples
    ///
    /// ```rust
    /// use jsonb::{OwnedJsonb, core::JsonbItemType};
    ///
    /// // Create a JSONB containing an array
    /// let jsonb = "[1, 2, 3]".parse::<OwnedJsonb>().unwrap();
    /// let raw_jsonb = jsonb.as_raw();
    ///
    /// // Get type information
    /// let item_type = raw_jsonb.jsonb_item_type().unwrap();
    /// assert!(matches!(item_type, JsonbItemType::Array(3)));
    ///
    /// // Create a JSONB containing an object
    /// let jsonb = r#"{"name": "Alice", "age": 30}"#.parse::<OwnedJsonb>().unwrap();
    /// let raw_jsonb = jsonb.as_raw();
    ///
    /// // Get type information
    /// let item_type = raw_jsonb.jsonb_item_type().unwrap();
    /// assert!(matches!(item_type, JsonbItemType::Object(2)));
    /// ```
    pub fn jsonb_item_type(&self) -> Result<JsonbItemType> {
        let (header_type, header_len) = self.read_header(0)?;
        match header_type {
            SCALAR_CONTAINER_TAG => match self.read_jentry(4)?.type_code {
                NULL_TAG => Ok(JsonbItemType::Null),
                TRUE_TAG | FALSE_TAG => Ok(JsonbItemType::Boolean),
                NUMBER_TAG => Ok(JsonbItemType::Number),
                STRING_TAG => Ok(JsonbItemType::String),
                EXTENSION_TAG => Ok(JsonbItemType::Extension),
                // Including a container entry, which no encoder writes here.
                _ => Err(Error::InvalidJsonb),
            },
            ARRAY_CONTAINER_TAG => Ok(JsonbItemType::Array(header_len)),
            OBJECT_CONTAINER_TAG => Ok(JsonbItemType::Object(header_len)),
            _ => Err(Error::InvalidJsonb),
        }
    }

    /// The number of elements, read from the header, if this is an array, and
    /// `None` for any other value. Only the header is read: the rest of the
    /// value is not checked.
    pub(crate) fn array_header_len(&self) -> Result<Option<usize>> {
        match self.read_header(0)? {
            (ARRAY_CONTAINER_TAG, len) => Ok(Some(len)),
            _ => Ok(None),
        }
    }

    /// The number of members, read from the header, if this is an object, and
    /// `None` for any other value. Only the header is read: the rest of the
    /// value is not checked.
    pub(crate) fn object_header_len(&self) -> Result<Option<usize>> {
        match self.read_header(0)? {
            (OBJECT_CONTAINER_TAG, len) => Ok(Some(len)),
            _ => Ok(None),
        }
    }

    /// Converts JSONB binary data to a `Value` type
    ///
    /// This function recursively parses JSONB binary data and converts it into
    /// an in-memory `Value` structure, making it convenient to access and
    /// manipulate JSON data.
    ///
    /// # Returns
    ///
    /// Returns `Result<Value<'a>>`, where `Value` can be one of:
    /// - `Value::Null` - represents a null value
    /// - `Value::Bool(bool)` - represents a boolean value
    /// - `Value::Number(Number)` - represents a numeric value
    /// - `Value::String(Cow<'a, str>)` - represents a string
    /// - `Value::Binary(&'a [u8])` - represents binary data
    /// - `Value::Date(Date)` - represents a date
    /// - `Value::Timestamp(Timestamp)` - represents a timestamp
    /// - `Value::TimestampTz(TimestampTz)` - represents a timestamp with timezone
    /// - `Value::Interval(Interval)` - represents a time interval
    /// - `Value::TimestampNtz(TimestampNtz)` - represents a timestamp without timezone
    /// - `Value::Array(Vec<Value<'a>>)` - represents an array
    /// - `Value::Object(Object)` - represents an object
    ///
    /// # Errors
    ///
    /// Returns `Error::InvalidJsonb` if the JSONB data format is invalid
    ///
    /// # Examples
    ///
    /// ```rust
    /// use jsonb::{OwnedJsonb, Value};
    ///
    /// // Parse a simple JSON object
    /// let jsonb = r#"{"name": "Alice", "age": 30, "is_student": false}"#.parse::<OwnedJsonb>().unwrap();
    /// let raw_jsonb = jsonb.as_raw();
    ///
    /// // Convert to Value type
    /// let value = raw_jsonb.to_value().unwrap();
    /// assert!(matches!(value, Value::Object(_)));
    ///
    /// // Access object properties
    /// if let Value::Object(obj) = value {
    ///     assert_eq!(obj.get("name").unwrap().as_str().unwrap(), "Alice");
    ///     assert_eq!(obj.get("age").unwrap().as_i64().unwrap(), 30);
    ///     assert_eq!(obj.get("is_student").unwrap().as_bool().unwrap(), false);
    /// }
    /// ```
    pub fn to_value(&self) -> Result<Value<'a>> {
        self.value_with_depth(0)
    }

    /// Converts to a `Value`, where `depth` is the number of enclosing containers.
    fn value_with_depth(&self, depth: usize) -> Result<Value<'a>> {
        let (header_type, header_len) = self.read_header(0)?;
        match header_type {
            // `RawEntry::from_jsonb` rejects a container under a scalar header.
            // Encoders never write one, and unwrapping it would recurse without
            // counting depth, so nested wrappers could overflow the stack.
            SCALAR_CONTAINER_TAG => RawEntry::from_jsonb(*self)?.into_value(depth),
            ARRAY_CONTAINER_TAG => {
                let depth = enter_container(depth)?;
                let mut values = Vec::with_capacity(header_len);
                for item in Entries::new(*self, header_len) {
                    values.push(item?.into_value(depth)?);
                }
                Ok(Value::Array(values))
            }
            OBJECT_CONTAINER_TAG => {
                let depth = enter_container(depth)?;
                let (keys, values) = Entries::object(*self, header_len)?;
                // Decode every key before any value, as the keys come first.
                let mut key_strings = Vec::with_capacity(header_len);
                for key in keys {
                    key_strings.push(key?.object_key()?.to_owned());
                }
                let mut obj = Object::new();
                for (key, value) in key_strings.into_iter().zip(values) {
                    obj.insert(key, value?.into_value(depth)?);
                }
                Ok(Value::Object(obj))
            }
            _ => Err(Error::InvalidJsonb),
        }
    }

    pub(crate) fn get_object_value_by_key_name(
        &self,
        key_name: &str,
        eq_func: impl Fn(&[u8], &[u8]) -> bool,
    ) -> Result<Option<JsonbItem<'a>>> {
        let (header_type, length) = self.read_header(0)?;
        if header_type != OBJECT_CONTAINER_TAG || length == 0 {
            return Ok(None);
        }
        let mut index = 0;
        let mut jentry_offset = 4;
        let mut item_offset = 4 + 8 * length;

        let mut key_matched = false;
        let name_len = key_name.len();
        let name_bytes = key_name.as_bytes();
        while index < length {
            let key_jentry = self.read_jentry(jentry_offset)?;
            // Only a string key can match; another type makes the object
            // invalid, as `Entries::object` reports.
            if key_jentry.type_code != STRING_TAG {
                return Err(Error::InvalidJsonb);
            }
            let key_len = key_jentry.length as usize;

            index += 1;
            jentry_offset += 4;
            // Saturates instead of overflowing on 32-bit targets; `slice`
            // then rejects the range.
            item_offset = item_offset.saturating_add(key_len);

            // check if key match the name.
            if name_len == key_len {
                let key_range = Range {
                    start: item_offset - key_len,
                    end: item_offset,
                };
                let key_data = self.slice(key_range)?;
                if eq_func(name_bytes, key_data) {
                    key_matched = true;
                    break;
                }
            }
        }

        if !key_matched {
            return Ok(None);
        }
        let val_index = index - 1;
        // skip unmatched keys and values.
        while index < length + val_index {
            let jentry = self.read_jentry(jentry_offset)?;
            index += 1;
            jentry_offset += 4;
            item_offset = item_offset.saturating_add(jentry.length as usize);
        }

        // read value item data
        let value_jentry = self.read_jentry(jentry_offset)?;
        let value_len = value_jentry.length as usize;

        let value_range = Range {
            start: item_offset,
            end: item_offset.saturating_add(value_len),
        };
        let value_data = self.slice(value_range)?;
        let value_item = RawEntry {
            type_code: value_jentry.type_code,
            payload: value_data,
        }
        .into_item()?;
        Ok(Some(value_item))
    }

    pub(super) fn read_header(&self, index: usize) -> Result<(u32, usize)> {
        let header = self.read_u32(index)?;
        let header_type = header & CONTAINER_HEADER_TYPE_MASK;
        let header_len = (header & CONTAINER_HEADER_LEN_MASK) as usize;
        // The JEntries follow the header directly. Rejecting a length that cannot
        // fit keeps every allocation sized from `header_len` bounded by the input.
        let jentries_per_item = match header_type {
            // A scalar header is always exactly `SCALAR_CONTAINER_TAG`. JSON text
            // whose first byte maps to the scalar type never has zero length bits,
            // so this rejects it before a JEntry read from text bytes can pass the
            // payload bounds check.
            SCALAR_CONTAINER_TAG if header_len != 0 => return Err(Error::InvalidJsonb),
            SCALAR_CONTAINER_TAG => return Ok((header_type, header_len)),
            ARRAY_CONTAINER_TAG => 1,
            OBJECT_CONTAINER_TAG => 2,
            _ => return Err(Error::InvalidJsonb),
        };
        let available = self.len().saturating_sub(index + 4) / 4;
        if header_len > available / jentries_per_item {
            return Err(Error::InvalidEOF);
        }
        Ok((header_type, header_len))
    }

    // `#[inline]` here, on `read_u32`, `slice` and `JEntry::decode_jentry`:
    // key lookups call them for every key, and they stopped being inlined
    // once JEntry decoding returned `Result`.
    #[inline]
    pub(super) fn read_jentry(&self, index: usize) -> Result<JEntry> {
        let jentry_encoded = self.read_u32(index)?;
        JEntry::decode_jentry(jentry_encoded)
    }

    #[inline]
    pub(super) fn read_u32(&self, idx: usize) -> Result<u32> {
        let bytes: [u8; 4] = self
            .data
            .get(idx..idx + 4)
            .ok_or(Error::InvalidEOF)?
            .try_into()
            .unwrap();
        Ok(u32::from_be_bytes(bytes))
    }

    #[inline]
    pub(super) fn slice(&self, range: Range<usize>) -> Result<&'a [u8]> {
        self.data.get(range).ok_or(Error::InvalidJsonb)
    }
}

/// The most bytes that [`Number::compact_encode`] writes for a number other
/// than a `Decimal128` or a `Decimal256`.
pub(crate) const SMALL_NUMBER_LEN: usize = 10;

/// The encoded bytes of a small number, and how many of them are used.
pub(crate) type SmallNumber = ([u8; SMALL_NUMBER_LEN], usize);

impl Number {
    /// Encodes the number into an array as [`Self::compact_encode`] writes
    /// it, if that takes at most `SMALL_NUMBER_LEN` bytes; returns `Ok(None)`
    /// for a `Decimal128` or a `Decimal256`.
    ///
    /// `compact_encode` keeps its own fixed-size writes, which are faster for
    /// a `Vec`; a test checks that both write the same bytes.
    #[inline]
    pub(crate) fn compact_encode_small(&self) -> Result<Option<SmallNumber>> {
        let mut out = [0; SMALL_NUMBER_LEN];
        let len = match self {
            Self::Int64(0) | Self::UInt64(0) => {
                out[0] = NUMBER_ZERO;
                1
            }
            Self::Int64(v) => {
                out[0] = NUMBER_INT;
                if let Ok(v) = i8::try_from(*v) {
                    out[1..2].copy_from_slice(&v.to_be_bytes());
                    2
                } else if let Ok(v) = i16::try_from(*v) {
                    out[1..3].copy_from_slice(&v.to_be_bytes());
                    3
                } else if let Ok(v) = i32::try_from(*v) {
                    out[1..5].copy_from_slice(&v.to_be_bytes());
                    5
                } else {
                    out[1..9].copy_from_slice(&v.to_be_bytes());
                    9
                }
            }
            Self::UInt64(v) => {
                out[0] = NUMBER_UINT;
                if let Ok(v) = u8::try_from(*v) {
                    out[1] = v;
                    2
                } else if let Ok(v) = u16::try_from(*v) {
                    out[1..3].copy_from_slice(&v.to_be_bytes());
                    3
                } else if let Ok(v) = u32::try_from(*v) {
                    out[1..5].copy_from_slice(&v.to_be_bytes());
                    5
                } else {
                    out[1..9].copy_from_slice(&v.to_be_bytes());
                    9
                }
            }
            Self::Float64(v) if v.is_nan() => {
                out[0] = NUMBER_NAN;
                1
            }
            Self::Float64(v) if v.is_infinite() => {
                out[0] = if v.is_sign_negative() {
                    NUMBER_NEG_INF
                } else {
                    NUMBER_INF
                };
                1
            }
            Self::Float64(v) => {
                out[0] = NUMBER_FLOAT;
                out[1..9].copy_from_slice(&v.to_be_bytes());
                9
            }
            Self::Decimal64(v) => {
                Decimal64::new(v.scale, v.value)?;
                out[0] = NUMBER_DECIMAL;
                out[1..9].copy_from_slice(&v.value.to_be_bytes());
                out[9] = v.scale;
                10
            }
            Self::Decimal128(_) | Self::Decimal256(_) => return Ok(None),
        };
        Ok(Some((out, len)))
    }

    #[inline]
    pub(crate) fn compact_encode<W: Write>(&self, mut writer: W) -> Result<usize> {
        match self {
            Self::Int64(v) => {
                if *v == 0 {
                    writer.write_all(&[NUMBER_ZERO])?;
                    return Ok(1);
                }
                writer.write_all(&[NUMBER_INT])?;
                if *v >= i8::MIN.into() && *v <= i8::MAX.into() {
                    writer.write_all(&(*v as i8).to_be_bytes())?;
                    Ok(2)
                } else if *v >= i16::MIN.into() && *v <= i16::MAX.into() {
                    writer.write_all(&(*v as i16).to_be_bytes())?;
                    Ok(3)
                } else if *v >= i32::MIN.into() && *v <= i32::MAX.into() {
                    writer.write_all(&(*v as i32).to_be_bytes())?;
                    Ok(5)
                } else {
                    writer.write_all(&v.to_be_bytes())?;
                    Ok(9)
                }
            }
            Self::UInt64(v) => {
                if *v == 0 {
                    writer.write_all(&[NUMBER_ZERO])?;
                    return Ok(1);
                }
                writer.write_all(&[NUMBER_UINT])?;
                if *v <= u8::MAX.into() {
                    writer.write_all(&(*v as u8).to_be_bytes())?;
                    Ok(2)
                } else if *v <= u16::MAX.into() {
                    writer.write_all(&(*v as u16).to_be_bytes())?;
                    Ok(3)
                } else if *v <= u32::MAX.into() {
                    writer.write_all(&(*v as u32).to_be_bytes())?;
                    Ok(5)
                } else {
                    writer.write_all(&v.to_be_bytes())?;
                    Ok(9)
                }
            }
            Self::Float64(v) => {
                if v.is_nan() {
                    writer.write_all(&[NUMBER_NAN])?;
                    return Ok(1);
                } else if v.is_infinite() {
                    if v.is_sign_negative() {
                        writer.write_all(&[NUMBER_NEG_INF])?;
                    } else {
                        writer.write_all(&[NUMBER_INF])?;
                    }
                    return Ok(1);
                }
                writer.write_all(&[NUMBER_FLOAT])?;
                writer.write_all(&v.to_be_bytes())?;
                Ok(9)
            }
            // Decimals beyond their precision are rejected here, so nothing
            // this crate writes needs `widen_decimal` to read.
            Self::Decimal64(v) => {
                Decimal64::new(v.scale, v.value)?;
                writer.write_all(&[NUMBER_DECIMAL])?;
                writer.write_all(&v.value.to_be_bytes())?;
                writer.write_all(&v.scale.to_be_bytes())?;
                Ok(10)
            }
            Self::Decimal128(v) => {
                Decimal128::new(v.scale, v.value)?;
                writer.write_all(&[NUMBER_DECIMAL])?;
                writer.write_all(&v.value.to_be_bytes())?;
                writer.write_all(&v.scale.to_be_bytes())?;
                Ok(18)
            }
            Self::Decimal256(v) => {
                Decimal256::new(v.scale, v.value)?;
                writer.write_all(&[NUMBER_DECIMAL])?;
                writer.write_all(&v.value.to_be_bytes())?;
                writer.write_all(&v.scale.to_be_bytes())?;
                Ok(34)
            }
        }
    }

    #[inline]
    pub(crate) fn decode(bytes: &[u8]) -> Result<Number> {
        let Some((&ty, payload)) = bytes.split_first() else {
            return Err(Error::InvalidJsonbNumber);
        };
        let len = payload.len();
        let num = match ty {
            // Zero, NaN and the infinities are the tag byte alone.
            NUMBER_ZERO | NUMBER_NAN | NUMBER_INF | NUMBER_NEG_INF if len != 0 => {
                return Err(Error::InvalidJsonbNumber);
            }
            NUMBER_ZERO => Number::UInt64(0),
            NUMBER_NAN => Number::Float64(f64::NAN),
            NUMBER_INF => Number::Float64(f64::INFINITY),
            NUMBER_NEG_INF => Number::Float64(f64::NEG_INFINITY),
            NUMBER_INT => match len {
                1 => Number::Int64(i8::from_be_bytes(bytes[1..].try_into().unwrap()) as i64),
                2 => Number::Int64(i16::from_be_bytes(bytes[1..].try_into().unwrap()) as i64),
                4 => Number::Int64(i32::from_be_bytes(bytes[1..].try_into().unwrap()) as i64),
                8 => Number::Int64(i64::from_be_bytes(bytes[1..].try_into().unwrap())),
                _ => {
                    return Err(Error::InvalidJsonbNumber);
                }
            },
            NUMBER_UINT => match len {
                1 => Number::UInt64(u8::from_be_bytes(bytes[1..].try_into().unwrap()) as u64),
                2 => Number::UInt64(u16::from_be_bytes(bytes[1..].try_into().unwrap()) as u64),
                4 => Number::UInt64(u32::from_be_bytes(bytes[1..].try_into().unwrap()) as u64),
                8 => Number::UInt64(u64::from_be_bytes(bytes[1..].try_into().unwrap())),
                _ => {
                    return Err(Error::InvalidJsonbNumber);
                }
            },
            NUMBER_FLOAT => match payload.try_into() {
                Ok(bytes) => Number::Float64(f64::from_be_bytes(bytes)),
                Err(_) => return Err(Error::InvalidJsonbNumber),
            },
            NUMBER_DECIMAL => match len {
                9 => {
                    let value = i64::from_be_bytes(bytes[1..9].try_into().unwrap());
                    let scale = u8::from_be_bytes(bytes[9..10].try_into().unwrap());
                    Decimal64::new(scale, value).map_or_else(
                        |_| widen_decimal(scale, i256::from(value)),
                        Number::Decimal64,
                    )
                }
                17 => {
                    let value = i128::from_be_bytes(bytes[1..17].try_into().unwrap());
                    let scale = u8::from_be_bytes(bytes[17..18].try_into().unwrap());
                    Decimal128::new(scale, value).map_or_else(
                        |_| widen_decimal(scale, i256::from(value)),
                        Number::Decimal128,
                    )
                }
                18 => {
                    // Compatible with deprecated Decimal128 formats, including precision
                    let value = i128::from_be_bytes(bytes[1..17].try_into().unwrap());
                    let scale = u8::from_be_bytes(bytes[18..19].try_into().unwrap());
                    Decimal128::new(scale, value).map_or_else(
                        |_| widen_decimal(scale, i256::from(value)),
                        Number::Decimal128,
                    )
                }
                33 => {
                    let value = i256::from_be_bytes(bytes[1..33].try_into().unwrap());
                    let scale = u8::from_be_bytes(bytes[33..34].try_into().unwrap());
                    Decimal256::new(scale, value)
                        .map_or_else(|_| widen_decimal(scale, value), Number::Decimal256)
                }
                34 => {
                    // Compatible with deprecated Decimal256 formats, including precision
                    let value = i256::from_be_bytes(bytes[1..33].try_into().unwrap());
                    let scale = u8::from_be_bytes(bytes[34..35].try_into().unwrap());
                    Decimal256::new(scale, value)
                        .map_or_else(|_| widen_decimal(scale, value), Number::Decimal256)
                }
                _ => {
                    return Err(Error::InvalidJsonbNumber);
                }
            },
            _ => {
                return Err(Error::InvalidJsonbNumber);
            }
        };
        Ok(num)
    }
}

/// Reads a stored decimal whose scale or digits exceed the precision of its
/// type as the narrowest wider decimal that holds it, or as the nearest `f64`
/// beyond precision 76.
///
/// Encoding rejects such decimals, but older writers stored them: an earlier
/// Avro import, for example, wrote `0.0000000000000000001` as
/// `Decimal64 { scale: 19, value: 1 }`. Reading them by their value keeps
/// that data readable and orders it by value.
fn widen_decimal(scale: u8, value: i256) -> Number {
    if let Some(d) = i128::try_from(value)
        .ok()
        .and_then(|value| Decimal128::new(scale, value).ok())
    {
        return Number::Decimal128(d);
    }
    match Decimal256::new(scale, value) {
        Ok(d) => Number::Decimal256(d),
        Err(_) => Number::Float64(Decimal256 { scale, value }.to_float64()),
    }
}

impl ExtensionValue<'_> {
    /// Appends the comparable encoding of this value: its type byte, then
    /// its fields in the order `PartialOrd` compares them.
    ///
    /// Signed fields are written big-endian with the sign bit flipped, so
    /// negative values sort before positive ones. The raw payload has them
    /// in two's complement, which sorted `Date { value: -1 }` after
    /// `Date { value: 0 }`, and it holds a `TimestampTz` offset after the
    /// instant.
    pub(crate) fn write_comparable(&self, buf: &mut Vec<u8>) {
        let i32_key = |v: i32| (v as u32 ^ 1 << 31).to_be_bytes();
        let i64_key = |v: i64| (v as u64 ^ 1 << 63).to_be_bytes();
        match self {
            ExtensionValue::Binary(v) => {
                buf.push(EXTENSION_BINARY);
                push_comparable_bytes(buf, v);
            }
            ExtensionValue::Date(v) => {
                buf.push(EXTENSION_DATE);
                buf.extend_from_slice(&i32_key(v.value));
            }
            ExtensionValue::Timestamp(v) => {
                buf.push(EXTENSION_TIMESTAMP);
                buf.extend_from_slice(&i64_key(v.value));
            }
            ExtensionValue::TimestampTz(v) => {
                buf.push(EXTENSION_TIMESTAMP_TZ);
                buf.extend_from_slice(&i64_key(v.value));
                buf.extend_from_slice(&i32_key(v.offset));
            }
            ExtensionValue::Interval(v) => {
                buf.push(EXTENSION_INTERVAL);
                buf.extend_from_slice(&i32_key(v.months));
                buf.extend_from_slice(&i32_key(v.days));
                buf.extend_from_slice(&i64_key(v.micros));
            }
            ExtensionValue::TimestampNtz(v) => {
                buf.push(EXTENSION_TIMESTAMP_NTZ);
                buf.extend_from_slice(&i64_key(v.value));
            }
        }
    }

    #[inline]
    pub(crate) fn compact_encode<W: Write>(&self, mut writer: W) -> Result<usize> {
        match self {
            ExtensionValue::Binary(v) => {
                writer.write_all(&[EXTENSION_BINARY])?;
                let len = v.len() + 1;
                writer.write_all(v)?;
                Ok(len)
            }
            ExtensionValue::Date(v) => {
                writer.write_all(&[EXTENSION_DATE])?;
                writer.write_all(&v.value.to_be_bytes())?;
                Ok(5)
            }
            ExtensionValue::Timestamp(v) => {
                writer.write_all(&[EXTENSION_TIMESTAMP])?;
                writer.write_all(&v.value.to_be_bytes())?;
                Ok(9)
            }
            ExtensionValue::TimestampTz(v) => {
                writer.write_all(&[EXTENSION_TIMESTAMP_TZ])?;
                writer.write_all(&v.value.to_be_bytes())?;
                writer.write_all(&v.offset.to_be_bytes())?;
                Ok(13)
            }
            ExtensionValue::Interval(v) => {
                writer.write_all(&[EXTENSION_INTERVAL])?;
                writer.write_all(&v.months.to_be_bytes())?;
                writer.write_all(&v.days.to_be_bytes())?;
                writer.write_all(&v.micros.to_be_bytes())?;
                Ok(17)
            }
            ExtensionValue::TimestampNtz(v) => {
                writer.write_all(&[EXTENSION_TIMESTAMP_NTZ])?;
                writer.write_all(&v.value.to_be_bytes())?;
                Ok(9)
            }
        }
    }

    #[inline]
    pub(crate) fn decode(bytes: &[u8]) -> Result<ExtensionValue<'_>> {
        let Some((&ty, payload)) = bytes.split_first() else {
            return Err(Error::InvalidJsonbExtension);
        };
        let len = payload.len();
        let val = match ty {
            EXTENSION_BINARY => ExtensionValue::Binary(payload),
            EXTENSION_DATE => {
                if len != 4 {
                    return Err(Error::InvalidJsonbExtension);
                }
                let value = i32::from_be_bytes(bytes[1..5].try_into().unwrap());

                ExtensionValue::Date(Date { value })
            }
            EXTENSION_TIMESTAMP => {
                if len != 8 {
                    return Err(Error::InvalidJsonbExtension);
                }
                let value = i64::from_be_bytes(bytes[1..9].try_into().unwrap());

                ExtensionValue::Timestamp(Timestamp { value })
            }
            EXTENSION_TIMESTAMP_TZ => {
                if len != 9 && len != 12 {
                    return Err(Error::InvalidJsonbExtension);
                }
                let value = i64::from_be_bytes(bytes[1..9].try_into().unwrap());
                let offset = if len == 9 {
                    let hours = i8::from_be_bytes(bytes[9..10].try_into().unwrap());
                    (hours as i32) * 3_600
                } else {
                    i32::from_be_bytes(bytes[9..13].try_into().unwrap())
                };

                ExtensionValue::TimestampTz(TimestampTz { offset, value })
            }
            EXTENSION_INTERVAL => {
                if len != 16 {
                    return Err(Error::InvalidJsonbExtension);
                }
                let months = i32::from_be_bytes(bytes[1..5].try_into().unwrap());
                let days = i32::from_be_bytes(bytes[5..9].try_into().unwrap());
                let micros = i64::from_be_bytes(bytes[9..17].try_into().unwrap());
                ExtensionValue::Interval(Interval {
                    months,
                    days,
                    micros,
                })
            }
            EXTENSION_TIMESTAMP_NTZ => {
                if len != 8 {
                    return Err(Error::InvalidJsonbExtension);
                }
                let value = i64::from_be_bytes(bytes[1..9].try_into().unwrap());

                ExtensionValue::TimestampNtz(TimestampNtz { value })
            }
            _ => {
                return Err(Error::InvalidJsonbExtension);
            }
        };
        Ok(val)
    }
}

/// Appends `bytes` so that byte-wise comparison orders them as the bytes do
/// and no encoding is a prefix of another: each `0x00` is written as
/// `0x00 0xFF`, followed by the terminator `0x00 0x00`.
///
/// A plain `0` terminator was a prefix of a `\0` in the bytes, so in an
/// array or object the bytes after it decided the order: `["a", 1]` sorted
/// after `["a\u0000"]`.
pub(crate) fn push_comparable_bytes(buf: &mut Vec<u8>, bytes: &[u8]) {
    let mut chunks = bytes.split(|&b| b == 0);
    if let Some(first) = chunks.next() {
        buf.extend_from_slice(first);
    }
    for chunk in chunks {
        buf.extend_from_slice(&[0, 0xFF]);
        buf.extend_from_slice(chunk);
    }
    buf.extend_from_slice(&[0, 0]);
}

/// Decodes a JSONB string payload.
///
/// `RawJsonb` can wrap arbitrary bytes through safe constructors, so string
/// payloads are untrusted and must be validated before being exposed as `str`.
///
/// # Errors
///
/// Returns `Error::InvalidUtf8` if `data` is not valid UTF-8.
#[inline]
pub(super) fn decode_str(data: &[u8]) -> Result<&str> {
    // Most strings are short and ASCII. `is_ascii` is inlined and checks a
    // word at a time, which saves the call into `simdutf8` for each of them.
    if data.is_ascii() {
        // SAFETY: ASCII is valid UTF-8.
        return Ok(unsafe { std::str::from_utf8_unchecked(data) });
    }
    // `simdutf8` validates long strings several times faster than `std`, and
    // falls back to `std` below 64 bytes.
    simdutf8::basic::from_utf8(data).map_err(|_| Error::InvalidUtf8)
}

impl<'a> RawEntry<'a> {
    /// Converts this entry into a `Value`, decoding nested containers.
    ///
    /// `depth` is the number of containers enclosing this entry.
    fn into_value(self, depth: usize) -> Result<Value<'a>> {
        let data = self.payload;
        match self.type_code {
            NULL_TAG => Ok(Value::Null),
            TRUE_TAG => Ok(Value::Bool(true)),
            FALSE_TAG => Ok(Value::Bool(false)),
            NUMBER_TAG => Ok(Value::Number(Number::decode(data)?)),
            STRING_TAG => Ok(Value::String(Cow::Borrowed(decode_str(data)?))),
            EXTENSION_TAG => Ok(match ExtensionValue::decode(data)? {
                ExtensionValue::Binary(v) => Value::Binary(v),
                ExtensionValue::Date(v) => Value::Date(v),
                ExtensionValue::Timestamp(v) => Value::Timestamp(v),
                ExtensionValue::TimestampTz(v) => Value::TimestampTz(v),
                ExtensionValue::Interval(v) => Value::Interval(v),
                ExtensionValue::TimestampNtz(v) => Value::TimestampNtz(v),
            }),
            CONTAINER_TAG => self.container().value_with_depth(depth),
            _ => Err(Error::InvalidJsonb),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_compact_encode_small_matches_compact_encode() {
        let mut numbers = vec![
            Number::Float64(f64::NAN),
            Number::Float64(f64::INFINITY),
            Number::Float64(f64::NEG_INFINITY),
            Number::Float64(-0.0),
            Number::Float64(1.5),
            Number::Decimal64(Decimal64 {
                scale: 2,
                value: -12345,
            }),
            Number::Decimal64(Decimal64 {
                scale: 30,
                value: 1,
            }),
            Number::Decimal128(Decimal128 {
                scale: 2,
                value: 12345,
            }),
        ];
        for shift in 0..64 {
            for delta in [-1_i64, 0, 1] {
                let v = (1_i64 << shift).wrapping_add(delta);
                numbers.push(Number::Int64(v));
                numbers.push(Number::Int64(v.wrapping_neg()));
                numbers.push(Number::UInt64(v as u64));
                numbers.push(Number::UInt64((v as u64) << 1));
            }
        }
        numbers.extend([
            Number::Int64(i64::MIN),
            Number::Int64(i64::MAX),
            Number::UInt64(u64::MAX),
        ]);
        for number in numbers {
            let mut expected = Vec::new();
            let encoded = number.compact_encode(&mut expected);
            match number.compact_encode_small() {
                Ok(Some((bytes, len))) => {
                    assert_eq!(encoded.unwrap(), len, "{number:?}");
                    assert_eq!(&bytes[..len], &expected[..], "{number:?}");
                }
                Ok(None) => {
                    assert!(matches!(
                        number,
                        Number::Decimal128(_) | Number::Decimal256(_)
                    ));
                }
                Err(err) => {
                    assert_eq!(encoded.unwrap_err().to_string(), err.to_string());
                }
            }
        }
    }
}
