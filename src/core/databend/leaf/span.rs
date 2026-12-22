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

use super::super::constants::*;
use super::super::util::decode_str;
use crate::error::Error;
use crate::error::Result;
use crate::extension::ExtensionValue;
use crate::Number;
use crate::RawJsonb;

/// What a leaf holds, as [`RawJsonb::visit_leaves`] found it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum LeafKind {
    Null,
    False,
    True,
    /// An unsigned integer, including zero.
    UInt64,
    Int64,
    /// A float, including NaN and the infinities.
    Float64,
    /// A decimal as it is stored. Its value is a wider decimal or a
    /// `Float64` if the stored one is out of the range of its type.
    Decimal,
    String,
    Binary,
    Date,
    Timestamp,
    TimestampTz,
    TimestampNtz,
    Interval,
    /// An array: an empty one, or one that the visitor has as a leaf.
    Array,
    /// An object: an empty one, or one that the visitor has as a leaf.
    Object,
}

/// The value of a leaf, decoded.
#[derive(Debug, Clone)]
#[non_exhaustive]
pub enum LeafValue<'a> {
    Null,
    Bool(bool),
    Number(Number),
    String(&'a str),
    Extension(ExtensionValue<'a>),
    /// An array: an empty one, or one that the visitor has as a leaf.
    Array(RawJsonb<'a>),
    /// An object: an empty one, or one that the visitor has as a leaf.
    Object(RawJsonb<'a>),
}

/// Where a leaf is: its kind and the range of its payload in the bytes that
/// were visited.
///
/// It is 16 bytes on 64-bit targets and borrows nothing, so that a caller can
/// keep one for each leaf and decode it later with [`LeafSpan::value`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LeafSpan {
    kind: LeafKind,
    /// Whether this is an array or an object with nothing in it.
    empty_container: bool,
    len: u32,
    offset: usize,
}

impl LeafSpan {
    pub(super) fn new(kind: LeafKind, offset: usize, len: usize) -> Self {
        // A payload is a member of a container, whose `JEntry` holds its
        // length in 28 bits.
        let len = len as u32;
        Self {
            kind,
            empty_container: false,
            len,
            offset,
        }
    }

    /// An array or an object, which is `empty` if it has nothing in it.
    pub(super) fn container(kind: LeafKind, offset: usize, len: usize, empty: bool) -> Self {
        Self {
            empty_container: empty,
            ..Self::new(kind, offset, len)
        }
    }

    pub fn kind(&self) -> LeafKind {
        self.kind
    }

    /// The offset of the payload in the bytes that were visited: the bytes
    /// of the value, without the `JEntry` that stores its type and length.
    pub fn payload_offset(&self) -> usize {
        self.offset
    }

    /// The length of the payload in bytes: zero for null and booleans. The
    /// length of the leaf as a JSONB value of its own is
    /// [`LeafSpan::jsonb_len`].
    pub fn payload_len(&self) -> usize {
        self.len as usize
    }

    /// Whether the leaf is an array or an object with nothing in it. An
    /// array or object that is not empty is a leaf because the visitor chose
    /// to have it as one.
    pub fn is_empty_container(&self) -> bool {
        self.empty_container
    }

    /// The width in bits of the type that a decimal is stored as: 64, 128
    /// or 256. `None` if the leaf is not a decimal.
    ///
    /// [`LeafSpan::value`] gives a wider decimal, or a `Float64`, for one
    /// that is out of the range of the type it is stored as, which older
    /// writers stored.
    pub fn decimal_bits(&self) -> Option<u32> {
        // The payload is the type of the number, the value, a byte of
        // precision in the deprecated formats, and the scale.
        match (self.kind, self.len) {
            (LeafKind::Decimal, 10) => Some(64),
            (LeafKind::Decimal, 18 | 19) => Some(128),
            (LeafKind::Decimal, 34 | 35) => Some(256),
            _ => None,
        }
    }

    /// The scale of a decimal, read from `buf` as in [`LeafSpan::value`]
    /// without decoding the value. `None` if the leaf is not a decimal or is
    /// outside `buf`.
    pub fn decimal_scale(&self, buf: &[u8]) -> Option<u8> {
        if self.kind != LeafKind::Decimal {
            return None;
        }
        self.payload(buf).ok()?.last().copied()
    }

    /// The same leaf in a buffer that holds the visited bytes at `base`.
    #[must_use]
    pub fn rebase(self, base: usize) -> Self {
        Self {
            offset: self.offset + base,
            ..self
        }
    }

    /// The bytes of the payload in `buf`.
    fn payload<'a>(&self, buf: &'a [u8]) -> Result<&'a [u8]> {
        let end = self.offset.checked_add(self.payload_len());
        end.and_then(|end| buf.get(self.offset..end))
            .ok_or(Error::InvalidJsonb)
    }

    /// Decodes the leaf from `buf`, the bytes that were visited, or a buffer
    /// that holds them if the span was moved there with
    /// [`LeafSpan::rebase`].
    ///
    /// # Errors
    ///
    /// Returns an error if `buf` does not hold a value of this kind at the
    /// span, as when it is not the buffer the span is for.
    pub fn value<'a>(&self, buf: &'a [u8]) -> Result<LeafValue<'a>> {
        let payload = self.payload(buf)?;
        Ok(match self.kind {
            LeafKind::Null => LeafValue::Null,
            LeafKind::False => LeafValue::Bool(false),
            LeafKind::True => LeafValue::Bool(true),
            LeafKind::UInt64 | LeafKind::Int64 | LeafKind::Float64 | LeafKind::Decimal => {
                LeafValue::Number(Number::decode(payload)?)
            }
            LeafKind::String => LeafValue::String(decode_str(payload)?),
            LeafKind::Binary
            | LeafKind::Date
            | LeafKind::Timestamp
            | LeafKind::TimestampTz
            | LeafKind::TimestampNtz
            | LeafKind::Interval => LeafValue::Extension(ExtensionValue::decode(payload)?),
            LeafKind::Array => LeafValue::Array(RawJsonb::new(payload)),
            LeafKind::Object => LeafValue::Object(RawJsonb::new(payload)),
        })
    }

    /// The `JEntry` type of the leaf as a scalar, or `None` for a container.
    fn scalar_tag(&self) -> Option<u32> {
        Some(match self.kind {
            LeafKind::Null => NULL_TAG,
            LeafKind::False => FALSE_TAG,
            LeafKind::True => TRUE_TAG,
            LeafKind::UInt64 | LeafKind::Int64 | LeafKind::Float64 | LeafKind::Decimal => {
                NUMBER_TAG
            }
            LeafKind::String => STRING_TAG,
            LeafKind::Binary
            | LeafKind::Date
            | LeafKind::Timestamp
            | LeafKind::TimestampTz
            | LeafKind::TimestampNtz
            | LeafKind::Interval => EXTENSION_TAG,
            LeafKind::Array | LeafKind::Object => return None,
        })
    }

    /// The size in bytes of the leaf as a JSONB value of its own, which
    /// [`LeafSpan::write_jsonb_to`] writes.
    pub fn jsonb_len(&self) -> usize {
        match self.kind {
            LeafKind::Array | LeafKind::Object => self.payload_len(),
            _ => 8 + self.payload_len(),
        }
    }

    /// Appends the leaf to `out` as a JSONB value of its own, copied from
    /// `buf` as in [`LeafSpan::value`].
    ///
    /// # Errors
    ///
    /// Returns `Error::InvalidJsonb` if the span is outside `buf`.
    pub fn write_jsonb_to(&self, buf: &[u8], out: &mut Vec<u8>) -> Result<()> {
        let payload = self.payload(buf)?;
        if let Some(tag) = self.scalar_tag() {
            out.extend_from_slice(&SCALAR_CONTAINER_TAG.to_be_bytes());
            out.extend_from_slice(&(tag | self.len).to_be_bytes());
        }
        out.extend_from_slice(payload);
        Ok(())
    }
}

/// A leaf that [`RawJsonb::visit_leaves`] found, which it has validated.
///
/// It tells what the leaf is, reading the visited bytes where it needs to.
/// Its [`LeafSpan`] is what a caller keeps of it, to decode or copy the leaf
/// later from a buffer that holds those bytes.
#[derive(Debug, Clone, Copy)]
pub struct Leaf<'a> {
    pub(super) span: LeafSpan,
    pub(super) doc: &'a [u8],
}

impl<'a> Leaf<'a> {
    /// Where the leaf is in the bytes that are being visited.
    pub fn span(&self) -> LeafSpan {
        self.span
    }

    pub fn kind(&self) -> LeafKind {
        self.span.kind
    }

    /// Whether the leaf is an array or an object with nothing in it; see
    /// [`LeafSpan::is_empty_container`].
    pub fn is_empty_container(&self) -> bool {
        self.span.is_empty_container()
    }

    /// The width of the type a decimal is stored as; see
    /// [`LeafSpan::decimal_bits`].
    pub fn decimal_bits(&self) -> Option<u32> {
        self.span.decimal_bits()
    }

    /// Decodes the leaf; see [`LeafSpan::value`].
    pub fn value(&self) -> Result<LeafValue<'a>> {
        self.span.value(self.doc)
    }

    /// The scale of a decimal; see [`LeafSpan::decimal_scale`].
    pub fn decimal_scale(&self) -> Option<u8> {
        self.span.decimal_scale(self.doc)
    }
}

/// Validates a scalar with the `JEntry` type `type_code`, and returns its kind.
///
/// # Errors
///
/// Returns an error if a string is not UTF-8, if a number or an extension
/// value has a type or a length that no encoder writes, or
/// `Error::InvalidJsonb` if `type_code` is not the type of a scalar.
#[inline]
pub(super) fn scalar_kind(type_code: u32, payload: &[u8]) -> Result<LeafKind> {
    match type_code {
        NULL_TAG => Ok(LeafKind::Null),
        FALSE_TAG => Ok(LeafKind::False),
        TRUE_TAG => Ok(LeafKind::True),
        STRING_TAG => decode_str(payload).map(|_| LeafKind::String),
        NUMBER_TAG => number_kind(payload),
        EXTENSION_TAG => extension_kind(payload),
        _ => Err(Error::InvalidJsonb),
    }
}

/// The kind of an encoded number. Checks the lengths that `Number::decode`
/// accepts, without decoding.
#[inline]
fn number_kind(payload: &[u8]) -> Result<LeafKind> {
    let Some((&ty, rest)) = payload.split_first() else {
        return Err(Error::InvalidJsonbNumber);
    };
    match (ty, rest.len()) {
        (NUMBER_ZERO, 0) => Ok(LeafKind::UInt64),
        (NUMBER_NAN | NUMBER_INF | NUMBER_NEG_INF, 0) => Ok(LeafKind::Float64),
        (NUMBER_INT, 1 | 2 | 4 | 8) => Ok(LeafKind::Int64),
        (NUMBER_UINT, 1 | 2 | 4 | 8) => Ok(LeafKind::UInt64),
        (NUMBER_FLOAT, 8) => Ok(LeafKind::Float64),
        (NUMBER_DECIMAL, 9 | 17 | 18 | 33 | 34) => Ok(LeafKind::Decimal),
        _ => Err(Error::InvalidJsonbNumber),
    }
}

/// The kind of an encoded extension value. Checks the lengths that
/// `ExtensionValue::decode` accepts, without decoding.
#[inline]
fn extension_kind(payload: &[u8]) -> Result<LeafKind> {
    let Some((&ty, rest)) = payload.split_first() else {
        return Err(Error::InvalidJsonbExtension);
    };
    match (ty, rest.len()) {
        (EXTENSION_BINARY, _) => Ok(LeafKind::Binary),
        (EXTENSION_DATE, 4) => Ok(LeafKind::Date),
        (EXTENSION_TIMESTAMP, 8) => Ok(LeafKind::Timestamp),
        (EXTENSION_TIMESTAMP_TZ, 9 | 12) => Ok(LeafKind::TimestampTz),
        (EXTENSION_TIMESTAMP_NTZ, 8) => Ok(LeafKind::TimestampNtz),
        (EXTENSION_INTERVAL, 16) => Ok(LeafKind::Interval),
        _ => Err(Error::InvalidJsonbExtension),
    }
}
