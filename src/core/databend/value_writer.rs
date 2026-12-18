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

//! Single-buffer binary encoding for callers that know container sizes.
//!
//! The single-buffer writer and object templates come from Databend's VARIANT
//! writer (`src/query/expression/src/types/jsonb_writer.rs`, commit `b484642f55`).

use std::cmp::Ordering;
use std::iter;

use super::constants::*;
use super::entry::Entries;
use super::entry::RawEntry;
use super::jentry::encode_container_header;
use super::jentry::JEntry;
use crate::constants::enter_container;
use crate::error::Result;
use crate::i256;
use crate::Date;
use crate::Decimal128;
use crate::Decimal256;
use crate::Decimal64;
use crate::Error;
use crate::ExtensionValue;
use crate::Interval;
use crate::Number;
use crate::RawJsonb;
use crate::Timestamp;
use crate::TimestampNtz;
use crate::TimestampTz;

/// The complete binary encoding of a top-level JSON null.
pub const JSONB_NULL: &[u8] =
    &((SCALAR_CONTAINER_TAG as u64) << 32 | NULL_TAG as u64).to_be_bytes();

/// Appends one JSONB value to `out` without building a [`crate::Value`] tree.
///
/// The callback must write exactly one value. On error or unwinding, `out`
/// retains its original contents, though it may have grown its capacity.
///
/// # Examples
///
/// ```
/// use jsonb::write_jsonb_to;
/// use jsonb::RawJsonb;
///
/// # fn main() -> Result<(), jsonb::Error> {
/// let items = ["one", "two"];
/// let mut out = Vec::new();
/// write_jsonb_to(&mut out, |w| w.array(items.len(), |i, item| item.string(items[i])))?;
/// assert_eq!(RawJsonb::new(&out).to_string(), r#"["one","two"]"#);
/// # Ok(())
/// # }
/// ```
///
/// # Errors
///
/// Propagates errors from `write`. Returns [`Error::InvalidWriterUsage`] if
/// the callback finishes without writing a value. Each writer accepts only
/// one successful write.
#[inline]
pub fn write_jsonb_to(
    out: &mut Vec<u8>,
    write: impl FnOnce(&mut ValueWriter<'_>) -> Result<()>,
) -> Result<()> {
    write_one(out, Target::Root, 0, write)
}

/// A writer for a single root value or container member.
///
/// A failed method call leaves the writer ready to retry; after a successful
/// call, further writes to the same writer return [`Error::InvalidWriterUsage`].
/// A member callback that writes no value fails with the same error.
#[derive(Debug)]
pub struct ValueWriter<'out> {
    out: &'out mut Vec<u8>,
    // `None` means this writer has successfully written its value.
    target: Option<Target>,
    depth: usize,
}

#[derive(Debug, Clone, Copy)]
enum Target {
    Root,
    Member(usize),
}

/// How [`ObjectTemplate::try_new`] and [`ValueWriter::object_from_sorted_keys`]
/// handle repeated object keys.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub enum DuplicateKeyPolicy {
    /// Return [`Error::ObjectDuplicateKey`] instead of writing the object.
    #[default]
    Reject,
    /// Write only the value of the last occurrence of each key.
    KeepLast,
}

/// Pre-encoded header, JEntries and key bytes of an object with fixed keys.
#[derive(Debug, Clone)]
pub struct ObjectTemplate {
    prefix: Vec<u8>,
    value_slots: usize,
    len: usize,
    source_indices: Option<Box<[usize]>>,
}

impl ObjectTemplate {
    /// Prepares a template from keys in nondecreasing byte order.
    ///
    /// With [`DuplicateKeyPolicy::KeepLast`], the template retains the last index of
    /// each key, so writing with it never visits earlier occurrences.
    ///
    /// # Errors
    ///
    /// Returns [`Error::ObjectDuplicateKey`] for repeated keys in
    /// [`DuplicateKeyPolicy::Reject`] mode, [`Error::InvalidObject`] for keys out of
    /// order or an incorrect iterator length, or [`Error::ValueTooLarge`] if a
    /// key or the retained count exceeds its JSONB length field.
    pub fn try_new<'key>(
        keys: impl ExactSizeIterator<Item = &'key str> + Clone,
        duplicate_key_policy: DuplicateKeyPolicy,
    ) -> Result<Self> {
        let keys = SortedKeys::new(keys, duplicate_key_policy)?;
        let source_indices = keys
            .has_duplicates()
            .then(|| keys.retained().map(|(i, _)| i).collect());
        let mut prefix = Vec::new();
        let mut object = ObjectWriter::begin(&mut prefix, keys.len, 0)?;
        keys.write_keys(&mut object)?;
        let value_slots = object.first_value_slot;
        Ok(Self {
            prefix,
            value_slots,
            len: keys.len,
            source_indices,
        })
    }
}

/// Object keys checked to be in nondecreasing byte order, with repeated keys
/// allowed only by [`DuplicateKeyPolicy::KeepLast`].
///
/// The keys are iterated once to check them and again to write them, so the
/// iterator must yield the same keys each time it is cloned.
struct SortedKeys<I> {
    keys: I,
    /// The number of distinct keys, which is the object length.
    len: usize,
    input_len: usize,
}

impl<'key, I: ExactSizeIterator<Item = &'key str> + Clone> SortedKeys<I> {
    fn new(keys: I, duplicate_key_policy: DuplicateKeyPolicy) -> Result<Self> {
        let input_len = keys.len();
        let mut len = 0;
        let mut seen = 0;
        let mut prev: Option<&str> = None;
        for key in keys.clone() {
            seen += 1;
            match prev.map(|prev| prev.cmp(key)) {
                None | Some(Ordering::Less) => len += 1,
                Some(Ordering::Equal) if duplicate_key_policy == DuplicateKeyPolicy::KeepLast => {}
                Some(Ordering::Equal) => return Err(Error::ObjectDuplicateKey),
                Some(Ordering::Greater) => return Err(Error::InvalidObject),
            }
            prev = Some(key);
        }
        if seen != input_len {
            return Err(Error::InvalidObject);
        }
        Ok(Self {
            keys,
            len,
            input_len,
        })
    }

    fn has_duplicates(&self) -> bool {
        self.len != self.input_len
    }

    /// Each retained key with the input index of its last occurrence.
    fn retained(&self) -> impl Iterator<Item = (usize, &'key str)> {
        let mut keys = self.keys.clone().enumerate().peekable();
        iter::from_fn(move || {
            let (mut last, key) = keys.next()?;
            while let Some((i, _)) = keys.next_if(|&(_, next)| next == key) {
                last = i;
            }
            Some((last, key))
        })
    }

    /// Writes the retained keys, whose order `new` has already checked.
    fn write_keys(&self, object: &mut ObjectWriter<'_>) -> Result<()> {
        if self.has_duplicates() {
            for (_, key) in self.retained() {
                object.push_key(key)?;
            }
        } else {
            for key in self.keys.clone() {
                object.push_key(key)?;
            }
        }
        if object.key_slot != object.first_value_slot {
            return Err(Error::InvalidObject);
        }
        Ok(())
    }
}

impl ValueWriter<'_> {
    /// Writes JSON null.
    ///
    /// # Errors
    ///
    /// Returns an error if this writer already contains a value.
    #[inline]
    pub fn null(&mut self) -> Result<()> {
        self.scalar(|_| Ok(JEntry::make_null_jentry()))
    }

    /// Writes a boolean.
    ///
    /// # Errors
    ///
    /// Returns an error if this writer already contains a value.
    #[inline]
    pub fn boolean(&mut self, value: bool) -> Result<()> {
        self.scalar(|_| {
            Ok(if value {
                JEntry::make_true_jentry()
            } else {
                JEntry::make_false_jentry()
            })
        })
    }

    /// Writes a UTF-8 string.
    ///
    /// # Errors
    ///
    /// Returns an error if this writer already contains a value or the string
    /// length does not fit in a JEntry.
    #[inline]
    pub fn string(&mut self, value: &str) -> Result<()> {
        self.scalar(|out| {
            let entry = JEntry::make_string_jentry(value.len())?;
            out.extend_from_slice(value.as_bytes());
            Ok(entry)
        })
    }

    /// Writes a number using its compact JSONB representation.
    ///
    /// # Errors
    ///
    /// Returns an error if this writer already contains a value or the number
    /// is a decimal outside the precision or scale supported by its variant.
    #[inline]
    pub fn number(&mut self, value: Number) -> Result<()> {
        self.scalar(|out| JEntry::make_number_jentry(value.compact_encode(out)?))
    }

    /// Writes a signed integer in its compact JSONB representation.
    ///
    /// # Errors
    /// Returns an error if this writer already contains a value.
    #[inline]
    pub fn int64(&mut self, value: i64) -> Result<()> {
        self.number(Number::Int64(value))
    }

    /// Writes an unsigned integer in its compact JSONB representation.
    ///
    /// # Errors
    /// Returns an error if this writer already contains a value.
    #[inline]
    pub fn uint64(&mut self, value: u64) -> Result<()> {
        self.number(Number::UInt64(value))
    }

    /// Writes a double-precision floating-point number, including NaN and infinities.
    ///
    /// # Errors
    /// Returns an error if this writer already contains a value.
    #[inline]
    pub fn float64(&mut self, value: f64) -> Result<()> {
        self.number(Number::Float64(value))
    }

    /// Writes a 64-bit decimal from its scale and unscaled integer.
    ///
    /// # Errors
    /// Returns an error if already written or if [`Decimal64::new`] would reject the decimal.
    #[inline]
    pub fn decimal64(&mut self, scale: u8, value: i64) -> Result<()> {
        self.number(Number::Decimal64(Decimal64 { scale, value }))
    }

    /// Writes a 128-bit decimal from its scale and unscaled integer.
    ///
    /// # Errors
    /// Returns an error if already written or if [`Decimal128::new`] would reject the decimal.
    #[inline]
    pub fn decimal128(&mut self, scale: u8, value: i128) -> Result<()> {
        self.number(Number::Decimal128(Decimal128 { scale, value }))
    }

    /// Writes a 256-bit decimal from its scale and unscaled integer.
    ///
    /// # Errors
    /// Returns an error if already written or if [`Decimal256::new`] would reject the decimal.
    #[inline]
    pub fn decimal256(&mut self, scale: u8, value: i256) -> Result<()> {
        self.number(Number::Decimal256(Decimal256 { scale, value }))
    }

    /// Writes a JSONB extension value such as a binary string or a timestamp.
    ///
    /// # Errors
    ///
    /// Returns an error if this writer already contains a value or the
    /// extension payload does not fit in a JEntry.
    #[inline]
    pub fn extension(&mut self, value: ExtensionValue<'_>) -> Result<()> {
        self.scalar(|out| {
            if let ExtensionValue::Binary(bytes) = &value {
                JEntry::make_extension_jentry(bytes.len().saturating_add(1))?;
            }
            JEntry::make_extension_jentry(value.compact_encode(out)?)
        })
    }

    /// Writes a binary payload, which need not be valid UTF-8.
    ///
    /// # Errors
    /// Returns an error if already written or the tagged payload is too large.
    #[inline]
    pub fn binary(&mut self, bytes: &[u8]) -> Result<()> {
        self.extension(ExtensionValue::Binary(bytes))
    }

    /// Writes a date as the number of days since the Unix epoch.
    ///
    /// # Errors
    /// Returns an error if this writer already contains a value.
    #[inline]
    pub fn date(&mut self, days: i32) -> Result<()> {
        self.extension(ExtensionValue::Date(Date { value: days }))
    }

    /// Writes a UTC timestamp as microseconds since the Unix epoch.
    ///
    /// # Errors
    /// Returns an error if this writer already contains a value.
    #[inline]
    pub fn timestamp(&mut self, micros: i64) -> Result<()> {
        self.extension(ExtensionValue::Timestamp(Timestamp { value: micros }))
    }

    /// Writes a UTC timestamp and its original offset from UTC in seconds.
    ///
    /// # Errors
    /// Returns an error if this writer already contains a value.
    #[inline]
    pub fn timestamp_tz(&mut self, micros: i64, offset_seconds: i32) -> Result<()> {
        self.extension(ExtensionValue::TimestampTz(TimestampTz {
            value: micros,
            offset: offset_seconds,
        }))
    }

    /// Writes a timezone-free timestamp as microseconds from 1970-01-01 00:00:00.
    ///
    /// # Errors
    /// Returns an error if this writer already contains a value.
    #[inline]
    pub fn timestamp_ntz(&mut self, micros: i64) -> Result<()> {
        self.extension(ExtensionValue::TimestampNtz(TimestampNtz { value: micros }))
    }

    /// Writes an interval with separate month, day and microsecond components.
    ///
    /// # Errors
    /// Returns an error if this writer already contains a value.
    #[inline]
    pub fn interval(&mut self, months: i32, days: i32, micros: i64) -> Result<()> {
        self.extension(ExtensionValue::Interval(Interval {
            months,
            days,
            micros,
        }))
    }

    /// Writes an array, calling `write` once per element in index order.
    ///
    /// # Errors
    ///
    /// Propagates callback errors and rejects missing elements, writes to an
    /// already filled writer, and arrays exceeding the length or depth limit.
    #[inline]
    pub fn array(
        &mut self,
        len: usize,
        write: impl FnMut(usize, &mut ValueWriter<'_>) -> Result<()>,
    ) -> Result<()> {
        self.container(|out, depth| {
            let header = encode_container_header(ARRAY_CONTAINER_TAG, len)?;
            let slots = reserve_entries(out, header, len)?;
            write_members(out, slots, depth, len, 0..len, write)
        })
    }

    /// Writes an object from a callback that supplies all keys, then all values.
    ///
    /// # Errors
    ///
    /// Propagates callback errors and rejects incomplete objects, writes to an
    /// already filled writer, and objects exceeding the length or depth limit.
    #[inline]
    pub fn object(
        &mut self,
        len: usize,
        write: impl FnOnce(&mut ObjectWriter<'_>) -> Result<()>,
    ) -> Result<()> {
        self.container(|out, depth| {
            let mut object = ObjectWriter::begin(out, len, depth)?;
            write(&mut object)?;
            if object.value_slot != object.slots_end {
                return Err(Error::InvalidObject);
            }
            Ok(())
        })
    }

    /// Writes an object from keys in nondecreasing byte order.
    ///
    /// `write` receives the original index in `keys` of each retained key, in
    /// key order. With [`DuplicateKeyPolicy::KeepLast`], earlier occurrences are
    /// neither written nor validated: their callbacks are never called. `keys`
    /// is cloned to iterate it more than once and must yield the same keys
    /// each time; no intermediate object is allocated.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidObject`] for out-of-order keys or an incorrect
    /// iterator length, or [`Error::ObjectDuplicateKey`] for repeated keys in
    /// [`DuplicateKeyPolicy::Reject`] mode. Propagates callback errors and
    /// rejects writes to a filled writer or objects exceeding the length or
    /// depth limit.
    #[inline]
    pub fn object_from_sorted_keys<'key>(
        &mut self,
        keys: impl ExactSizeIterator<Item = &'key str> + Clone,
        duplicate_key_policy: DuplicateKeyPolicy,
        write: impl FnMut(usize, &mut ValueWriter<'_>) -> Result<()>,
    ) -> Result<()> {
        self.container(|out, depth| {
            let keys = SortedKeys::new(keys, duplicate_key_policy)?;
            let mut object = ObjectWriter::begin(out, keys.len, depth)?;
            keys.write_keys(&mut object)?;
            let slots = object.first_value_slot;
            if keys.has_duplicates() {
                let indices = keys.retained().map(|(i, _)| i);
                write_members(out, slots, depth, keys.len, indices, write)
            } else {
                write_members(out, slots, depth, keys.len, 0..keys.len, write)
            }
        })
    }

    /// Writes an object with precomputed keys, calling `write` in key order.
    ///
    /// Each callback receives the retained key's index in the original input to
    /// [`ObjectTemplate::try_new`]. Discarded values are not written or validated.
    ///
    /// # Errors
    ///
    /// Propagates callback errors and rejects missing values, writes to an
    /// already filled writer, and objects exceeding the length or depth limit.
    #[inline]
    pub fn object_with_template(
        &mut self,
        template: &ObjectTemplate,
        write: impl FnMut(usize, &mut ValueWriter<'_>) -> Result<()>,
    ) -> Result<()> {
        self.container(|out, depth| {
            let slots = out.len() + template.value_slots;
            out.extend_from_slice(&template.prefix);
            let len = template.len;
            match &template.source_indices {
                Some(indices) => {
                    write_members(out, slots, depth, len, indices.iter().copied(), write)
                }
                None => write_members(out, slots, depth, len, 0..len, write),
            }
        })
    }

    /// Copies an encoded JSONB value without decoding its scalar payloads.
    ///
    /// Checks container headers, JEntries, payload bounds and nesting depth.
    /// This is not full validation: scalar contents, UTF-8, key ordering and
    /// uniqueness are not checked. As with the readers, trailing bytes beyond
    /// the described payloads are tolerated. A scalar copies only the payload
    /// described by its JEntry; an array or object is copied whole.
    ///
    /// # Errors
    ///
    /// Returns an error if this writer already contains a value, the structure
    /// is invalid, or the value exceeds the length or remaining depth limit.
    pub fn raw(&mut self, raw: RawJsonb<'_>) -> Result<()> {
        let entry = RawEntry::from_jsonb(raw)?;
        if entry.is_container() {
            self.write(|out, target, depth| {
                let member = match target {
                    Target::Root => None,
                    Target::Member(slot) => {
                        Some((slot, JEntry::make_container_jentry(entry.payload.len())?))
                    }
                };
                check_raw_container(raw, depth)?;
                out.extend_from_slice(entry.payload);
                if let Some((mut slot, jentry)) = member {
                    jentry.write_at(out, &mut slot);
                }
                Ok(())
            })
        } else {
            self.scalar(|out| {
                entry.item_type()?;
                out.extend_from_slice(entry.payload);
                Ok(JEntry {
                    type_code: entry.type_code,
                    // RawEntry read the payload using the 28-bit length.
                    length: entry.payload.len() as u32,
                })
            })
        }
    }

    #[inline]
    fn scalar(&mut self, encode: impl FnOnce(&mut Vec<u8>) -> Result<JEntry>) -> Result<()> {
        self.write(|out, target, _| {
            let mut slot = match target {
                Target::Root => reserve_entries(out, SCALAR_CONTAINER_TAG, 1)?,
                Target::Member(slot) => slot,
            };
            encode(out)?.write_at(out, &mut slot);
            Ok(())
        })
    }

    #[inline]
    fn container(&mut self, encode: impl FnOnce(&mut Vec<u8>, usize) -> Result<()>) -> Result<()> {
        self.write(|out, target, depth| {
            let start = out.len();
            encode(out, enter_container(depth)?)?;
            if let Target::Member(mut slot) = target {
                JEntry::make_container_jentry(out.len() - start)?.write_at(out, &mut slot);
            }
            Ok(())
        })
    }

    #[inline]
    fn write(
        &mut self,
        encode: impl FnOnce(&mut Vec<u8>, Target, usize) -> Result<()>,
    ) -> Result<()> {
        let target = self.target.ok_or(Error::InvalidWriterUsage)?;
        let mut append = Append::new(self.out);
        encode(append.out, target, self.depth)?;
        append.commit();
        self.target = None;
        Ok(())
    }
}

/// Writes the members of an object of known size without buffering its keys
/// separately. Supply all keys in byte order before writing any values.
#[derive(Debug)]
pub struct ObjectWriter<'out> {
    out: &'out mut Vec<u8>,
    depth: usize,
    key_slot: usize,
    first_value_slot: usize,
    value_slot: usize,
    slots_end: usize,
    last_key_len: Option<usize>,
}

impl ObjectWriter<'_> {
    fn begin(out: &mut Vec<u8>, len: usize, depth: usize) -> Result<ObjectWriter<'_>> {
        let header = encode_container_header(OBJECT_CONTAINER_TAG, len)?;
        let key_slot = reserve_entries(out, header, 2 * len)?;
        let first_value_slot = key_slot + 4 * len;
        let slots_end = out.len();
        Ok(ObjectWriter {
            out,
            depth,
            key_slot,
            first_value_slot,
            value_slot: first_value_slot,
            slots_end,
            last_key_len: None,
        })
    }

    /// Writes the next key. Keys must be in strictly increasing byte order.
    ///
    /// # Errors
    ///
    /// Returns [`Error::ObjectDuplicateKey`] for an adjacent duplicate,
    /// [`Error::ValueTooLarge`] for an oversized key, or [`Error::InvalidObject`]
    /// for an out-of-order or excess key.
    pub fn key(&mut self, key: &str) -> Result<()> {
        if self.key_slot == self.first_value_slot {
            return Err(Error::InvalidObject);
        }
        if let Some(len) = self.last_key_len {
            match self.out[self.out.len() - len..].cmp(key.as_bytes()) {
                Ordering::Greater => return Err(Error::InvalidObject),
                Ordering::Equal => return Err(Error::ObjectDuplicateKey),
                Ordering::Less => (),
            }
        }
        self.push_key(key)
    }

    /// Writes the next key without comparing it with the previous key.
    fn push_key(&mut self, key: &str) -> Result<()> {
        if self.key_slot == self.first_value_slot {
            return Err(Error::InvalidObject);
        }
        let entry = JEntry::make_string_jentry(key.len())?;
        self.out.extend_from_slice(key.as_bytes());
        entry.write_at(self.out, &mut self.key_slot);
        self.last_key_len = Some(key.len());
        Ok(())
    }

    /// Writes the next value, in the same order as the keys were written.
    /// The callback must write exactly one value.
    ///
    /// # Errors
    ///
    /// Returns [`Error::InvalidObject`] if keys are missing or all value slots
    /// are filled, or propagates an error writing the value. On error the
    /// current value slot may be retried.
    #[inline]
    pub fn value(&mut self, write: impl FnOnce(&mut ValueWriter<'_>) -> Result<()>) -> Result<()> {
        if self.key_slot != self.first_value_slot || self.value_slot == self.slots_end {
            return Err(Error::InvalidObject);
        }
        write_one(self.out, Target::Member(self.value_slot), self.depth, write)?;
        self.value_slot += 4;
        Ok(())
    }
}

/// The byte length of the header plus its entry table can overflow on 32-bit
/// targets even when the member count fits in a header.
#[inline]
fn reserve_entries(out: &mut Vec<u8>, header: u32, count: usize) -> Result<usize> {
    let start = out.len();
    let slots = start.checked_add(4).ok_or(Error::ValueTooLarge)?;
    let end = count
        .checked_mul(4)
        .and_then(|bytes| slots.checked_add(bytes))
        .filter(|&end| end <= isize::MAX as usize)
        .ok_or(Error::ValueTooLarge)?;
    out.resize(end, 0);
    out[start..slots].copy_from_slice(&header.to_be_bytes());
    Ok(slots)
}

/// Appends each element of the array `raw` to `out` as a JSONB value of its
/// own, calling `on_value` with the end of `out` after each one. Returns the
/// number of elements, or `None` if `raw` is not an array.
///
/// All of `raw` is checked first with [`RawJsonb::check_decodable`], so on error `out`
/// is unchanged and `on_value` was not called.
pub(crate) fn append_array_values(
    raw: RawJsonb<'_>,
    out: &mut Vec<u8>,
    mut on_value: impl FnMut(usize),
) -> Result<Option<usize>> {
    raw.check_decodable()?;
    let (tag, len) = raw.read_header(0)?;
    if tag != ARRAY_CONTAINER_TAG {
        return Ok(None);
    }
    for entry in Entries::new(raw, len) {
        // `check_decodable` read every entry, so none fails here.
        append_member(entry?, out);
        on_value(out.len());
    }
    Ok(Some(len))
}

/// Appends the value of each member of the object `raw` to `out` as a JSONB
/// value of its own, calling `on_entry` with the key and the end of `out`
/// after each one. Returns the number of members, or `None` if `raw` is not
/// an object.
///
/// All of `raw` is checked first with [`RawJsonb::check_decodable`], so on error `out`
/// is unchanged and `on_entry` was not called.
pub(crate) fn append_object_entries<'a>(
    raw: RawJsonb<'a>,
    out: &mut Vec<u8>,
    mut on_entry: impl FnMut(&'a str, usize),
) -> Result<Option<usize>> {
    raw.check_decodable()?;
    let (tag, len) = raw.read_header(0)?;
    if tag != OBJECT_CONTAINER_TAG {
        return Ok(None);
    }
    let (keys, values) = Entries::object(raw, len)?;
    for (key, value) in keys.zip(values) {
        // `check_decodable` read and checked every entry, so none fails here.
        let key = key?.object_key()?;
        append_member(value?, out);
        on_entry(key, out.len());
    }
    Ok(Some(len))
}

impl RawJsonb<'_> {
    /// Checks that all of this value decodes: what `ValueWriter::raw` checks,
    /// and also that every number and extension value decodes, every string
    /// and key is UTF-8, and the keys of every object are in strictly
    /// increasing byte order, as the encoders write them.
    pub(crate) fn check_decodable(&self) -> Result<()> {
        self.check_decodable_at(0)
    }

    /// [`RawJsonb::check_decodable`] for a value nested `depth` levels deep.
    fn check_decodable_at(&self, depth: usize) -> Result<()> {
        let (tag, len) = self.read_header(0)?;
        match tag {
            ARRAY_CONTAINER_TAG => {
                let depth = enter_container(depth)?;
                for entry in Entries::new(*self, len) {
                    check_decodable_entry(entry?, depth)?;
                }
            }
            OBJECT_CONTAINER_TAG => {
                let depth = enter_container(depth)?;
                let (keys, values) = Entries::object(*self, len)?;
                let mut prev_key: Option<&str> = None;
                for key in keys {
                    let key = key?.object_key()?;
                    if prev_key.is_some_and(|prev| prev >= key) {
                        return Err(Error::InvalidJsonb);
                    }
                    prev_key = Some(key);
                }
                for value in values {
                    check_decodable_entry(value?, depth)?;
                }
            }
            _ => check_decodable_entry(RawEntry::from_jsonb(*self)?, depth)?,
        }
        Ok(())
    }
}

fn check_decodable_entry(entry: RawEntry<'_>, depth: usize) -> Result<()> {
    match entry.type_code {
        CONTAINER_TAG => entry.container().check_decodable_at(depth),
        NUMBER_TAG => Number::decode(entry.payload).map(drop),
        EXTENSION_TAG => ExtensionValue::decode(entry.payload).map(drop),
        // Checks a string as UTF-8, and rejects unknown type codes.
        _ => entry.into_item().map(drop),
    }
}

/// Appends a member as a JSONB value of its own: a container as it is, and a
/// scalar under a scalar header, the bytes `OwnedJsonb::from_item` writes.
#[inline]
fn append_member(entry: RawEntry<'_>, out: &mut Vec<u8>) {
    if entry.is_container() {
        out.extend_from_slice(entry.payload);
    } else {
        let jentry = JEntry {
            type_code: entry.type_code,
            // Read through the 28-bit length field, so it fits.
            length: entry.payload.len() as u32,
        };
        out.extend_from_slice(&SCALAR_CONTAINER_TAG.to_be_bytes());
        out.extend_from_slice(&jentry.encoded().to_be_bytes());
        out.extend_from_slice(entry.payload);
    }
}

fn check_raw_container(raw: RawJsonb<'_>, depth: usize) -> Result<()> {
    let (tag, len) = raw.read_header(0)?;
    let (values, depth) = match tag {
        ARRAY_CONTAINER_TAG => (Entries::new(raw, len), enter_container(depth)?),
        OBJECT_CONTAINER_TAG => {
            let depth = enter_container(depth)?;
            let (_, values) = Entries::object(raw, len)?;
            (values, depth)
        }
        // Like the decoder, allow a legacy container entry that wraps a
        // scalar header. Its JEntry cannot itself be a container.
        _ => return RawEntry::from_jsonb(raw)?.item_type().map(drop),
    };
    for entry in values {
        let entry = entry?;
        if entry.is_container() {
            check_raw_container(entry.container(), depth)?;
        } else {
            // Rejects unknown type codes.
            entry.item_type()?;
        }
    }
    Ok(())
}

/// Writes `len` members into the `JEntry` slots starting at `slots`, passing
/// each callback the next index from `indices`.
#[inline]
fn write_members(
    out: &mut Vec<u8>,
    slots: usize,
    depth: usize,
    len: usize,
    mut indices: impl Iterator<Item = usize>,
    mut write: impl FnMut(usize, &mut ValueWriter<'_>) -> Result<()>,
) -> Result<()> {
    for n in 0..len {
        let i = indices.next().ok_or(Error::InvalidObject)?;
        write_one(out, Target::Member(slots + 4 * n), depth, |child| {
            write(i, child)
        })?;
    }
    Ok(())
}

#[inline]
fn write_one(
    out: &mut Vec<u8>,
    target: Target,
    depth: usize,
    write: impl FnOnce(&mut ValueWriter<'_>) -> Result<()>,
) -> Result<()> {
    let mut append = Append::new(out);
    let mut writer = ValueWriter {
        out: append.out,
        target: Some(target),
        depth,
    };
    write(&mut writer)?;
    if writer.target.is_some() {
        return Err(Error::InvalidWriterUsage);
    }
    append.commit();
    Ok(())
}

// Only newly appended bytes are exposed at the API boundary. A failed member
// callback may have filled its private slot; a retry overwrites that slot,
// and an unfinished container can never be committed.
struct Append<'out> {
    out: &'out mut Vec<u8>,
    start: usize,
}

impl<'out> Append<'out> {
    #[inline]
    fn new(out: &'out mut Vec<u8>) -> Self {
        let start = out.len();
        Self { out, start }
    }

    #[inline]
    fn commit(&mut self) {
        self.start = self.out.len();
    }
}

impl Drop for Append<'_> {
    #[inline]
    fn drop(&mut self) {
        self.out.truncate(self.start);
    }
}
