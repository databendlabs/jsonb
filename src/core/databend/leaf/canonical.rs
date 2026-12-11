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
use super::object_values_start;
use super::pos::scalar_kind;
use super::read_entry;
use super::Entry;
use crate::constants::enter_container;
use crate::error::Error;
use crate::error::Result;
use crate::RawJsonb;

/// Checks that the array or object `raw`, nested in `depth` containers, is as
/// an encoder writes it, with all that is nested in it. A caller can then
/// copy its bytes as a value that every reader reads the same.
///
/// # Errors
///
/// Returns an error for invalid UTF-8, numbers and extension values of a
/// wrong length, entries outside the data, a scalar header, more than 512
/// nested containers, and object keys that are not in order or are repeated.
pub(super) fn check_canonical(raw: RawJsonb<'_>, depth: usize) -> Result<()> {
    let depth = enter_container(depth)?;
    match raw.read_header(0)? {
        (ARRAY_CONTAINER_TAG, len) => {
            let mut offset = 4 + 4 * len;
            for i in 0..len {
                check_value(read_entry(raw, 4 + 4 * i, &mut offset)?, depth)?;
            }
            Ok(())
        }
        (OBJECT_CONTAINER_TAG, len) => {
            let mut key_offset = 4 + 8 * len;
            let mut value_offset = object_values_start(raw, len)?;
            let mut last_key: Option<&[u8]> = None;
            for i in 0..len {
                let key = read_entry(raw, 4 + 4 * i, &mut key_offset)?.payload;
                if last_key.is_some_and(|last| last >= key) {
                    return Err(Error::InvalidJsonb);
                }
                last_key = Some(key);
                decode_str(key)?;
            }
            for i in 0..len {
                let value = read_entry(raw, 4 + 4 * (len + i), &mut value_offset)?;
                check_value(value, depth)?;
            }
            Ok(())
        }
        _ => Err(Error::InvalidJsonb),
    }
}

fn check_value(entry: Entry<'_>, depth: usize) -> Result<()> {
    if entry.type_code == CONTAINER_TAG {
        check_canonical(RawJsonb::new(entry.payload), depth)
    } else {
        scalar_kind(entry.type_code, entry.payload).map(drop)
    }
}
