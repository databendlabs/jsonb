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

//! The JSONB validation that Databend had of its own, in
//! `src/query/expression/src/types/jsonb_codec.rs`, kept as it was to check
//! the leaf visitors against, with its `#[inline]` attributes, which the
//! `leaf` bench depends on. Only the `recursive` attribute that grew the
//! stack for deep containers is left out.

pub const ARRAY_CONTAINER_TAG: u32 = 0x8000_0000;
pub const OBJECT_CONTAINER_TAG: u32 = 0x4000_0000;
pub const SCALAR_CONTAINER_TAG: u32 = 0x2000_0000;
const CONTAINER_HEADER_TYPE_MASK: u32 = 0xE000_0000;
const CONTAINER_HEADER_LEN_MASK: u32 = 0x1FFF_FFFF;

pub const NULL_JENTRY: u32 = 0x0000_0000;
pub const STRING_TAG: u32 = 0x1000_0000;
pub const NUMBER_TAG: u32 = 0x2000_0000;
pub const FALSE_JENTRY: u32 = 0x3000_0000;
pub const TRUE_JENTRY: u32 = 0x4000_0000;
pub const CONTAINER_TAG: u32 = 0x5000_0000;
pub const EXTENSION_TAG: u32 = 0x6000_0000;
const JENTRY_TYPE_MASK: u32 = 0x7000_0000;
const JENTRY_LEN_MASK: u32 = 0x0FFF_FFFF;

const MAX_NESTING_DEPTH: usize = 512;

#[inline(always)]
pub fn read_be_u32(b: &[u8], off: usize) -> Option<u32> {
    b.get(off..off + 4)?.try_into().ok().map(u32::from_be_bytes)
}

#[inline(always)]
pub fn decode_jentry(e: u32) -> Option<(u32, usize)> {
    let (tc, len) = (e & JENTRY_TYPE_MASK, (e & JENTRY_LEN_MASK) as usize);
    (tc != JENTRY_TYPE_MASK
        && (len == 0 || !matches!(tc, NULL_JENTRY | FALSE_JENTRY | TRUE_JENTRY)))
    .then_some((tc, len))
}

#[inline(always)]
pub fn validate_header(b: &[u8]) -> Option<(u32, usize)> {
    let h = read_be_u32(b, 0)?;
    let (t, n) = (
        h & CONTAINER_HEADER_TYPE_MASK,
        (h & CONTAINER_HEADER_LEN_MASK) as usize,
    );
    match t {
        SCALAR_CONTAINER_TAG => (n == 0).then_some((t, 0)),
        ARRAY_CONTAINER_TAG if n <= (b.len() - 4) / 4 => Some((t, n)),
        OBJECT_CONTAINER_TAG if n <= (b.len() - 4) / 8 => Some((t, n)),
        _ => None,
    }
}

#[inline]
pub fn enter_depth(depth: usize) -> Option<usize> {
    (depth < MAX_NESTING_DEPTH).then_some(depth + 1)
}

#[inline(always)]
pub fn validate_number(p: &[u8]) -> bool {
    let Some((&ty, rest)) = p.split_first() else {
        return false;
    };
    let len = rest.len();
    match ty {
        0x00 | 0x10 | 0x20 | 0x30 => len == 0,
        0x40 | 0x50 => matches!(len, 1 | 2 | 4 | 8),
        0x60 => len == 8,
        0x70 => matches!(len, 9 | 17 | 18 | 33 | 34),
        _ => false,
    }
}

#[inline(always)]
pub fn validate_extension(p: &[u8]) -> bool {
    let Some((&ty, rest)) = p.split_first() else {
        return false;
    };
    let len = rest.len();
    match ty {
        0x00 => true,
        0x10 => len == 4,
        0x20 | 0x50 => len == 8,
        0x30 => len == 9 || len == 12,
        0x40 => len == 16,
        _ => false,
    }
}

#[inline(always)]
pub fn validate_utf8(p: &[u8]) -> bool {
    p.is_ascii() || std::str::from_utf8(p).is_ok()
}

#[inline]
pub fn validate_container(x: &[u8], depth: usize) -> Option<()> {
    if depth >= MAX_NESTING_DEPTH {
        return None;
    }
    let next_depth = depth + 1;
    match validate_header(x)? {
        (ARRAY_CONTAINER_TAG, n) => {
            let mut off = 4 + 4 * n;
            for i in 0..n {
                off = val_mem(x, read_be_u32(x, 4 + 4 * i)?, off, next_depth)?;
            }
            Some(())
        }
        (OBJECT_CONTAINER_TAG, n) => {
            let mut ko = 4 + 8 * n;
            let mut prev_key: Option<&[u8]> = None;
            for i in 0..n {
                let (tc, kl) = decode_jentry(read_be_u32(x, 4 + 4 * i)?)?;
                if tc != STRING_TAG {
                    return None;
                }
                let next = ko.checked_add(kl)?;
                let kp = x.get(ko..next)?;
                if !validate_utf8(kp) || prev_key.is_some_and(|prev| prev >= kp) {
                    return None;
                }
                prev_key = Some(kp);
                ko = next;
            }
            let mut vo = ko;
            for i in 0..n {
                vo = val_mem(x, read_be_u32(x, 4 + 4 * (n + i))?, vo, next_depth)?;
            }
            Some(())
        }
        _ => None,
    }
}

#[inline]
fn val_mem(x: &[u8], je: u32, off: usize, depth: usize) -> Option<usize> {
    let (tc, len) = decode_jentry(je)?;
    let p = x.get(off..off.checked_add(len)?)?;
    let ok = match tc {
        CONTAINER_TAG => validate_container(p, depth).is_some(),
        STRING_TAG => validate_utf8(p),
        NUMBER_TAG => validate_number(p),
        EXTENSION_TAG => validate_extension(p),
        NULL_JENTRY | FALSE_JENTRY | TRUE_JENTRY => true,
        _ => false,
    };
    ok.then_some(off + len)
}
