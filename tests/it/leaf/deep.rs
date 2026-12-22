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

//! Damage deep in a value is found as near the root is. Ported from the test
//! of `validate_container` in Databend (databendlabs/databend#21400), which
//! put it past the depth where that function started to grow the stack.

use jsonb::ArrayVisit;
use jsonb::RawJsonb;

use super::generate::jsonb;
use super::Leaves;
use super::Trie;
use super::ROOT;

const OBJECT: u32 = 0x4000_0000;
const ARRAY: u32 = 0x8000_0000;
const STRING: u32 = 0x1000_0000;
const NUMBER: u32 = 0x2000_0000;
const FALSE: u32 = 0x3000_0000;
const TRUE: u32 = 0x4000_0000;
const CONTAINER: u32 = 0x5000_0000;
const EXTENSION: u32 = 0x6000_0000;
const SCALAR: u32 = 0x2000_0000;

/// `inner`, a container, under `levels` objects and arrays: every third
/// level, from the second on, is an array.
fn nest(inner: Vec<u8>, levels: usize) -> Vec<u8> {
    (0..levels).fold(inner, |value, level| {
        let entry = CONTAINER | value.len() as u32;
        if level % 3 == 1 {
            jsonb(&[ARRAY | 1, entry], &value)
        } else {
            jsonb(
                &[OBJECT | 1, STRING | 1, entry],
                &[b"k", &value[..]].concat(),
            )
        }
    })
}

/// Whether both walks accept `doc`, with arrays as leaves and visited by
/// their elements.
fn accepted(doc: &[u8]) -> [bool; 3] {
    let leaves = |arrays| {
        let mut trie = Trie::new();
        let mut visitor = Leaves {
            trie: &mut trie,
            arrays,
            root: None,
            leaves: Vec::new(),
        };
        RawJsonb::new(doc).visit_leaves(ROOT, &mut visitor).is_ok()
    };
    [leaves(ArrayVisit::Leaf), leaves(ArrayVisit::Elements), {
        let mut trie = Trie::new();
        let mut visitor = super::Counts {
            trie: &mut trie,
            arrays: ArrayVisit::Elements,
            counts: Vec::new(),
            complete: true,
            max_paths: usize::MAX,
        };
        RawJsonb::new(doc)
            .visit_leaf_paths(Some(ROOT), &mut visitor)
            .is_ok()
    }]
}

/// Whether `array_values_to` or `object_each_to` accepts `doc`, a container.
/// They check all of `doc` before they copy any of it, so they write nothing
/// when they fail.
fn decodable(doc: &[u8]) -> bool {
    let raw = RawJsonb::new(doc);
    let mut out = Vec::new();
    let result = match raw.array_values_to(&mut out, |_| {}) {
        Ok(None) => raw.object_each_to(&mut out, |_, _| {}),
        result => result,
    };
    match result {
        Ok(len) => len.is_some(),
        Err(_) => {
            assert!(out.is_empty());
            false
        }
    }
}

#[test]
fn damage_deep_in_a_value_is_found() {
    crate::util::with_big_stack(|| {
        let empty = jsonb(&[OBJECT], b"");
        for depth in [1, 31, 32, 33, 48, 512] {
            let doc = nest(empty.clone(), depth - 1);
            assert_eq!(accepted(&doc), [true; 3], "depth {depth}");
            assert!(decodable(&doc), "depth {depth}");
        }
        let too_deep = nest(empty, 512);
        assert_eq!(accepted(&too_deep), [false; 3], "depth 513");
        assert!(!decodable(&too_deep), "depth 513");

        let two_keys = |keys: &[u8]| {
            let words = [OBJECT | 2, STRING | 1, STRING | 1, TRUE, FALSE];
            jsonb(&words, keys)
        };
        // Each with whether the walk of the paths, which checks less, finds it.
        let cases = [
            ("keys out of order", two_keys(b"ba"), false),
            ("a key twice", two_keys(b"aa"), false),
            (
                "a key that is not UTF-8",
                jsonb(&[OBJECT | 1, STRING | 2, TRUE], &[0xFF, 0xFE]),
                true,
            ),
            (
                "a string that is not UTF-8",
                jsonb(&[OBJECT | 1, STRING | 1, STRING | 2], &[b'k', 0xFF, 0xFE]),
                true,
            ),
            (
                "a number of a wrong length",
                jsonb(
                    &[OBJECT | 1, STRING | 1, NUMBER | 4],
                    &[b'k', 0x40, 1, 2, 3],
                ),
                true,
            ),
            (
                "a timestamp of a wrong length",
                jsonb(&[OBJECT | 1, STRING | 1, EXTENSION | 2], &[b'k', 0x20, 0]),
                true,
            ),
            (
                "a value cut short",
                jsonb(&[OBJECT | 1, STRING | 1, STRING | 5], b"khi"),
                true,
            ),
        ];
        for (what, inner, paths_find_it) in cases {
            assert_eq!(accepted(&inner), [false, false, !paths_find_it], "{what}");
            assert!(!decodable(&inner), "{what}");
            let deep = nest(inner, 40);
            assert_eq!(
                accepted(&deep),
                [false, false, !paths_find_it],
                "deep {what}"
            );
            assert!(!decodable(&deep), "deep {what}");
        }
    });
}

/// A scalar under a header of its own, which no encoder writes as a member,
/// decodes, so the lookups that copy members accept it at any depth. It is
/// not a container, so it does not count as a level.
#[test]
fn a_scalar_header_deep_in_a_value_decodes() {
    crate::util::with_big_stack(|| {
        let scalar = jsonb(&[SCALAR, TRUE], b"");
        for levels in [1, 40, 512] {
            let doc = nest(scalar.clone(), levels);
            assert!(decodable(&doc), "{levels} levels");
            assert!(jsonb::from_slice(&doc).is_ok(), "{levels} levels");
        }
        let too_deep = nest(scalar, 513);
        assert!(!decodable(&too_deep));
        assert!(jsonb::from_slice(&too_deep).is_err());
    });
}
