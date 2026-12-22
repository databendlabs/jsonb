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

//! With arrays as leaves, the visitors do what the walks that Databend had
//! of its own did: the same leaves at the same places for the same paths,
//! asked for in the same order, and the same inputs rejected.

use jsonb::ArrayVisit;
use jsonb::RawJsonb;

use super::generate::damage;
use super::generate::document;
use super::generate::jsonb;
use super::generate::Rng;
use super::jentry_tag;
use super::reference_walk;
use super::Counts;
use super::Leaves;
use super::Trie;
use super::ROOT;

/// A leaf as the reference reports it: path id, `JEntry` type, offset and
/// length.
type RawLeaf = (u32, u32, usize, usize);

/// Runs both walks over `row` and checks that they agree. Returns whether
/// they accepted it.
fn check_leaves(row: &[u8]) -> bool {
    let mut expected_trie = Trie::new();
    let mut expected: Vec<RawLeaf> = Vec::new();
    let expected_ok =
        reference_walk::visit_object_leaves(row, &mut expected_trie, |path, (tag, at, len)| {
            expected.push((path, tag, at, len));
        })
        .is_ok();

    let mut trie = Trie::new();
    let mut visitor = Leaves {
        trie: &mut trie,
        arrays: ArrayVisit::Leaf,
        root: None,
        leaves: Vec::new(),
    };
    let ok = RawJsonb::new(row).visit_leaves(ROOT, &mut visitor).is_ok();
    let root = visitor.root;
    let spans = visitor.leaves;
    let leaves: Vec<RawLeaf> = spans
        .iter()
        .map(|(path, span)| {
            (
                *path,
                jentry_tag(span.kind()),
                span.payload_offset(),
                span.payload_len(),
            )
        })
        .collect();

    if row.first().is_some_and(|byte| byte & 0xE0 == 0x80) {
        // The reference skips a root array. The visitor has it as a leaf,
        // which it validates.
        assert!(expected_ok || !ok, "{row:?}");
        assert_eq!(ok, root.is_some(), "{row:?}");
    } else {
        assert_eq!(ok, expected_ok, "{row:?}");
    }
    // On an error both have reported the leaves before it.
    assert_eq!(leaves, expected, "{row:?}");
    assert_eq!(trie.nodes(), expected_trie.nodes(), "{row:?}");
    // Every leaf decodes, and is written as a value that reads the same.
    for span in spans.iter().map(|(_, span)| span).chain(&root) {
        span.value(row).unwrap();
        let mut out = Vec::new();
        span.write_jsonb_to(row, &mut out).unwrap();
        assert_eq!(out.len(), span.jsonb_len());
        RawJsonb::new(&out).to_value().unwrap();
    }
    ok
}

/// Runs both walks of the paths over `rows`, with at most `max_paths` paths.
fn check_paths(rows: &[Vec<u8>], max_paths: usize) {
    let mut expected_trie = Trie::new();
    let (mut expected, mut expected_complete) = (Vec::new(), true);
    let mut trie = Trie::new();
    let mut visitor = Counts {
        trie: &mut trie,
        arrays: ArrayVisit::Leaf,
        counts: Vec::new(),
        complete: true,
        max_paths,
    };
    for row in rows {
        let expected_ok = reference_walk::visit_object_paths_bounded(
            row,
            &mut expected_trie,
            &mut expected,
            &mut expected_complete,
            max_paths,
        )
        .is_ok();
        let raw = RawJsonb::new(row);
        let ok = raw.visit_leaf_paths(Some(ROOT), &mut visitor).is_ok();
        assert_eq!(ok, expected_ok, "{row:?}");
        assert_eq!(visitor.counts, expected, "{row:?}");
        assert_eq!(visitor.complete, expected_complete, "{row:?}");
    }
    assert_eq!(trie.nodes(), expected_trie.nodes());
}

#[test]
fn generated_documents_have_the_same_leaves() {
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let rows: Vec<Vec<u8>> = (0..20_000).map(|_| document(&mut rng)).collect();
    for row in &rows {
        assert!(check_leaves(row), "{row:?}");
    }
    for max_paths in [usize::MAX, 0, 1, 7, 100] {
        check_paths(&rows, max_paths);
    }
}

#[test]
fn damaged_documents_are_rejected_alike() {
    let mut rng = Rng(0x2545_F491_4F6C_DD1D);
    let mut rows = Vec::new();
    let mut accepted = 0;
    for _ in 0..40_000 {
        let mut row = document(&mut rng);
        for _ in 0..1 + rng.below(3) {
            damage(&mut rng, &mut row);
        }
        accepted += usize::from(check_leaves(&row));
        rows.push(row);
    }
    // The damage leaves some rows valid and breaks others.
    assert!(
        accepted > 1000 && accepted < rows.len() - 1000,
        "{accepted}"
    );
    for max_paths in [usize::MAX, 3] {
        check_paths(&rows, max_paths);
    }
}

const OBJECT: u32 = 0x4000_0000;
const ARRAY: u32 = 0x8000_0000;
const SCALAR: u32 = 0x2000_0000;
const STRING: u32 = 0x1000_0000;
const NUMBER: u32 = 0x2000_0000;
const CONTAINER: u32 = 0x5000_0000;

/// The number 1 as a value of its own, which is not nested by an encoder.
fn scalar_one() -> Vec<u8> {
    jsonb(&[SCALAR, NUMBER | 2], &[0x50, 1])
}

/// `{"a": value}`, where `value` is a container.
fn wrap(value: &[u8]) -> Vec<u8> {
    let words = [OBJECT | 1, STRING | 1, CONTAINER | value.len() as u32];
    jsonb(&words, &[b"a", value].concat())
}

#[test]
fn bytes_that_no_encoder_writes() {
    let one = [0x50, 1];
    let scalar = scalar_one();
    // Each with whether the walk of the leaves accepts it.
    let cases: Vec<(&str, Vec<u8>, bool)> = vec![
        (
            "keys out of order",
            jsonb(
                &[OBJECT | 2, STRING | 1, STRING | 1, NUMBER | 2, NUMBER | 2],
                b"ba\x50\x01\x50\x02",
            ),
            false,
        ),
        (
            "a key twice",
            jsonb(
                &[OBJECT | 2, STRING | 1, STRING | 1, NUMBER | 2, NUMBER | 2],
                b"aa\x50\x01\x50\x02",
            ),
            false,
        ),
        ("a scalar under a header of its own", wrap(&scalar), true),
        (
            "such a scalar in an array",
            wrap(&jsonb(&[ARRAY | 1, CONTAINER | 10], &scalar)),
            false,
        ),
        (
            "keys out of order in an array",
            wrap(&jsonb(
                &[ARRAY | 1, CONTAINER | 22],
                &jsonb(&[OBJECT | 2, STRING | 1, STRING | 1, 0, 0], b"ba"),
            )),
            false,
        ),
        (
            "a key that is a number",
            jsonb(&[OBJECT | 1, NUMBER | 2, 0], &one),
            false,
        ),
        (
            "a null with a payload",
            jsonb(&[OBJECT | 1, STRING | 1, 1], b"ax"),
            false,
        ),
        (
            "an unknown type",
            jsonb(&[OBJECT | 1, STRING | 1, 0x7000_0000], b"a"),
            false,
        ),
        (
            "a number cut short",
            jsonb(&[OBJECT | 1, STRING | 1, NUMBER | 1], b"a\x50"),
            false,
        ),
        (
            "a root array of anything, which the reference skips",
            jsonb(&[ARRAY | 1, 0x7000_0003], b"xyz"),
            false,
        ),
        ("a root scalar", scalar.clone(), true),
        (
            "a root string that is not UTF-8",
            jsonb(&[SCALAR, STRING | 1], b"\xff"),
            false,
        ),
        (
            "a container under a scalar header",
            jsonb(&[SCALAR, CONTAINER | 4], &[0x80, 0, 0, 0]),
            false,
        ),
        (
            "a scalar header with a length",
            jsonb(&[SCALAR | 1, 0], b""),
            false,
        ),
        (
            "more members than fit",
            jsonb(&[OBJECT | 3, STRING | 1, 0], b"a"),
            false,
        ),
        ("nothing", Vec::new(), false),
    ];
    for (what, row, accepted) in &cases {
        assert_eq!(check_leaves(row), *accepted, "{what}");
    }
    let rows: Vec<Vec<u8>> = cases.into_iter().map(|(_, row, _)| row).collect();
    check_paths(&rows, usize::MAX);
}

#[test]
fn nesting_is_limited_alike() {
    crate::util::with_big_stack(|| {
        // Objects in objects, and arrays in an object, 512 deep and deeper.
        let (mut objects, mut arrays) = (jsonb(&[OBJECT], b""), jsonb(&[ARRAY], b""));
        for depth in 2..=514 {
            objects = wrap(&objects);
            let words = [ARRAY | 1, CONTAINER | arrays.len() as u32];
            arrays = jsonb(&words, &arrays);
            let in_object = wrap(&arrays);
            assert_eq!(check_leaves(&objects), depth <= 512, "{depth} objects");
            assert_eq!(check_leaves(&in_object), depth < 512, "{depth} arrays");
            check_paths(&[objects.clone(), in_object], usize::MAX);
        }
    });
}
