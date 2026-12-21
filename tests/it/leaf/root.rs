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

//! What a writer of a layout needs beyond the leaves under an object: the
//! root as a leaf, keys and leaves that it can keep, and what a decimal and
//! an empty container are without decoding them.

use jsonb::ArrayVisit;
use jsonb::Decimal128;
use jsonb::Decimal256;
use jsonb::Decimal64;
use jsonb::Leaf;
use jsonb::LeafKind;
use jsonb::LeafPathVisitor;
use jsonb::LeafVisitor;
use jsonb::Number;
use jsonb::ObjectVisit;
use jsonb::OwnedJsonb;
use jsonb::RawJsonb;
use jsonb::Value;

/// Keeps what it is given, borrowed from the bytes that are visited. A node
/// is the number of keys on the way to it.
#[derive(Default)]
struct Keep<'a> {
    /// Whether objects and arrays that are not empty are leaves.
    whole: bool,
    keys: Vec<&'a str>,
    leaves: Vec<(usize, Leaf<'a>)>,
    paths: Vec<usize>,
}

impl<'a> LeafVisitor<'a> for Keep<'a> {
    type Node = usize;

    fn object(&mut self, _node: usize, _len: usize) -> ObjectVisit {
        if self.whole {
            ObjectVisit::Leaf
        } else {
            ObjectVisit::Members
        }
    }

    fn member(&mut self, parent: usize, key: &'a str) -> usize {
        self.keys.push(key);
        parent + 1
    }

    fn leaf(&mut self, node: usize, leaf: Leaf<'a>) {
        self.leaves.push((node, leaf));
    }
}

impl<'a> LeafPathVisitor<'a> for Keep<'a> {
    type Node = usize;

    fn object(&mut self, _node: usize, _len: usize) -> ObjectVisit {
        if self.whole {
            ObjectVisit::Leaf
        } else {
            ObjectVisit::Members
        }
    }

    fn member(&mut self, parent: usize, key: &'a str) -> usize {
        self.keys.push(key);
        parent + 1
    }

    fn array(&mut self, _node: usize, _len: usize) -> ArrayVisit {
        ArrayVisit::Leaf
    }

    fn path(&mut self, node: usize) {
        self.paths.push(node);
    }
}

fn parse(json: &str) -> OwnedJsonb {
    json.parse().unwrap()
}

#[test]
fn a_root_that_is_a_leaf_is_reported() {
    // Each with its kind, whether it is an empty container, and whether it
    // is a leaf only if objects are.
    let cases = [
        ("null", LeafKind::Null, false, false),
        ("true", LeafKind::True, false, false),
        ("12", LeafKind::UInt64, false, false),
        (r#""s""#, LeafKind::String, false, false),
        ("{}", LeafKind::Object, true, false),
        ("[]", LeafKind::Array, true, false),
        ("[1,[2]]", LeafKind::Array, false, false),
        (r#"{"a":{"b":1}}"#, LeafKind::Object, false, true),
    ];
    for (json, kind, empty, only_whole) in cases {
        let doc = parse(json);
        for whole in [false, true] {
            let mut keep = Keep {
                whole,
                ..Keep::default()
            };
            doc.as_raw().visit_leaves(7, &mut keep).unwrap();
            let mut paths = Keep {
                whole,
                ..Keep::default()
            };
            doc.as_raw().visit_leaf_paths(7, &mut paths).unwrap();
            if only_whole && !whole {
                assert_eq!(keep.leaves.len(), 1, "{json}");
                assert_eq!(keep.leaves[0].0, 9, "{json}");
                assert_eq!(paths.paths, [9], "{json}");
                continue;
            }
            // The one leaf is at the node that the visit started at.
            assert_eq!(keep.leaves.len(), 1, "{json}");
            let (node, leaf) = keep.leaves[0];
            assert_eq!(node, 7, "{json}");
            assert_eq!(leaf.kind(), kind, "{json}");
            assert_eq!(leaf.is_empty_container(), empty, "{json}");
            assert_eq!(paths.paths, [7], "{json}");
            // It is copied as the document.
            let mut out = Vec::new();
            leaf.span().write_jsonb_to(doc.as_ref(), &mut out).unwrap();
            assert_eq!(out, doc.as_ref(), "{json}");
        }
    }
}

#[test]
fn a_root_that_is_a_leaf_is_validated() {
    // A root array with an entry of a type that no encoder writes.
    let mut row = Vec::new();
    for word in [0x8000_0001u32, 0x7000_0003] {
        row.extend_from_slice(&word.to_be_bytes());
    }
    row.extend_from_slice(b"xyz");
    let raw = RawJsonb::new(&row);
    assert!(raw.visit_leaves(0, &mut Keep::default()).is_err());
    // The paths alone do not read an array that is a leaf.
    let mut paths = Keep::default();
    raw.visit_leaf_paths(0, &mut paths).unwrap();
    assert_eq!(paths.paths, [0]);
}

#[test]
fn keys_and_leaves_outlive_the_visit() {
    let doc = parse(r#"{"a":1,"b":{"c":"x","d":[]}}"#);
    let (keys, leaves) = {
        let mut keep = Keep::default();
        doc.as_raw().visit_leaves(0, &mut keep).unwrap();
        (keep.keys, keep.leaves)
    };
    assert_eq!(keys, ["a", "b", "c", "d"]);
    // The keys are in the document, not copies of them.
    let bytes = doc.as_ref().as_ptr_range();
    assert!(keys.iter().all(|key| bytes.contains(&key.as_ptr())));
    let values: Vec<String> = leaves
        .iter()
        .map(|(_, leaf)| {
            let mut out = Vec::new();
            leaf.span().write_jsonb_to(doc.as_ref(), &mut out).unwrap();
            RawJsonb::new(&out).to_string()
        })
        .collect();
    assert_eq!(values, ["1", r#""x""#, "[]"]);
}

#[test]
fn a_decimal_tells_its_width_and_scale() {
    let decimals = [
        (
            Number::Decimal64(Decimal64 {
                scale: 2,
                value: 1234,
            }),
            64,
        ),
        (
            Number::Decimal128(Decimal128 {
                scale: 30,
                value: -5,
            }),
            128,
        ),
        (
            Number::Decimal256(Decimal256 {
                scale: 50,
                value: 7.into(),
            }),
            256,
        ),
    ];
    for (number, bits) in decimals {
        let scale = match &number {
            Number::Decimal64(d) => d.scale,
            Number::Decimal128(d) => d.scale,
            Number::Decimal256(d) => d.scale,
            _ => unreachable!(),
        };
        let doc = Value::Number(number.clone()).to_vec().unwrap();
        let mut keep = Keep::default();
        RawJsonb::new(&doc).visit_leaves(0, &mut keep).unwrap();
        let leaf = keep.leaves[0].1;
        assert_eq!(leaf.kind(), LeafKind::Decimal);
        assert_eq!(leaf.decimal_bits(), Some(bits));
        assert_eq!(leaf.span().decimal_bits(), Some(bits));
        assert_eq!(leaf.decimal_scale(), Some(scale));
        assert_eq!(leaf.span().decimal_scale(&doc), Some(scale));
    }
    // Other leaves are not decimals.
    let doc = parse("1.5e300");
    let mut keep = Keep::default();
    doc.as_raw().visit_leaves(0, &mut keep).unwrap();
    let leaf = keep.leaves[0].1;
    assert_eq!(leaf.decimal_bits(), None);
    assert_eq!(leaf.decimal_scale(), None);
}
