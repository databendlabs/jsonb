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

//! Arrays visited by their elements: the leaves are those of the decoded
//! value, whichever arrays the visitor chooses.

use jsonb::ArrayVisit;
use jsonb::Leaf;
use jsonb::LeafPathVisitor;
use jsonb::LeafVisitor;
use jsonb::OwnedJsonb;
use jsonb::RawJsonb;
use jsonb::Value;

use super::generate::value;
use super::generate::Rng;

/// Which arrays to visit by their elements.
#[derive(Clone, Copy)]
enum Arrays {
    None,
    All,
    /// Those of up to this many elements.
    UpTo(usize),
}

impl Arrays {
    fn visit(self, len: usize) -> ArrayVisit {
        match self {
            Arrays::All => ArrayVisit::Elements,
            Arrays::UpTo(max) if len <= max => ArrayVisit::Elements,
            _ => ArrayVisit::Leaf,
        }
    }
}

/// Collects each leaf with its path, as the keys and `[index]` steps to it,
/// and as JSONB bytes of its own.
struct Collect<'d> {
    /// The bytes that are visited.
    doc: &'d [u8],
    arrays: Arrays,
    /// The path of each node.
    nodes: Vec<Vec<String>>,
    leaves: Vec<(Vec<String>, Vec<u8>)>,
}

impl<'d> Collect<'d> {
    fn new(doc: &'d [u8], arrays: Arrays) -> Self {
        Self {
            doc,
            arrays,
            nodes: vec![Vec::new()],
            leaves: Vec::new(),
        }
    }

    fn step(&mut self, parent: usize, step: String) -> usize {
        let mut path = self.nodes[parent].clone();
        path.push(step);
        self.nodes.push(path);
        self.nodes.len() - 1
    }
}

impl LeafVisitor<'_> for Collect<'_> {
    type Node = usize;

    fn member(&mut self, parent: usize, key: &str) -> usize {
        self.step(parent, key.to_owned())
    }

    fn array(&mut self, _node: usize, len: usize) -> ArrayVisit {
        self.arrays.visit(len)
    }

    fn element(&mut self, parent: usize, index: usize) -> usize {
        self.step(parent, format!("[{index}]"))
    }

    fn leaf(&mut self, node: usize, leaf: Leaf<'_>) {
        // The span copies the value that the leaf decodes to.
        let mut copied = Vec::new();
        leaf.span().write_jsonb_to(self.doc, &mut copied).unwrap();
        assert_eq!(copied.len(), leaf.span().jsonb_len());
        assert_eq!(copied, decoded(&leaf).to_vec().unwrap());
        self.leaves.push((self.nodes[node].clone(), copied));
    }
}

impl LeafPathVisitor<'_> for Collect<'_> {
    type Node = usize;

    fn member(&mut self, parent: usize, key: &str) -> usize {
        self.step(parent, key.to_owned())
    }

    fn array(&mut self, _node: usize, len: usize) -> ArrayVisit {
        self.arrays.visit(len)
    }

    fn element(&mut self, parent: usize, index: usize) -> usize {
        self.step(parent, format!("[{index}]"))
    }

    fn path(&mut self, node: usize) {
        self.leaves.push((self.nodes[node].clone(), Vec::new()));
    }
}

/// The value of a leaf as a `Value`.
fn decoded<'a>(leaf: &Leaf<'a>) -> Value<'a> {
    use jsonb::ExtensionValue;
    use jsonb::LeafValue;
    match leaf.value().unwrap() {
        LeafValue::Null => Value::Null,
        LeafValue::Bool(v) => Value::Bool(v),
        LeafValue::Number(v) => Value::Number(v),
        LeafValue::String(v) => Value::String(v.into()),
        LeafValue::Array(v) | LeafValue::Object(v) => v.to_value().unwrap(),
        LeafValue::Extension(v) => match v {
            ExtensionValue::Binary(v) => Value::Binary(v),
            ExtensionValue::Date(v) => Value::Date(v),
            ExtensionValue::Timestamp(v) => Value::Timestamp(v),
            ExtensionValue::TimestampTz(v) => Value::TimestampTz(v),
            ExtensionValue::TimestampNtz(v) => Value::TimestampNtz(v),
            ExtensionValue::Interval(v) => Value::Interval(v),
        },
        other => panic!("a value this test does not know: {other:?}"),
    }
}

/// The leaves under `value`, which is at `path`, from the decoded value.
fn expected_leaves(
    value: &Value<'_>,
    path: &mut Vec<String>,
    arrays: Arrays,
    leaves: &mut Vec<(Vec<String>, Vec<u8>)>,
) {
    match value {
        Value::Object(members) if !members.is_empty() => {
            for (key, member) in members {
                path.push(key.clone());
                expected_leaves(member, path, arrays, leaves);
                path.pop();
            }
        }
        Value::Array(elements)
            if !elements.is_empty() && arrays.visit(elements.len()) == ArrayVisit::Elements =>
        {
            for (index, element) in elements.iter().enumerate() {
                path.push(format!("[{index}]"));
                expected_leaves(element, path, arrays, leaves);
                path.pop();
            }
        }
        _ => leaves.push((path.clone(), value.to_vec().unwrap())),
    }
}

#[test]
fn leaves_are_those_of_the_decoded_value() {
    let mut rng = Rng(0x6A09_E667_F3BC_C909);
    for i in 0..20_000 {
        let value = value(&mut rng, 0);
        let doc = value.to_vec().unwrap();
        let arrays = [Arrays::None, Arrays::All, Arrays::UpTo(2)][i % 3];

        let mut expected = Vec::new();
        expected_leaves(&value, &mut Vec::new(), arrays, &mut expected);

        let mut leaves = Collect::new(&doc, arrays);
        RawJsonb::new(&doc).visit_leaves(0, &mut leaves).unwrap();
        assert_eq!(leaves.leaves, expected, "{value}");

        // The paths alone are the same ones, in the same order.
        let mut paths = Collect::new(&doc, arrays);
        RawJsonb::new(&doc).visit_leaf_paths(0, &mut paths).unwrap();
        let paths = paths.leaves.into_iter().map(|(path, _)| path);
        let expected = expected.into_iter().map(|(path, _)| path);
        assert_eq!(
            paths.collect::<Vec<_>>(),
            expected.collect::<Vec<_>>(),
            "{value}"
        );
    }
}

/// Counts the leaves at each depth of members, with the elements of an
/// array at the place of the array, as `LeafVisitor::element` has them by
/// default.
struct Depths(Vec<usize>);

impl LeafVisitor<'_> for Depths {
    type Node = usize;

    fn member(&mut self, parent: usize, _key: &str) -> usize {
        parent + 1
    }

    fn array(&mut self, _node: usize, _len: usize) -> ArrayVisit {
        ArrayVisit::Elements
    }

    fn leaf(&mut self, depth: usize, _leaf: Leaf<'_>) {
        self.0.resize(self.0.len().max(depth + 1), 0);
        self.0[depth] += 1;
    }
}

#[test]
fn elements_are_at_the_array_by_default() {
    let doc: OwnedJsonb = r#"{"a":[1,{"b":2,"c":[3,4]},[5,[]]],"d":6}"#.parse().unwrap();
    let mut depths = Depths(Vec::new());
    doc.as_raw().visit_leaves(0, &mut depths).unwrap();
    // `1`, `5`, `[]` and `6` are one member deep; `2`, `3` and `4` are two.
    assert_eq!(depths.0, [0, 4, 3]);

    // The elements of a root array are at the root.
    let doc: OwnedJsonb = r#"[1,{"a":2},[3]]"#.parse().unwrap();
    let mut depths = Depths(Vec::new());
    doc.as_raw().visit_leaves(0, &mut depths).unwrap();
    assert_eq!(depths.0, [2, 1]);
}
