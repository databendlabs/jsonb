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

//! The calls of a visit are enough to build the value again, as a writer of
//! a nested layout does: where each object and array starts and ends, and
//! which of them are leaves.

use jsonb::ArrayVisit;
use jsonb::Leaf;
use jsonb::LeafKind;
use jsonb::LeafPathVisitor;
use jsonb::LeafVisitor;
use jsonb::ObjectVisit;
use jsonb::OwnedJsonb;
use jsonb::RawJsonb;
use jsonb::Value;

use super::generate::value;
use super::generate::Rng;

/// Which objects and arrays to visit by what is in them: those of up to
/// this many members or elements. The others are leaves.
#[derive(Clone, Copy)]
struct Policy {
    objects: usize,
    arrays: usize,
}

/// A value as a visit shows it.
#[derive(Debug, PartialEq)]
enum Tree {
    /// A leaf as JSONB bytes of its own; empty when only paths are visited.
    Leaf(Vec<u8>),
    Object(Vec<(String, Tree)>),
    Array(Vec<Tree>),
}

/// Where a value goes in the object or array that it is in.
#[derive(Debug)]
enum Slot {
    Root,
    Member(String),
    Element(usize),
}

/// Builds a [`Tree`] from the calls of a visit, which come in the order of
/// the document. The nodes carry nothing.
struct Rebuild<'d> {
    doc: &'d [u8],
    policy: Policy,
    /// The slot of the value that comes next.
    next: Slot,
    /// The objects and arrays that are being visited, each with its slot.
    open: Vec<(Slot, Tree)>,
    root: Option<Tree>,
}

impl<'d> Rebuild<'d> {
    fn new(doc: &'d [u8], policy: Policy) -> Self {
        Self {
            doc,
            policy,
            next: Slot::Root,
            open: Vec::new(),
            root: None,
        }
    }

    fn take_slot(&mut self) -> Slot {
        std::mem::replace(&mut self.next, Slot::Root)
    }

    /// Puts a finished value into its slot.
    fn put(&mut self, slot: Slot, tree: Tree) {
        match (self.open.last_mut(), slot) {
            (None, Slot::Root) => {
                assert!(self.root.is_none());
                self.root = Some(tree);
            }
            (Some((_, Tree::Object(members))), Slot::Member(key)) => members.push((key, tree)),
            (Some((_, Tree::Array(elements))), Slot::Element(index)) => {
                assert_eq!(index, elements.len());
                elements.push(tree);
            }
            (open, slot) => panic!("{slot:?} in {open:?}"),
        }
    }

    fn object(&mut self, len: usize) -> ObjectVisit {
        assert!(len > 0);
        if len > self.policy.objects {
            return ObjectVisit::Leaf;
        }
        let slot = self.take_slot();
        self.open.push((slot, Tree::Object(Vec::new())));
        ObjectVisit::Members
    }

    fn array(&mut self, len: usize) -> ArrayVisit {
        assert!(len > 0);
        if len > self.policy.arrays {
            return ArrayVisit::Leaf;
        }
        let slot = self.take_slot();
        self.open.push((slot, Tree::Array(Vec::new())));
        ArrayVisit::Elements
    }

    fn end(&mut self, object: bool) {
        let (slot, tree) = self.open.pop().unwrap();
        assert_eq!(matches!(tree, Tree::Object(_)), object);
        self.put(slot, tree);
    }

    fn leaf(&mut self, bytes: Vec<u8>) {
        let slot = self.take_slot();
        self.put(slot, Tree::Leaf(bytes));
    }
}

impl LeafVisitor<'_> for Rebuild<'_> {
    type Node = ();

    fn object(&mut self, _node: (), len: usize) -> ObjectVisit {
        self.object(len)
    }

    fn member(&mut self, _parent: (), key: &str) {
        self.next = Slot::Member(key.to_owned());
    }

    fn end_object(&mut self, _node: ()) {
        self.end(true);
    }

    fn array(&mut self, _node: (), len: usize) -> ArrayVisit {
        self.array(len)
    }

    fn element(&mut self, _parent: (), index: usize) {
        self.next = Slot::Element(index);
    }

    fn end_array(&mut self, _node: ()) {
        self.end(false);
    }

    fn leaf(&mut self, _node: (), leaf: Leaf<'_>) {
        let mut bytes = Vec::new();
        leaf.span().write_jsonb_to(self.doc, &mut bytes).unwrap();
        // The kind tells an array from an object.
        let raw = RawJsonb::new(&bytes);
        assert_eq!(leaf.kind() == LeafKind::Array, raw.is_array().unwrap());
        assert_eq!(leaf.kind() == LeafKind::Object, raw.is_object().unwrap());
        // An array or object that is not empty is a leaf by the policy.
        let empty = match raw.to_value().unwrap() {
            Value::Array(elements) => elements.is_empty(),
            Value::Object(members) => members.is_empty(),
            _ => false,
        };
        assert_eq!(leaf.is_empty_container(), empty);
        assert_eq!(leaf.span().is_empty_container(), empty);
        self.leaf(bytes);
    }
}

impl LeafPathVisitor<'_> for Rebuild<'_> {
    type Node = ();

    fn object(&mut self, _node: (), len: usize) -> ObjectVisit {
        self.object(len)
    }

    fn member(&mut self, _parent: (), key: &str) {
        self.next = Slot::Member(key.to_owned());
    }

    fn end_object(&mut self, _node: ()) {
        self.end(true);
    }

    fn array(&mut self, _node: (), len: usize) -> ArrayVisit {
        self.array(len)
    }

    fn element(&mut self, _parent: (), index: usize) {
        self.next = Slot::Element(index);
    }

    fn end_array(&mut self, _node: ()) {
        self.end(false);
    }

    fn path(&mut self, _node: ()) {
        self.leaf(Vec::new());
    }
}

/// The tree of `value` from the decoded value. With `bytes` unset the leaves
/// are empty, as when only paths are visited.
fn expected(value: &Value<'_>, policy: Policy, bytes: bool) -> Tree {
    match value {
        Value::Object(members) if !members.is_empty() && members.len() <= policy.objects => {
            let members = members.iter();
            Tree::Object(
                members
                    .map(|(key, member)| (key.clone(), expected(member, policy, bytes)))
                    .collect(),
            )
        }
        Value::Array(elements) if !elements.is_empty() && elements.len() <= policy.arrays => {
            Tree::Array(
                elements
                    .iter()
                    .map(|e| expected(e, policy, bytes))
                    .collect(),
            )
        }
        _ if bytes => Tree::Leaf(value.to_vec().unwrap()),
        _ => Tree::Leaf(Vec::new()),
    }
}

/// The root is a value as any other.
fn expected_root(value: &Value<'_>, policy: Policy, bytes: bool) -> Option<Tree> {
    Some(expected(value, policy, bytes))
}

#[test]
fn a_visit_rebuilds_the_value() {
    let mut rng = Rng(0xBB67_AE85_84CA_A73B);
    for _ in 0..20_000 {
        let value = value(&mut rng, 0);
        let doc = value.to_vec().unwrap();
        let policy = Policy {
            objects: [0, 2, usize::MAX][rng.below(3)],
            arrays: [0, 2, usize::MAX][rng.below(3)],
        };

        let mut rebuild = Rebuild::new(&doc, policy);
        RawJsonb::new(&doc).visit_leaves((), &mut rebuild).unwrap();
        assert!(rebuild.open.is_empty(), "{value}");
        assert_eq!(rebuild.root, expected_root(&value, policy, true), "{value}");

        let mut rebuild = Rebuild::new(&doc, policy);
        let raw = RawJsonb::new(&doc);
        raw.visit_leaf_paths((), &mut rebuild).unwrap();
        assert!(rebuild.open.is_empty(), "{value}");
        assert_eq!(
            rebuild.root,
            expected_root(&value, policy, false),
            "{value}"
        );
    }
}

#[test]
fn an_object_can_be_a_leaf() {
    let doc: OwnedJsonb = r#"{"a":{"b":1,"c":{"d":2}},"e":[{"f":3}]}"#.parse().unwrap();
    // Objects of one member are visited, and so are the arrays.
    let policy = Policy {
        objects: 1,
        arrays: usize::MAX,
    };
    // The root has two members, so it is a leaf.
    let mut rebuild = Rebuild::new(doc.as_ref(), policy);
    doc.as_raw().visit_leaves((), &mut rebuild).unwrap();
    assert_eq!(rebuild.root, Some(Tree::Leaf(doc.to_vec())));

    let leaf = |json: &str| Tree::Leaf(json.parse::<OwnedJsonb>().unwrap().to_vec());
    let doc: OwnedJsonb = r#"{"a":{"b":1,"c":{"d":2}}}"#.parse().unwrap();
    let mut rebuild = Rebuild::new(doc.as_ref(), policy);
    doc.as_raw().visit_leaves((), &mut rebuild).unwrap();
    let a = ("a".to_owned(), leaf(r#"{"b":1,"c":{"d":2}}"#));
    assert_eq!(rebuild.root, Some(Tree::Object(vec![a])));
}
