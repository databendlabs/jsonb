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

//! Tests of `RawJsonb::visit_leaves` and `RawJsonb::visit_leaf_paths`.

mod arrays;
mod deep;
mod differential;
mod events;
mod generate;
mod reference_codec;
mod reference_walk;
mod root;
mod span;

use std::collections::HashMap;

use jsonb::ArrayVisit;
use jsonb::Leaf;
use jsonb::LeafKind;
use jsonb::LeafPathVisitor;
use jsonb::LeafSpan;
use jsonb::LeafVisitor;

pub const ROOT: u32 = 0;

/// A trie of paths, as a caller of the visitors keeps: a node for each
/// member on the way to a leaf, and an id for each path that has a leaf.
pub struct Trie {
    /// The parent and the key of each node.
    nodes: Vec<(u32, String)>,
    children: HashMap<(u32, String), u32>,
    path_ids: Vec<Option<u32>>,
    num_paths: u32,
}

impl Trie {
    pub fn new() -> Self {
        Self {
            nodes: vec![(ROOT, String::new())],
            children: HashMap::new(),
            path_ids: vec![None],
            num_paths: 0,
        }
    }

    pub fn find_child(&self, parent: u32, key: &str) -> Option<u32> {
        self.children.get(&(parent, key.to_owned())).copied()
    }

    pub fn get_or_insert_child(&mut self, parent: u32, key: &str) -> u32 {
        if let Some(child) = self.find_child(parent, key) {
            return child;
        }
        let child = self.nodes.len() as u32;
        self.nodes.push((parent, key.to_owned()));
        self.path_ids.push(None);
        self.children.insert((parent, key.to_owned()), child);
        child
    }

    pub fn path_id(&self, node: u32) -> Option<u32> {
        self.path_ids[node as usize]
    }

    pub fn ensure_path_id(&mut self, node: u32) -> u32 {
        *self.path_ids[node as usize].get_or_insert_with(|| {
            self.num_paths += 1;
            self.num_paths - 1
        })
    }

    /// Every node in the order it was added, with its path id: two tries
    /// are equal if the same members were asked for in the same order.
    pub fn nodes(&self) -> Vec<(u32, String, Option<u32>)> {
        let nodes = self.nodes.iter().zip(&self.path_ids);
        nodes.map(|((p, k), id)| (*p, k.clone(), *id)).collect()
    }
}

/// Collects the leaves into a trie, as the virtual column builder does. A
/// root that is a leaf has no path, and is kept apart.
pub struct Leaves<'t> {
    pub trie: &'t mut Trie,
    pub arrays: ArrayVisit,
    pub root: Option<LeafSpan>,
    /// The path id and the span of each leaf.
    pub leaves: Vec<(u32, LeafSpan)>,
}

impl LeafVisitor<'_> for Leaves<'_> {
    type Node = u32;

    fn member(&mut self, parent: u32, key: &str) -> u32 {
        self.trie.get_or_insert_child(parent, key)
    }

    fn array(&mut self, _node: u32, _len: usize) -> ArrayVisit {
        self.arrays
    }

    fn element(&mut self, parent: u32, index: usize) -> u32 {
        self.trie.get_or_insert_child(parent, &format!("[{index}]"))
    }

    fn leaf(&mut self, node: u32, leaf: Leaf<'_>) {
        if node == ROOT {
            self.root = Some(leaf.span());
            return;
        }
        let path = self.trie.ensure_path_id(node);
        self.leaves.push((path, leaf.span()));
    }
}

/// The `JEntry` type that the reference walk reports for a leaf.
pub fn jentry_tag(kind: LeafKind) -> u32 {
    use reference_codec::*;
    match kind {
        LeafKind::Null => NULL_JENTRY,
        LeafKind::False => FALSE_JENTRY,
        LeafKind::True => TRUE_JENTRY,
        LeafKind::String => STRING_TAG,
        LeafKind::Array | LeafKind::Object => CONTAINER_TAG,
        LeafKind::UInt64 | LeafKind::Int64 | LeafKind::Float64 | LeafKind::Decimal => NUMBER_TAG,
        _ => EXTENSION_TAG,
    }
}

/// Counts the paths with a cap on how many there are, as the path statistics
/// do: a node is `None` once the trie takes no more paths and has not this
/// one.
pub struct Counts<'t> {
    pub trie: &'t mut Trie,
    pub arrays: ArrayVisit,
    pub counts: Vec<u64>,
    pub complete: bool,
    pub max_paths: usize,
}

impl Counts<'_> {
    fn child(&mut self, parent: Option<u32>, key: &str) -> Option<u32> {
        let parent = parent?;
        if self.counts.len() < self.max_paths {
            Some(self.trie.get_or_insert_child(parent, key))
        } else {
            self.trie.find_child(parent, key)
        }
    }
}

impl LeafPathVisitor<'_> for Counts<'_> {
    type Node = Option<u32>;

    fn member(&mut self, parent: Option<u32>, key: &str) -> Option<u32> {
        self.child(parent, key)
    }

    fn array(&mut self, _node: Option<u32>, _len: usize) -> ArrayVisit {
        self.arrays
    }

    fn element(&mut self, parent: Option<u32>, index: usize) -> Option<u32> {
        self.child(parent, &format!("[{index}]"))
    }

    fn path(&mut self, node: Option<u32>) {
        // A root that is a leaf has no path to count.
        if node == Some(ROOT) {
            return;
        }
        let (counts, complete) = (&mut self.counts, &mut self.complete);
        reference_walk::count_path(node, self.trie, counts, complete, self.max_paths);
    }
}
