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

//! `RawJsonb::visit_leaves` and `RawJsonb::visit_leaf_paths` against the
//! walks that Databend had of its own, which the tests keep as a reference:
//! the visitors should cost no more.

#[path = "../tests/it/leaf/reference_codec.rs"]
mod reference_codec;
#[path = "../tests/it/leaf/reference_walk.rs"]
mod reference_walk;

use std::fs;
use std::hint::black_box;

use criterion::criterion_group;
use criterion::criterion_main;
use criterion::Criterion;
use criterion::Throughput;
use jsonb::parse_value;
use jsonb::ArrayVisit;
use jsonb::Leaf;
use jsonb::LeafPathVisitor;
use jsonb::LeafSpan;
use jsonb::LeafVisitor;
use jsonb::RawJsonb;
use jsonb::Value;

pub const ROOT: u32 = 0;

/// A trie of paths. Each node has few children, so they are searched in
/// order, which allocates nothing for a key that is there.
pub struct Trie {
    children: Vec<Vec<(String, u32)>>,
    path_ids: Vec<Option<u32>>,
    num_paths: u32,
}

impl Trie {
    fn new() -> Self {
        Self {
            children: vec![Vec::new()],
            path_ids: vec![None],
            num_paths: 0,
        }
    }

    pub fn find_child(&self, parent: u32, key: &str) -> Option<u32> {
        let children = &self.children[parent as usize];
        children.iter().find(|(k, _)| k == key).map(|(_, id)| *id)
    }

    pub fn get_or_insert_child(&mut self, parent: u32, key: &str) -> u32 {
        if let Some(child) = self.find_child(parent, key) {
            return child;
        }
        let child = self.children.len() as u32;
        self.children.push(Vec::new());
        self.path_ids.push(None);
        self.children[parent as usize].push((key.to_owned(), child));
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
}

/// Collects the leaves, as the virtual column builder does.
struct Leaves<'t> {
    trie: &'t mut Trie,
    arrays: ArrayVisit,
    leaves: Vec<(u32, LeafSpan)>,
}

impl LeafVisitor<'_> for Leaves<'_> {
    type Node = u32;

    fn member(&mut self, parent: u32, key: &str) -> u32 {
        self.trie.get_or_insert_child(parent, key)
    }

    fn array(&mut self, _node: u32, _len: usize) -> ArrayVisit {
        self.arrays
    }

    fn leaf(&mut self, node: u32, leaf: Leaf<'_>) {
        self.leaves
            .push((self.trie.ensure_path_id(node), leaf.span()));
    }
}

/// Counts the paths, as the path statistics do.
struct Counts<'t> {
    trie: &'t mut Trie,
    counts: Vec<u64>,
    complete: bool,
}

impl LeafPathVisitor<'_> for Counts<'_> {
    type Node = Option<u32>;

    fn member(&mut self, parent: Option<u32>, key: &str) -> Option<u32> {
        Some(self.trie.get_or_insert_child(parent?, key))
    }

    fn path(&mut self, node: Option<u32>) {
        let (counts, complete) = (&mut self.counts, &mut self.complete);
        reference_walk::count_path(node, self.trie, counts, complete, usize::MAX);
    }
}

/// The rows to walk: each file as a document, and each status of
/// `twitter.json` as a row of its own, which is what rows mostly are.
fn inputs() -> Vec<(&'static str, Vec<Vec<u8>>)> {
    let read = |name: &str| fs::read(format!("./data/{name}.json")).unwrap();
    let encode = |value: &Value<'_>| value.to_vec().unwrap();
    let mut inputs = Vec::new();
    for name in ["canada", "citm_catalog", "twitter"] {
        inputs.push((name, vec![encode(&parse_value(&read(name)).unwrap())]));
    }
    let twitter = read("twitter");
    let Value::Object(twitter) = parse_value(&twitter).unwrap() else {
        panic!("twitter.json is an object");
    };
    let Some(Value::Array(statuses)) = twitter.get("statuses") else {
        panic!("twitter.json has statuses");
    };
    inputs.push(("twitter_statuses", statuses.iter().map(encode).collect()));
    inputs
}

fn bench(c: &mut Criterion) {
    for (name, rows) in inputs() {
        let mut group = c.benchmark_group(format!("leaf/{name}"));
        let bytes: usize = rows.iter().map(Vec::len).sum();
        group.throughput(Throughput::Bytes(bytes as u64));

        let mut trie = Trie::new();
        let mut leaves = Vec::new();
        group.bench_function("reference_leaves", |b| {
            b.iter(|| {
                leaves.clear();
                for row in &rows {
                    let on_leaf = |path, leaf| leaves.push((path, leaf));
                    reference_walk::visit_object_leaves(black_box(row), &mut trie, on_leaf)
                        .unwrap();
                }
                black_box(leaves.len())
            })
        });
        for (id, arrays) in [
            ("visit_leaves", ArrayVisit::Leaf),
            ("visit_leaves_elements", ArrayVisit::Elements),
        ] {
            let mut trie = Trie::new();
            let mut visitor = Leaves {
                trie: &mut trie,
                arrays,
                leaves: Vec::new(),
            };
            group.bench_function(id, |b| {
                b.iter(|| {
                    visitor.leaves.clear();
                    for row in &rows {
                        let raw = RawJsonb::new(black_box(row));
                        raw.visit_leaves(ROOT, &mut visitor).unwrap();
                    }
                    black_box(visitor.leaves.len())
                })
            });
        }

        let mut trie = Trie::new();
        let (mut counts, mut complete) = (Vec::new(), true);
        group.bench_function("reference_paths", |b| {
            b.iter(|| {
                for row in &rows {
                    reference_walk::visit_object_paths_bounded(
                        black_box(row),
                        &mut trie,
                        &mut counts,
                        &mut complete,
                        usize::MAX,
                    )
                    .unwrap();
                }
                black_box(counts.len())
            })
        });
        let mut trie = Trie::new();
        let mut visitor = Counts {
            trie: &mut trie,
            counts: Vec::new(),
            complete: true,
        };
        group.bench_function("visit_leaf_paths", |b| {
            b.iter(|| {
                for row in &rows {
                    let raw = RawJsonb::new(black_box(row));
                    raw.visit_leaf_paths(Some(ROOT), &mut visitor).unwrap();
                }
                black_box(visitor.counts.len())
            })
        });
        group.finish();
    }
}

criterion_group!(benches, bench);
criterion_main!(benches);
