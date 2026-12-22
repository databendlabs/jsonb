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

//! Visits the leaves of a JSONB value in place: the values that are not
//! objects with members, each with the path to it.
//!
//! The caller keeps the paths, for example as nodes of a trie: the visitor
//! names a node for each member and element on the way to a leaf, so that no
//! path is built here. The walk allocates nothing.

mod span;
mod visitor;
mod walk;

pub use span::Leaf;
pub use span::LeafKind;
pub use span::LeafSpan;
pub use span::LeafValue;
pub use visitor::ArrayVisit;
pub use visitor::LeafPathVisitor;
pub use visitor::LeafVisitor;
pub use visitor::ObjectVisit;
