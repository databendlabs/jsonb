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

mod canonical;
mod paths;
mod pos;
mod walk;

pub use pos::Leaf;
pub use pos::LeafKind;
pub use pos::LeafPos;
pub use pos::LeafValue;

use super::constants::JENTRY_TYPE_MASK;
use super::constants::STRING_TAG;
use crate::error::Error;
use crate::error::Result;
use crate::RawJsonb;

/// What to do with an object that has members.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum ObjectVisit {
    /// Each member is visited: a scalar is a leaf, and an object or an array
    /// in it is asked about in turn.
    Members,
    /// The object is a leaf.
    Leaf,
}

/// What to do with an array that has elements.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum ArrayVisit {
    /// The array is a leaf.
    Leaf,
    /// Each element is visited as the member of an object is: a scalar is a
    /// leaf, an object with members is walked, and a nested array is asked
    /// about in turn.
    Elements,
}

/// Receives the leaves of [`RawJsonb::visit_leaves`]. `'a` is the lifetime of
/// the bytes that are visited, so that a visitor can keep the keys and the
/// leaves it is given.
pub trait LeafVisitor<'a> {
    /// A place on a path, such as a node of a trie. The visit starts at the
    /// node it is given for the root.
    type Node: Copy;

    /// What to do with the object of `len` members at `node`, where `len` is
    /// not zero. By default its members are visited.
    fn object(&mut self, _node: Self::Node, _len: usize) -> ObjectVisit {
        ObjectVisit::Members
    }

    /// The node of the member `key` of the object at `parent`.
    fn member(&mut self, parent: Self::Node, key: &'a str) -> Self::Node;

    /// The members of the object at `node`, which [`LeafVisitor::object`]
    /// chose to visit, have all been visited, with all that is in them.
    fn end_object(&mut self, _node: Self::Node) {}

    /// What to do with the array of `len` elements at `node`, where `len` is
    /// not zero. By default it is a leaf.
    fn array(&mut self, _node: Self::Node, _len: usize) -> ArrayVisit {
        ArrayVisit::Leaf
    }

    /// The node of the element `index` of the array at `parent`, which
    /// [`LeafVisitor::array`] chose to visit by its elements. Returning
    /// `parent`, as by default, gives every element the path of the array.
    fn element(&mut self, parent: Self::Node, _index: usize) -> Self::Node {
        parent
    }

    /// The elements of the array at `node`, which [`LeafVisitor::array`]
    /// chose to visit, have all been visited, with all that is in them.
    fn end_array(&mut self, _node: Self::Node) {}

    /// A leaf at `node`. The root is a leaf at the node that the visit
    /// started at if it is a scalar, is empty, or is had as a leaf.
    fn leaf(&mut self, node: Self::Node, leaf: Leaf<'a>);
}

/// Receives the paths of [`RawJsonb::visit_leaf_paths`]. Its methods are
/// those of [`LeafVisitor`], with [`LeafPathVisitor::path`] for a leaf.
pub trait LeafPathVisitor<'a> {
    /// See [`LeafVisitor::Node`].
    type Node: Copy;

    /// See [`LeafVisitor::object`].
    fn object(&mut self, _node: Self::Node, _len: usize) -> ObjectVisit {
        ObjectVisit::Members
    }

    /// See [`LeafVisitor::member`].
    fn member(&mut self, parent: Self::Node, key: &'a str) -> Self::Node;

    /// See [`LeafVisitor::end_object`].
    fn end_object(&mut self, _node: Self::Node) {}

    /// See [`LeafVisitor::array`].
    fn array(&mut self, _node: Self::Node, _len: usize) -> ArrayVisit {
        ArrayVisit::Leaf
    }

    /// See [`LeafVisitor::element`].
    fn element(&mut self, parent: Self::Node, _index: usize) -> Self::Node {
        parent
    }

    /// See [`LeafVisitor::end_array`].
    fn end_array(&mut self, _node: Self::Node) {}

    /// There is a leaf at `node`, which is the node that the visit started
    /// at if the root is a leaf.
    fn path(&mut self, node: Self::Node);
}

/// An entry of a container: its `JEntry` type, its payload, and where the
/// payload starts in the container.
struct Entry<'a> {
    type_code: u32,
    payload: &'a [u8],
    offset: usize,
}

/// Reads the entry of `raw` whose `JEntry` is at `jentry` and whose payload
/// starts at `*offset`, and moves `*offset` past the payload.
#[inline]
fn read_entry<'a>(raw: RawJsonb<'a>, jentry: usize, offset: &mut usize) -> Result<Entry<'a>> {
    let jentry = raw.read_jentry(jentry)?;
    // No type has this code. It is rejected here, before a visitor is asked
    // for the node of the entry.
    if jentry.type_code == JENTRY_TYPE_MASK {
        return Err(Error::InvalidJsonb);
    }
    let start = *offset;
    let end = start.saturating_add(jentry.length as usize);
    let payload = raw.slice(start..end)?;
    *offset = end;
    Ok(Entry {
        type_code: jentry.type_code,
        payload,
        offset: start,
    })
}

/// Where the values of the object `raw` with `len` members start: after the
/// header, the `JEntry`s of the keys and of the values, and the keys.
///
/// # Errors
///
/// Returns `Error::InvalidJsonb` if a key is not a string.
#[inline]
fn object_values_start(raw: RawJsonb<'_>, len: usize) -> Result<usize> {
    let mut start = 4 + 8 * len;
    for i in 0..len {
        let key = raw.read_jentry(4 + 4 * i)?;
        if key.type_code != STRING_TAG {
            return Err(Error::InvalidJsonb);
        }
        start = start.saturating_add(key.length as usize);
    }
    Ok(start)
}

impl<'a> RawJsonb<'a> {
    /// Visits each leaf under the root, validating everything on the way:
    /// the leaves are the scalars, the empty objects and arrays, and the
    /// objects and arrays that the visitor chooses to have as leaves. By
    /// default the members of an object are visited and an array is a leaf.
    ///
    /// Unlike [`RawJsonb::visit_scalar_key_values`], this builds no path and
    /// decodes no value: `visitor` gets a node of its own for each member on
    /// the way and a [`Leaf`] that says where the value is. It is also told
    /// when the members of an object and the elements of an array end.
    ///
    /// The root is a value as any other: if it is a scalar, is empty, or is
    /// had as a leaf by the visitor, it is the one leaf, at the node `root`.
    ///
    /// # Errors
    ///
    /// Returns an error for a value that an encoder does not write: invalid
    /// UTF-8, numbers and extension values of a wrong length, entries outside
    /// the data, more than 512 nested containers, and object keys that are
    /// not in order or are repeated. `visitor` may have got some of the
    /// leaves by then.
    ///
    /// # Examples
    ///
    /// ```
    /// use jsonb::Leaf;
    /// use jsonb::LeafVisitor;
    /// use jsonb::OwnedJsonb;
    ///
    /// /// Counts the leaves at each depth.
    /// struct Depths(Vec<usize>);
    ///
    /// impl LeafVisitor<'_> for Depths {
    ///     type Node = usize;
    ///
    ///     fn member(&mut self, parent: usize, _key: &str) -> usize {
    ///         parent + 1
    ///     }
    ///
    ///     fn leaf(&mut self, depth: usize, _leaf: Leaf<'_>) {
    ///         self.0.resize(self.0.len().max(depth + 1), 0);
    ///         self.0[depth] += 1;
    ///     }
    /// }
    ///
    /// let jsonb: OwnedJsonb = r#"{"a":1,"b":{"c":[1,2],"d":"x"}}"#.parse().unwrap();
    /// let mut depths = Depths(Vec::new());
    /// jsonb.as_raw().visit_leaves(0, &mut depths).unwrap();
    /// assert_eq!(depths.0, [0, 1, 2]);
    /// ```
    pub fn visit_leaves<V: LeafVisitor<'a>>(&self, root: V::Node, visitor: &mut V) -> Result<()> {
        walk::visit(self.data, root, visitor)
    }

    /// Visits the path of each leaf, as [`RawJsonb::visit_leaves`] does, but
    /// checks less: object keys may be in any order, and an array or object
    /// that is a leaf is not read past its header.
    ///
    /// # Errors
    ///
    /// Returns an error for a scalar or a key that an encoder does not write,
    /// for entries outside the data, and for more than 512 nested containers.
    pub fn visit_leaf_paths<V: LeafPathVisitor<'a>>(
        &self,
        root: V::Node,
        visitor: &mut V,
    ) -> Result<()> {
        paths::visit(*self, root, visitor)
    }
}
