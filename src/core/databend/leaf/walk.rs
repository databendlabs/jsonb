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

//! The walks of [`RawJsonb::visit_leaves`], which validates all it visits,
//! and of [`RawJsonb::visit_leaf_paths`], which reports no values and so does
//! not check the containers that are leaves.

use super::super::constants::*;
use super::super::util::decode_str;
use super::pos::scalar_kind;
use super::ArrayVisit;
use super::Leaf;
use super::LeafKind;
use super::LeafPathVisitor;
use super::LeafPos;
use super::LeafVisitor;
use super::ObjectVisit;
use crate::constants::enter_container;
use crate::error::Error;
use crate::error::Result;
use crate::RawJsonb;

struct Entry<'a> {
    type_code: u32,
    payload: &'a [u8],
    offset: usize,
}

impl<'a> RawJsonb<'a> {
    /// Reads the entry whose `JEntry` is at `jentry` and whose payload
    /// starts at `*offset`, and moves `*offset` past the payload.
    #[inline]
    fn read_entry(self, jentry: usize, offset: &mut usize) -> Result<Entry<'a>> {
        let jentry = self.read_jentry(jentry)?;
        // No type has this code. It is rejected here, before a visitor is asked
        // for the node of the entry.
        if jentry.type_code == JENTRY_TYPE_MASK {
            return Err(Error::InvalidJsonb);
        }
        let start = *offset;
        let end = start.saturating_add(jentry.length as usize);
        let payload = self.slice(start..end)?;
        *offset = end;
        Ok(Entry {
            type_code: jentry.type_code,
            payload,
            offset: start,
        })
    }

    /// Where the values of this object of `len` members start: after the
    /// header, the `JEntry`s of the keys and of the values, and the keys.
    ///
    /// # Errors
    ///
    /// Returns `Error::InvalidJsonb` if a key is not a string.
    #[inline]
    fn object_values_start(self, len: usize) -> Result<usize> {
        let mut start = 4 + 8 * len;
        for i in 0..len {
            let key = self.read_jentry(4 + 4 * i)?;
            if key.type_code != STRING_TAG {
                return Err(Error::InvalidJsonb);
            }
            start = start.saturating_add(key.length as usize);
        }
        Ok(start)
    }
}

pub(super) fn visit_leaves<'a, V: LeafVisitor<'a>>(
    doc: &'a [u8],
    root: V::Node,
    visitor: &mut V,
) -> Result<()> {
    Walk { doc, visitor }.container(doc, 0, root, 0)
}

/// Validates the scalar under the scalar header of `raw`, which is nested in
/// `depth` containers, and returns its kind and the length of its payload,
/// which starts 8 bytes into `raw`.
///
/// # Errors
///
/// Returns `Error::InvalidJsonb` for a container under the scalar header,
/// which no encoder writes, and the errors of [`scalar_kind`].
fn scalar_container(raw: RawJsonb<'_>, depth: usize) -> Result<(LeafKind, usize)> {
    enter_container(depth)?;
    let jentry = raw.read_jentry(4)?;
    if jentry.type_code == CONTAINER_TAG {
        return Err(Error::InvalidJsonb);
    }
    let len = jentry.length as usize;
    let payload = raw.slice(8..8usize.saturating_add(len))?;
    Ok((scalar_kind(jentry.type_code, payload)?, len))
}

struct Walk<'a, 'v, V> {
    /// The bytes that the positions of the leaves are in.
    doc: &'a [u8],
    visitor: &'v mut V,
}

impl<'a, V: LeafVisitor<'a>> Walk<'a, '_, V> {
    /// Walks the object `raw` of `len` members, which is at `base` in the
    /// document and at `node`, nested in `depth` containers.
    fn object(
        &mut self,
        raw: RawJsonb<'a>,
        base: usize,
        len: usize,
        node: V::Node,
        depth: usize,
    ) -> Result<()> {
        let depth = enter_container(depth)?;
        let mut key_offset = 4 + 8 * len;
        let mut value_offset = raw.object_values_start(len)?;
        let mut last_key: Option<&[u8]> = None;
        for i in 0..len {
            let key = raw.read_entry(4 + 4 * i, &mut key_offset)?.payload;
            // Lookups search the keys, so they must be in order, each once.
            if last_key.is_some_and(|last| last >= key) {
                return Err(Error::InvalidJsonb);
            }
            last_key = Some(key);
            let key = decode_str(key)?;
            let value = raw.read_entry(4 + 4 * (len + i), &mut value_offset)?;
            let child = self.visitor.member(node, key);
            self.value(value, base, child, depth)?;
        }
        self.visitor.end_object(node);
        Ok(())
    }

    /// Walks the elements of the array `raw`, as [`Self::object`] walks the
    /// members of an object.
    fn array(
        &mut self,
        raw: RawJsonb<'a>,
        base: usize,
        len: usize,
        node: V::Node,
        depth: usize,
    ) -> Result<()> {
        let depth = enter_container(depth)?;
        let mut offset = 4 + 4 * len;
        for i in 0..len {
            let element = raw.read_entry(4 + 4 * i, &mut offset)?;
            let child = self.visitor.element(node, i);
            self.value(element, base, child, depth)?;
        }
        self.visitor.end_array(node);
        Ok(())
    }

    /// Visits the value `entry` of a container that is at `base` in the
    /// document and nested in `depth` containers, itself included.
    fn value(&mut self, entry: Entry<'a>, base: usize, node: V::Node, depth: usize) -> Result<()> {
        let offset = base + entry.offset;
        if entry.type_code != CONTAINER_TAG {
            let kind = scalar_kind(entry.type_code, entry.payload)?;
            self.leaf(node, LeafPos::new(kind, offset, entry.payload.len()));
            return Ok(());
        }
        self.container(entry.payload, offset, node, depth)
    }

    /// Visits the value under the header of `payload`, which is at `offset`
    /// in the document and nested in `depth` containers: the root, or a
    /// value that is not stored as a scalar.
    fn container(
        &mut self,
        payload: &'a [u8],
        offset: usize,
        node: V::Node,
        depth: usize,
    ) -> Result<()> {
        let raw = RawJsonb::new(payload);
        match raw.read_header(0)? {
            // A scalar under a header of its own, as the root is. No encoder
            // nests one.
            (SCALAR_CONTAINER_TAG, _) => {
                let (kind, len) = scalar_container(raw, depth)?;
                self.leaf(node, LeafPos::new(kind, offset + 8, len));
                Ok(())
            }
            (OBJECT_CONTAINER_TAG, len)
                if len > 0 && self.visitor.object(node, len) == ObjectVisit::Members =>
            {
                self.object(raw, offset, len, node, depth)
            }
            (ARRAY_CONTAINER_TAG, len)
                if len > 0 && self.visitor.array(node, len) == ArrayVisit::Elements =>
            {
                self.array(raw, offset, len, node, depth)
            }
            (header, len) => {
                check_canonical(raw, depth)?;
                let kind = if header == ARRAY_CONTAINER_TAG {
                    LeafKind::Array
                } else {
                    LeafKind::Object
                };
                // A nested payload has its length in the 28 bits of a
                // `JEntry`, but the root is as long as the document.
                if u32::try_from(payload.len()).is_err() {
                    return Err(Error::InvalidJsonb);
                }
                self.leaf(
                    node,
                    LeafPos::container(kind, offset, payload.len(), len == 0),
                );
                Ok(())
            }
        }
    }

    #[inline]
    fn leaf(&mut self, node: V::Node, pos: LeafPos) {
        self.visitor.leaf(node, Leaf { pos, doc: self.doc });
    }
}

fn check_canonical(raw: RawJsonb<'_>, depth: usize) -> Result<()> {
    let depth = enter_container(depth)?;
    match raw.read_header(0)? {
        (ARRAY_CONTAINER_TAG, len) => {
            let mut offset = 4 + 4 * len;
            for i in 0..len {
                check_value(raw.read_entry(4 + 4 * i, &mut offset)?, depth)?;
            }
            Ok(())
        }
        (OBJECT_CONTAINER_TAG, len) => {
            let mut key_offset = 4 + 8 * len;
            let mut value_offset = raw.object_values_start(len)?;
            let mut last_key: Option<&[u8]> = None;
            for i in 0..len {
                let key = raw.read_entry(4 + 4 * i, &mut key_offset)?.payload;
                if last_key.is_some_and(|last| last >= key) {
                    return Err(Error::InvalidJsonb);
                }
                last_key = Some(key);
                decode_str(key)?;
            }
            for i in 0..len {
                let value = raw.read_entry(4 + 4 * (len + i), &mut value_offset)?;
                check_value(value, depth)?;
            }
            Ok(())
        }
        _ => Err(Error::InvalidJsonb),
    }
}

fn check_value(entry: Entry<'_>, depth: usize) -> Result<()> {
    if entry.type_code == CONTAINER_TAG {
        check_canonical(RawJsonb::new(entry.payload), depth)
    } else {
        scalar_kind(entry.type_code, entry.payload).map(drop)
    }
}

pub(super) fn visit_paths<'a, V: LeafPathVisitor<'a>>(
    raw: RawJsonb<'a>,
    root: V::Node,
    visitor: &mut V,
) -> Result<()> {
    match raw.read_header(0)? {
        (SCALAR_CONTAINER_TAG, _) => {
            scalar_container(raw, 0)?;
            visitor.path(root);
            Ok(())
        }
        (OBJECT_CONTAINER_TAG, len)
            if len > 0 && visitor.object(root, len) == ObjectVisit::Members =>
        {
            path_object(raw, len, root, 0, visitor)
        }
        (ARRAY_CONTAINER_TAG, len)
            if len > 0 && visitor.array(root, len) == ArrayVisit::Elements =>
        {
            path_array(raw, len, root, 0, visitor)
        }
        _ => {
            visitor.path(root);
            Ok(())
        }
    }
}

/// Walks the object `raw` of `len` members at `node`, nested in `depth`
/// containers.
fn path_object<'a, V: LeafPathVisitor<'a>>(
    raw: RawJsonb<'a>,
    len: usize,
    node: V::Node,
    depth: usize,
    visitor: &mut V,
) -> Result<()> {
    let depth = enter_container(depth)?;
    let mut key_offset = 4 + 8 * len;
    let mut value_offset = raw.object_values_start(len)?;
    for i in 0..len {
        let key = decode_str(raw.read_entry(4 + 4 * i, &mut key_offset)?.payload)?;
        let value = raw.read_entry(4 + 4 * (len + i), &mut value_offset)?;
        check_scalar(&value)?;
        let child = visitor.member(node, key);
        path_value(value, child, depth, visitor)?;
    }
    visitor.end_object(node);
    Ok(())
}

/// Walks the elements of the array `raw`, as [`path_object`] walks members.
fn path_array<'a, V: LeafPathVisitor<'a>>(
    raw: RawJsonb<'a>,
    len: usize,
    node: V::Node,
    depth: usize,
    visitor: &mut V,
) -> Result<()> {
    let depth = enter_container(depth)?;
    let mut offset = 4 + 4 * len;
    for i in 0..len {
        let element = raw.read_entry(4 + 4 * i, &mut offset)?;
        check_scalar(&element)?;
        let child = visitor.element(node, i);
        path_value(element, child, depth, visitor)?;
    }
    visitor.end_array(node);
    Ok(())
}

/// A scalar is validated before its node is asked for, so that an invalid
/// one adds no path.
fn check_scalar(entry: &Entry<'_>) -> Result<()> {
    if entry.type_code != CONTAINER_TAG {
        scalar_kind(entry.type_code, entry.payload)?;
    }
    Ok(())
}

/// Walks the value `entry` at `node` if it has members or elements to visit,
/// and reports the path of a leaf otherwise.
fn path_value<'a, V: LeafPathVisitor<'a>>(
    entry: Entry<'a>,
    node: V::Node,
    depth: usize,
    visitor: &mut V,
) -> Result<()> {
    if entry.type_code == CONTAINER_TAG {
        enter_container(depth)?;
        let raw = RawJsonb::new(entry.payload);
        match raw.read_header(0)? {
            (OBJECT_CONTAINER_TAG, len)
                if len > 0 && visitor.object(node, len) == ObjectVisit::Members =>
            {
                return path_object(raw, len, node, depth, visitor);
            }
            (ARRAY_CONTAINER_TAG, len)
                if len > 0 && visitor.array(node, len) == ArrayVisit::Elements =>
            {
                return path_array(raw, len, node, depth, visitor);
            }
            _ => {}
        }
    }
    visitor.path(node);
    Ok(())
}
