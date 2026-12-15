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

//! The walk of [`RawJsonb::visit_leaf_paths`], which reports no values and
//! so does not check the containers that are leaves.

use super::super::constants::*;
use super::super::util::decode_str;
use super::object_values_start;
use super::pos::scalar_kind;
use super::read_entry;
use super::walk::scalar_container;
use super::ArrayVisit;
use super::Entry;
use super::LeafPathVisitor;
use super::ObjectVisit;
use crate::constants::enter_container;
use crate::error::Result;
use crate::RawJsonb;

pub(super) fn visit<'a, V: LeafPathVisitor<'a>>(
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
            object(raw, len, root, 0, visitor)
        }
        (ARRAY_CONTAINER_TAG, len)
            if len > 0 && visitor.array(root, len) == ArrayVisit::Elements =>
        {
            array(raw, len, root, 0, visitor)
        }
        _ => {
            visitor.path(root);
            Ok(())
        }
    }
}

/// Walks the object `raw` of `len` members at `node`, nested in `depth`
/// containers.
fn object<'a, V: LeafPathVisitor<'a>>(
    raw: RawJsonb<'a>,
    len: usize,
    node: V::Node,
    depth: usize,
    visitor: &mut V,
) -> Result<()> {
    let depth = enter_container(depth)?;
    let mut key_offset = 4 + 8 * len;
    let mut value_offset = object_values_start(raw, len)?;
    for i in 0..len {
        let key = decode_str(read_entry(raw, 4 + 4 * i, &mut key_offset)?.payload)?;
        let value = read_entry(raw, 4 + 4 * (len + i), &mut value_offset)?;
        check_scalar(&value)?;
        let child = visitor.member(node, key);
        self::value(value, child, depth, visitor)?;
    }
    visitor.end_object(node);
    Ok(())
}

/// Walks the elements of the array `raw`, as [`object`] walks members.
fn array<'a, V: LeafPathVisitor<'a>>(
    raw: RawJsonb<'a>,
    len: usize,
    node: V::Node,
    depth: usize,
    visitor: &mut V,
) -> Result<()> {
    let depth = enter_container(depth)?;
    let mut offset = 4 + 4 * len;
    for i in 0..len {
        let element = read_entry(raw, 4 + 4 * i, &mut offset)?;
        check_scalar(&element)?;
        let child = visitor.element(node, i);
        value(element, child, depth, visitor)?;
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
fn value<'a, V: LeafPathVisitor<'a>>(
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
                return object(raw, len, node, depth, visitor);
            }
            (ARRAY_CONTAINER_TAG, len)
                if len > 0 && visitor.array(node, len) == ArrayVisit::Elements =>
            {
                return array(raw, len, node, depth, visitor);
            }
            _ => {}
        }
    }
    visitor.path(node);
    Ok(())
}
