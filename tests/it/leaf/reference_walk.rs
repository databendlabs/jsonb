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

//! The walks of JSONB objects that Databend had of its own for virtual
//! columns, in `virtual_column/path_trie.rs`, kept as they were to check the
//! leaf visitors against, with their `#[inline]` attributes. Only the trie
//! is the one of these tests.

use super::reference_codec::*;
use super::Trie;
use super::ROOT;

/// A leaf: its `JEntry` type, and its payload's offset and length.
pub type RawSlice = (u32, usize, usize);

#[inline]
fn read_jentry(data: &[u8], offset: usize) -> Result<(u32, usize), ()> {
    read_be_u32(data, offset).and_then(decode_jentry).ok_or(())
}

#[inline]
fn validate_scalar_entry(type_code: u32, payload: &[u8]) -> Result<(), ()> {
    let valid = match type_code {
        NULL_JENTRY | TRUE_JENTRY | FALSE_JENTRY => true,
        STRING_TAG => validate_utf8(payload),
        NUMBER_TAG => validate_number(payload),
        EXTENSION_TAG => validate_extension(payload),
        _ => false,
    };
    if valid {
        Ok(())
    } else {
        Err(())
    }
}

#[inline]
fn validate_scalar_container(raw: &[u8], depth: usize) -> Result<(u32, usize), ()> {
    enter_depth(depth).ok_or(())?;
    let (inner_type, inner_len) = read_jentry(raw, 4)?;
    if inner_type == CONTAINER_TAG {
        return Err(());
    }
    let inner_end = 8usize.checked_add(inner_len).ok_or(())?;
    let inner_payload = raw.get(8..inner_end).ok_or(())?;
    validate_scalar_entry(inner_type, inner_payload)?;
    Ok((inner_type, inner_len))
}

#[inline]
fn walk_object_entries<F>(
    obj: &[u8],
    obj_rel_offset: usize,
    len: usize,
    depth: usize,
    require_sorted_unique_keys: bool,
    mut on_entry: F,
) -> Result<(), ()>
where
    F: FnMut(&str, u32, &[u8], usize, usize) -> Result<(), ()>,
{
    let next_depth = enter_depth(depth).ok_or(())?;
    let mut keys_byte_len = 0usize;
    for i in 0..len {
        let (key_type, key_len) = read_jentry(obj, 4 + 4 * i)?;
        if key_type != STRING_TAG {
            return Err(());
        }
        keys_byte_len = keys_byte_len.checked_add(key_len).ok_or(())?;
    }

    let mut key_jentry_pos = 4usize;
    let mut val_jentry_pos = 4 + 4 * len;
    let mut key_offset = 4 + 8 * len;
    let mut val_offset = key_offset.checked_add(keys_byte_len).ok_or(())?;
    let mut prev_key: Option<&[u8]> = None;

    for _ in 0..len {
        let (_, key_len) = read_jentry(obj, key_jentry_pos)?;
        let key_end = key_offset.checked_add(key_len).ok_or(())?;
        let key_bytes = obj.get(key_offset..key_end).ok_or(())?;
        if require_sorted_unique_keys && prev_key.is_some_and(|prev| prev >= key_bytes) {
            return Err(());
        }
        prev_key = Some(key_bytes);
        let key_str = std::str::from_utf8(key_bytes).map_err(|_| ())?;
        key_jentry_pos += 4;
        key_offset = key_end;

        let (val_type, val_len) = read_jentry(obj, val_jentry_pos)?;
        let val_end = val_offset.checked_add(val_len).ok_or(())?;
        let val_bytes = obj.get(val_offset..val_end).ok_or(())?;
        let val_rel_offset = obj_rel_offset + val_offset;
        val_jentry_pos += 4;
        val_offset = val_end;

        on_entry(key_str, val_type, val_bytes, val_rel_offset, next_depth)?;
    }
    Ok(())
}

/// The walk that the virtual column builder used.
pub fn visit_object_leaves<F>(row: &[u8], trie: &mut Trie, mut on_leaf: F) -> Result<(), ()>
where
    F: FnMut(u32, RawSlice),
{
    match validate_header(row).ok_or(())? {
        (SCALAR_CONTAINER_TAG, _) => validate_scalar_container(row, 0).map(drop),
        (ARRAY_CONTAINER_TAG, _) => Ok(()),
        (OBJECT_CONTAINER_TAG, 0) => Ok(()),
        (OBJECT_CONTAINER_TAG, len) => walk_leaves(row, 0, len, ROOT, 0, trie, &mut on_leaf),
        _ => Err(()),
    }
}

fn walk_leaves<F>(
    obj: &[u8],
    obj_rel_offset: usize,
    len: usize,
    parent: u32,
    depth: usize,
    trie: &mut Trie,
    on_leaf: &mut F,
) -> Result<(), ()>
where
    F: FnMut(u32, RawSlice),
{
    walk_object_entries(
        obj,
        obj_rel_offset,
        len,
        depth,
        true,
        |key, val_type, val_bytes, val_rel_offset, next_depth| {
            let child = trie.get_or_insert_child(parent, key);
            if val_type == CONTAINER_TAG {
                match validate_header(val_bytes).ok_or(())? {
                    (OBJECT_CONTAINER_TAG, sub_len) if sub_len > 0 => {
                        let offset = val_rel_offset;
                        walk_leaves(val_bytes, offset, sub_len, child, next_depth, trie, on_leaf)?;
                    }
                    (SCALAR_CONTAINER_TAG, _) => {
                        let (inner_type, inner_len) =
                            validate_scalar_container(val_bytes, next_depth)?;
                        let pid = trie.ensure_path_id(child);
                        on_leaf(pid, (inner_type, val_rel_offset + 8, inner_len));
                    }
                    (ARRAY_CONTAINER_TAG | OBJECT_CONTAINER_TAG, _) => {
                        validate_container(val_bytes, next_depth).ok_or(())?;
                        let pid = trie.ensure_path_id(child);
                        on_leaf(pid, (CONTAINER_TAG, val_rel_offset, val_bytes.len()));
                    }
                    _ => return Err(()),
                }
            } else {
                validate_scalar_entry(val_type, val_bytes)?;
                let pid = trie.ensure_path_id(child);
                on_leaf(pid, (val_type, val_rel_offset, val_bytes.len()));
            }
            Ok(())
        },
    )
}

/// The walk that the path statistics used: it counts each path, and stops
/// adding paths once there are `max_paths`.
pub fn visit_object_paths_bounded(
    row: &[u8],
    trie: &mut Trie,
    counts: &mut Vec<u64>,
    complete: &mut bool,
    max_paths: usize,
) -> Result<(), ()> {
    match validate_header(row).ok_or(())? {
        (SCALAR_CONTAINER_TAG, _) => validate_scalar_container(row, 0).map(drop),
        (ARRAY_CONTAINER_TAG, _) | (OBJECT_CONTAINER_TAG, 0) => Ok(()),
        (OBJECT_CONTAINER_TAG, len) => {
            walk_paths(row, Some(ROOT), len, 0, trie, counts, complete, max_paths)
        }
        _ => Err(()),
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_paths(
    obj: &[u8],
    parent: Option<u32>,
    len: usize,
    depth: usize,
    trie: &mut Trie,
    counts: &mut Vec<u64>,
    complete: &mut bool,
    max_paths: usize,
) -> Result<(), ()> {
    walk_object_entries(
        obj,
        0,
        len,
        depth,
        false,
        |key, val_type, val_bytes, _, next_depth| {
            if val_type != CONTAINER_TAG {
                validate_scalar_entry(val_type, val_bytes)?;
            }
            let child = parent.and_then(|parent_node| {
                if counts.len() < max_paths {
                    Some(trie.get_or_insert_child(parent_node, key))
                } else {
                    trie.find_child(parent_node, key)
                }
            });
            if val_type == CONTAINER_TAG {
                enter_depth(next_depth).ok_or(())?;
                let (sub_type, sub_len) = validate_header(val_bytes).ok_or(())?;
                if sub_type == OBJECT_CONTAINER_TAG && sub_len > 0 {
                    return walk_paths(
                        val_bytes, child, sub_len, next_depth, trie, counts, complete, max_paths,
                    );
                }
            }
            count_path(child, trie, counts, complete, max_paths);
            Ok(())
        },
    )
}

/// Counts a leaf at `node`, which is `None` once the paths are capped and
/// the trie does not have this one.
pub fn count_path(
    node: Option<u32>,
    trie: &mut Trie,
    counts: &mut Vec<u64>,
    complete: &mut bool,
    max_paths: usize,
) {
    match node {
        Some(node) => {
            if let Some(pid) = trie.path_id(node) {
                counts[pid as usize] += 1;
            } else if counts.len() < max_paths {
                let pid = trie.ensure_path_id(node);
                assert_eq!(pid as usize, counts.len());
                counts.push(1);
            } else {
                *complete = false;
            }
        }
        None => *complete = false,
    }
}
