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

//! Writes JSONB for JSON text as it is parsed, from a tape of the values.
//!
//! Recording the values on a compact tape and keeping its buffers in a
//! thread-local for the next document is inspired by the document builder of
//! [sonic-rs](https://github.com/cloudwego/sonic-rs).

use std::cell::RefCell;
use std::mem::size_of;

use super::constants::*;
use super::util::SMALL_NUMBER_LEN;
use crate::error::Error;
use crate::error::ParseErrorCode;
use crate::error::Result;
use crate::util::unescape_str_into;
use crate::util::Escapes;
use crate::Number;

/// A value recorded on the tape of a [`JsonbTextWriter`]: its index there.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct NodeId(usize);

/// An array being recorded.
pub(crate) struct ArrayFrame {
    node: usize,
    len: usize,
    /// The size of its JSONB encoding so far.
    size: usize,
    /// Whether an element so far is too large to encode.
    too_large: bool,
}

/// An object being recorded.
pub(crate) struct ObjectFrame {
    node: usize,
    member_start: usize,
}

/// A value on the tape. An array is followed by its elements, each with the
/// values nested in it; the members of an object are listed apart, in key
/// order, as their keys arrive after the values they would precede.
///
/// Lengths are `u32`. A longer string is recorded as `u32::MAX` bytes long;
/// it is too large for JSONB either way, so it is never written.
#[derive(Debug, Clone, Copy)]
enum Node {
    Null,
    True,
    False,
    /// An encoded number of up to `SMALL_NUMBER_LEN` bytes.
    InlineNumber {
        len: u8,
        bytes: [u8; SMALL_NUMBER_LEN],
    },
    /// A longer encoded number in `scalars`.
    Number {
        len: u32,
        start: usize,
    },
    /// A string in the input.
    Str {
        len: u32,
        start: usize,
    },
    /// An unescaped string in `scalars`.
    ScalarStr {
        len: u32,
        start: usize,
    },
    /// An array of `len` elements, described by `containers[info]`.
    Array {
        len: u32,
        info: usize,
    },
    /// An object of `len` members, described by `containers[info]`.
    Object {
        len: u32,
        info: usize,
    },
}

// Cap the tape cost per value; nodes can be smaller on 32-bit targets.
const _: () = assert!(size_of::<Node>() <= 16);

/// What is known of a container once it ends.
#[derive(Debug, Clone, Copy)]
struct Container {
    /// The size of its JSONB encoding.
    size: usize,
    /// The index on the tape after its last nested value.
    end: usize,
    /// For an object, where its members start in `members`.
    member_start: usize,
    /// Whether it, or a value nested in it, is too large to encode: a
    /// `JEntry` length or a container length that does not fit.
    too_large: bool,
}

/// A string or key on the tape: a range of the input or of `scalars`.
#[derive(Debug, Clone, Copy)]
pub(crate) enum TapeText {
    Input { start: usize, len: usize },
    Scalars { start: usize, len: usize },
}

impl TapeText {
    fn len(self) -> usize {
        match self {
            TapeText::Input { len, .. } | TapeText::Scalars { len, .. } => len,
        }
    }
}

/// A member of an object being recorded, until the object ends.
#[derive(Debug, Clone, Copy)]
struct PendingMember {
    key: TapeText,
    /// The first eight bytes of the key, padded with zeros, as a big-endian
    /// number: comparing these orders most keys without reading them.
    prefix: u64,
    /// The position that a duplicate key error reports.
    pos: usize,
    value: usize,
}

/// The buffers a [`JsonbTextWriter`] records into.
#[derive(Default)]
struct Tape {
    nodes: Vec<Node>,
    containers: Vec<Container>,
    /// The members of the ended objects, each object in key order.
    members: Vec<(TapeText, usize)>,
    /// The members of the objects being recorded.
    pending: Vec<PendingMember>,
    /// Encoded numbers too long for a node, and unescaped strings.
    scalars: Vec<u8>,
}

impl Tape {
    /// The bytes that the buffers have allocated.
    fn capacity_bytes(&self) -> usize {
        self.nodes.capacity() * size_of::<Node>()
            + self.containers.capacity() * size_of::<Container>()
            + self.members.capacity() * size_of::<(TapeText, usize)>()
            + self.pending.capacity() * size_of::<PendingMember>()
            + self.scalars.capacity()
    }

    fn clear(&mut self) {
        self.nodes.clear();
        self.containers.clear();
        self.members.clear();
        self.pending.clear();
        self.scalars.clear();
    }
}

/// The most bytes of tape that a thread keeps for its next document.
const MAX_REUSED_TAPE_BYTES: usize = 1024 * 1024;

/// The most nodes reserved before parsing; a larger tape grows as it fills.
const MAX_RESERVED_NODES: usize = 32 * 1024;

thread_local! {
    /// A tape kept from the last document parsed on this thread, so that
    /// parsing many small documents does not allocate for each one.
    static REUSED_TAPE: RefCell<Tape> = RefCell::new(Tape::default());
}

/// Writes JSONB for JSON text as it is parsed.
///
/// Parsing records a compact tape of the values: strings without escapes as
/// ranges of the input, strings with escapes decoded into the tape, and
/// numbers encoded. When a container ends, its size is known,
/// and an object sorts its members by key. [`Self::finish`] then writes the
/// JSONB in one pass, each byte once, into the reserved size.
///
/// The bytes are the same as encoding a parsed tree, and so are the errors:
/// encoding errors such as `Error::ValueTooLarge` come from `finish`, after a
/// syntax error anywhere in the text would have been reported. Like the
/// encoder, the writer only checks the sizes of the values it keeps, and not
/// the size of the top-level container, which has no `JEntry`.
pub(crate) struct JsonbTextWriter<'a, 'b> {
    input: &'a [u8],
    buf: &'b mut Vec<u8>,
    tape: Tape,
    /// An error from encoding a number, reported by `finish`.
    deferred: Option<Error>,
}

impl Drop for JsonbTextWriter<'_, '_> {
    fn drop(&mut self) {
        if self.tape.capacity_bytes() <= MAX_REUSED_TAPE_BYTES {
            let mut tape = std::mem::take(&mut self.tape);
            tape.clear();
            // Nothing is kept while the thread is being torn down.
            let _ = REUSED_TAPE.try_with(|reused| reused.replace(tape));
        }
    }
}

impl<'a, 'b> JsonbTextWriter<'a, 'b> {
    /// Creates a writer for the JSON text `input` that appends to `buf`.
    pub(crate) fn new(buf: &'b mut Vec<u8>, input: &'a [u8]) -> Self {
        let mut tape = REUSED_TAPE
            .try_with(|reused| reused.take())
            .unwrap_or_default();
        // Compact JSON text has up to about one value per four bytes.
        tape.nodes
            .reserve((input.len() / 4).clamp(4, MAX_RESERVED_NODES));
        Self {
            input,
            buf,
            tape,
            deferred: None,
        }
    }

    pub(crate) fn null(&mut self) -> NodeId {
        self.push(Node::Null)
    }

    pub(crate) fn boolean(&mut self, value: bool) -> NodeId {
        self.push(if value { Node::True } else { Node::False })
    }

    pub(crate) fn number(&mut self, value: &Number) -> NodeId {
        match value.compact_encode_small() {
            Ok(Some((bytes, len))) => {
                return self.push(Node::InlineNumber {
                    len: len as u8,
                    bytes,
                });
            }
            Ok(None) => {}
            Err(err) => {
                self.deferred.get_or_insert(err);
                return self.push(Node::Number { len: 0, start: 0 });
            }
        }
        let scalars = &mut self.tape.scalars;
        let start = scalars.len();
        let len = match value.compact_encode(&mut *scalars) {
            Ok(len) => len,
            Err(err) => {
                self.deferred.get_or_insert(err);
                scalars.truncate(start);
                0
            }
        };
        self.push(Node::Number {
            len: saturate(len),
            start,
        })
    }

    /// A string of the input, without escapes, of `len` bytes at `start`.
    pub(crate) fn input_text(&mut self, start: usize, len: usize) -> TapeText {
        TapeText::Input { start, len }
    }

    /// A string with escapes, whose text between the quotes is `escaped`,
    /// decoded into the tape.
    ///
    /// # Errors
    ///
    /// The syntax errors of `crate::util::parse_string`, at `idx`.
    pub(crate) fn escaped_text(
        &mut self,
        escaped: &[u8],
        escapes: Escapes,
        idx: &mut usize,
    ) -> Result<TapeText> {
        let scalars = &mut self.tape.scalars;
        let start = scalars.len();
        unescape_str_into(escaped, escapes, idx, scalars)?;
        Ok(TapeText::Scalars {
            start,
            len: scalars.len() - start,
        })
    }

    pub(crate) fn string(&mut self, text: TapeText) -> NodeId {
        let node = match text {
            TapeText::Input { start, len } => Node::Str {
                len: saturate(len),
                start,
            },
            TapeText::Scalars { start, len } => Node::ScalarStr {
                len: saturate(len),
                start,
            },
        };
        self.push(node)
    }

    pub(crate) fn begin_array(&mut self) -> ArrayFrame {
        let node = self.tape.nodes.len();
        self.tape.nodes.push(Node::Array { len: 0, info: 0 });
        ArrayFrame {
            node,
            len: 0,
            size: 4,
            too_large: false,
        }
    }

    pub(crate) fn push_element(&mut self, array: &mut ArrayFrame, value: NodeId) {
        let size = self.size(value.0);
        array.too_large |= self.child_too_large(value.0, size);
        array.len += 1;
        array.size += 4 + size;
    }

    pub(crate) fn end_array(&mut self, array: ArrayFrame) -> NodeId {
        let ArrayFrame {
            node,
            len,
            size,
            too_large,
        } = array;
        let info = self.tape.containers.len();
        self.tape.containers.push(Container {
            size,
            end: self.tape.nodes.len(),
            member_start: 0,
            too_large: too_large || len > CONTAINER_HEADER_LEN_MASK as usize,
        });
        self.tape.nodes[node] = Node::Array {
            len: saturate(len),
            info,
        };
        NodeId(node)
    }

    pub(crate) fn begin_object(&mut self) -> ObjectFrame {
        let node = self.tape.nodes.len();
        self.tape.nodes.push(Node::Object { len: 0, info: 0 });
        ObjectFrame {
            node,
            member_start: self.tape.pending.len(),
        }
    }

    pub(crate) fn push_member(&mut self, key: TapeText, pos: usize, value: NodeId) {
        let bytes = text_bytes(self.input, &self.tape.scalars, key);
        self.tape.pending.push(PendingMember {
            key,
            prefix: key_prefix(bytes),
            pos,
            value: value.0,
        });
    }

    /// Ends an object: sorts its members by key.
    ///
    /// # Errors
    ///
    /// Returns an `ObjectDuplicateKey` syntax error at the second of the first
    /// two equal keys in key order, unless `allow_duplicate_keys` is set; then
    /// the last member of each key is kept.
    pub(crate) fn end_object(
        &mut self,
        object: ObjectFrame,
        allow_duplicate_keys: bool,
    ) -> Result<NodeId> {
        let ObjectFrame { node, member_start } = object;
        let input = self.input;
        let Tape {
            nodes,
            containers,
            members,
            pending,
            scalars,
        } = &mut self.tape;
        let key = |text: TapeText| text_bytes(input, scalars, text);
        let same_key =
            |a: &PendingMember, b: &PendingMember| a.prefix == b.prefix && key(a.key) == key(b.key);
        let pending_members = &mut pending[member_start..];
        // A stable sort keeps the members of a key in input order.
        if pending_members.len() > 1 {
            pending_members.sort_by(|a, b| {
                a.prefix
                    .cmp(&b.prefix)
                    .then_with(|| key(a.key).cmp(key(b.key)))
            });
        }
        let has_duplicates = (1..pending_members.len())
            .find(|&i| same_key(&pending_members[i - 1], &pending_members[i]));
        if let Some(i) = has_duplicates {
            if !allow_duplicate_keys {
                let name = String::from_utf8_lossy(key(pending_members[i].key));
                let code = ParseErrorCode::ObjectDuplicateKey(name.into_owned());
                return Err(Error::Syntax(code, pending_members[i].pos));
            }
        }

        let start = members.len();
        let mut size = 4;
        for (i, member) in pending_members.iter().enumerate() {
            // Keep the last member of each key.
            if has_duplicates.is_some() && i > 0 && same_key(&pending_members[i - 1], member) {
                let (last, dropped) = members.pop().unwrap();
                size -= 8 + last.len() + node_size(nodes, containers, dropped);
            }
            size += 8 + member.key.len() + node_size(nodes, containers, member.value);
            members.push((member.key, member.value));
        }
        pending.truncate(member_start);

        let len = members.len() - start;
        let too_large = len > CONTAINER_HEADER_LEN_MASK as usize
            || members[start..].iter().any(|&(key, value)| {
                let size = node_size(nodes, containers, value);
                key.len() > JENTRY_OFF_LEN_MASK as usize
                    || too_large_child(nodes, containers, value, size)
            });
        let info = containers.len();
        containers.push(Container {
            size,
            end: nodes.len(),
            member_start: start,
            too_large,
        });
        nodes[node] = Node::Object {
            len: saturate(len),
            info,
        };
        Ok(NodeId(node))
    }

    /// Writes the document whose top-level value is `value`.
    ///
    /// # Errors
    ///
    /// Returns the first error found while encoding, such as
    /// `Error::ValueTooLarge`. `buf` may then hold part of the document.
    pub(crate) fn finish(mut self, value: NodeId) -> Result<()> {
        if let Some(err) = self.deferred.take() {
            return Err(err);
        }
        let root = value.0;
        let tape = &self.tape;
        let is_container = matches!(tape.nodes[root], Node::Array { .. } | Node::Object { .. });
        let size = node_size(&tape.nodes, &tape.containers, root);
        let too_large = match tape.nodes[root] {
            Node::Array { info, .. } | Node::Object { info, .. } => tape.containers[info].too_large,
            _ => size > JENTRY_OFF_LEN_MASK as usize,
        };
        if too_large {
            return Err(Error::ValueTooLarge);
        }
        // `Emitter::scalar` writes all `SMALL_NUMBER_LEN` bytes of a number
        // before dropping those it does not use.
        let header_len = if is_container { 0 } else { 8 };
        self.buf.reserve(header_len + size + SMALL_NUMBER_LEN);

        let mut out = Emitter {
            tape,
            input: self.input,
            buf: self.buf,
        };
        let start = out.buf.len();
        if !is_container {
            // A scalar at the top is a scalar container of one `JEntry`.
            out.write_u32(SCALAR_CONTAINER_TAG);
            out.write_u32(0);
        }
        let (jentry, _) = out.child(root);
        if !is_container {
            write_u32_at(out.buf, start + 4, jentry);
        }
        Ok(())
    }

    fn push(&mut self, node: Node) -> NodeId {
        self.tape.nodes.push(node);
        NodeId(self.tape.nodes.len() - 1)
    }

    /// The size of the JSONB encoding of the value at `node`.
    fn size(&self, node: usize) -> usize {
        node_size(&self.tape.nodes, &self.tape.containers, node)
    }

    fn child_too_large(&self, node: usize, size: usize) -> bool {
        too_large_child(&self.tape.nodes, &self.tape.containers, node, size)
    }
}

/// Whether the value at `node`, of `size` bytes, cannot be encoded as a
/// member of a container: its `JEntry` length or a value in it does not fit.
fn too_large_child(nodes: &[Node], containers: &[Container], node: usize, size: usize) -> bool {
    size > JENTRY_OFF_LEN_MASK as usize
        || match nodes[node] {
            Node::Array { info, .. } | Node::Object { info, .. } => containers[info].too_large,
            _ => false,
        }
}

/// The first 8 bytes of `key`, padded with zeros, as a big-endian `u64`, so
/// that comparing prefixes orders keys as comparing their bytes does.
///
/// Keys are mostly a few bytes long, and a copy of a variable length calls
/// `memcpy`, so short keys are read in fixed-size pieces instead: two
/// overlapping 4-byte words, or the first, middle and last of up to 3 bytes.
#[inline]
fn key_prefix(key: &[u8]) -> u64 {
    let len = key.len();
    if let Some(head) = key.first_chunk::<8>() {
        u64::from_be_bytes(*head)
    } else if let (Some(head), Some(tail)) = (key.first_chunk::<4>(), key.last_chunk::<4>()) {
        // `tail` starts at `len - 4`, and so ends at byte `len - 1`.
        let head = u64::from(u32::from_be_bytes(*head)) << 32;
        let tail = u64::from(u32::from_be_bytes(*tail)) << (8 * (8 - len));
        head | tail
    } else if len > 0 {
        let byte = |i: usize| u64::from(key[i]) << (8 * (7 - i));
        byte(0) | byte(len / 2) | byte(len - 1)
    } else {
        0
    }
}

fn saturate(len: usize) -> u32 {
    u32::try_from(len).unwrap_or(u32::MAX)
}

fn node_size(nodes: &[Node], containers: &[Container], node: usize) -> usize {
    match nodes[node] {
        Node::Null | Node::True | Node::False => 0,
        Node::InlineNumber { len, .. } => len as usize,
        Node::Number { len, .. } | Node::Str { len, .. } | Node::ScalarStr { len, .. } => {
            len as usize
        }
        Node::Array { info, .. } | Node::Object { info, .. } => containers[info].size,
    }
}

fn text_bytes<'s>(input: &'s [u8], scalars: &'s [u8], text: TapeText) -> &'s [u8] {
    match text {
        TapeText::Input { start, len } => &input[start..start + len],
        TapeText::Scalars { start, len } => &scalars[start..start + len],
    }
}

/// Writes the recorded values as JSONB.
struct Emitter<'t> {
    tape: &'t Tape,
    input: &'t [u8],
    buf: &'t mut Vec<u8>,
}

/// The `JEntry` of a value with the type `tag` and a payload of `len` bytes,
/// which `JsonbTextWriter::finish` has checked to fit.
fn jentry(tag: u32, len: usize) -> u32 {
    tag | len as u32
}

impl Emitter<'_> {
    /// Writes an array: its header, then the `JEntry` of each element into
    /// its slot as the element is written after them.
    fn array(&mut self, node: usize, len: usize) {
        self.write_u32(ARRAY_CONTAINER_TAG | len as u32);
        let mut slot = self.buf.len();
        self.buf.resize(slot + 4 * len, 0);
        let mut child = node + 1;
        for _ in 0..len {
            let (jentry, next) = self.member(child);
            write_u32_at(self.buf, slot, jentry);
            slot += 4;
            child = next;
        }
    }

    /// Writes an object: its header, the `JEntry`s of its keys, the keys,
    /// and then the `JEntry` of each value into its slot as the value is
    /// written after them.
    fn object(&mut self, len: usize, info: usize) {
        let tape = self.tape;
        self.write_u32(OBJECT_CONTAINER_TAG | len as u32);
        let start = tape.containers[info].member_start;
        let members = &tape.members[start..start + len];
        let mut slot = self.buf.len();
        self.buf.resize(slot + 8 * len, 0);
        for &(key, _) in members {
            write_u32_at(self.buf, slot, jentry(STRING_TAG, key.len()));
            slot += 4;
        }
        for &(key, _) in members {
            let bytes = text_bytes(self.input, &tape.scalars, key);
            self.put(bytes);
        }
        for &(_, value) in members {
            let (jentry, _) = self.member(value);
            write_u32_at(self.buf, slot, jentry);
            slot += 4;
        }
    }

    /// Writes the value at `node`, and returns its `JEntry` and the index on
    /// the tape after it and its nested values.
    ///
    /// A scalar is written in place; only a container calls [`Self::child`],
    /// which cannot be inlined into itself. Most values are scalars, so this
    /// saves a call for each of them.
    #[inline(always)]
    fn member(&mut self, node: usize) -> (u32, usize) {
        match self.scalar(node) {
            Some(jentry) => (jentry, node + 1),
            None => self.child(node),
        }
    }

    /// Writes the value at `node`, and returns its `JEntry` and the index on
    /// the tape after it and its nested values.
    fn child(&mut self, node: usize) -> (u32, usize) {
        let tape = self.tape;
        match tape.nodes[node] {
            Node::Array { len, info } => {
                let container = tape.containers[info];
                self.array(node, len as usize);
                (jentry(CONTAINER_TAG, container.size), container.end)
            }
            Node::Object { len, info } => {
                let container = tape.containers[info];
                self.object(len as usize, info);
                (jentry(CONTAINER_TAG, container.size), container.end)
            }
            _ => {
                let jentry = self.scalar(node).expect("a scalar node");
                (jentry, node + 1)
            }
        }
    }

    /// Writes the scalar at `node` and returns its `JEntry`, or returns
    /// `None` for an array or object.
    #[inline(always)]
    fn scalar(&mut self, node: usize) -> Option<u32> {
        let tape = self.tape;
        let jentry = match tape.nodes[node] {
            Node::Null => NULL_TAG,
            Node::True => TRUE_TAG,
            Node::False => FALSE_TAG,
            Node::InlineNumber { len, bytes } => {
                // A copy of a fixed size, cheaper than one of `len` bytes.
                let end = self.buf.len() + len as usize;
                self.buf.extend_from_slice(&bytes);
                self.buf.truncate(end);
                jentry(NUMBER_TAG, len as usize)
            }
            Node::Number { len, start } => {
                let len = len as usize;
                self.put(&tape.scalars[start..start + len]);
                jentry(NUMBER_TAG, len)
            }
            Node::Str { len, start } => {
                let len = len as usize;
                self.put(&self.input[start..start + len]);
                jentry(STRING_TAG, len)
            }
            Node::ScalarStr { len, start } => {
                let len = len as usize;
                self.put(&tape.scalars[start..start + len]);
                jentry(STRING_TAG, len)
            }
            Node::Array { .. } | Node::Object { .. } => return None,
        };
        Some(jentry)
    }

    /// Appends `bytes`. Keys and strings are mostly a few bytes long, and a
    /// copy of a variable length calls `memcpy`; up to 16 bytes are copied
    /// instead as at most two fixed-size pieces, which overlap when the
    /// length is between their sizes, and which the compiler writes inline.
    #[inline(always)]
    fn put(&mut self, bytes: &[u8]) {
        let start = self.buf.len();
        let len = bytes.len();
        if let (Some(head), Some(tail)) = (bytes.first_chunk::<8>(), bytes.last_chunk::<8>()) {
            if len > 16 {
                self.buf.extend_from_slice(bytes);
                return;
            }
            self.buf.extend_from_slice(head);
            self.buf.truncate(start + len - 8);
            self.buf.extend_from_slice(tail);
        } else if let (Some(head), Some(tail)) = (bytes.first_chunk::<4>(), bytes.last_chunk::<4>())
        {
            self.buf.extend_from_slice(head);
            self.buf.truncate(start + len - 4);
            self.buf.extend_from_slice(tail);
        } else {
            for &byte in bytes {
                self.buf.push(byte);
            }
        }
    }

    fn write_u32(&mut self, value: u32) {
        self.buf.extend_from_slice(&value.to_be_bytes());
    }
}

fn write_u32_at(buf: &mut [u8], at: usize, value: u32) {
    buf[at..at + 4].copy_from_slice(&value.to_be_bytes());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn key_prefixes_are_the_first_eight_bytes() {
        // Distinct bytes, so a byte read from the wrong place shows.
        let bytes: Vec<u8> = (1..=20).map(|i| i * 11).collect();
        for len in 0..=bytes.len() {
            let key = &bytes[..len];
            let mut expected = [0; 8];
            let n = len.min(8);
            expected[..n].copy_from_slice(&key[..n]);
            assert_eq!(key_prefix(key), u64::from_be_bytes(expected), "{len}");
        }
    }
}
