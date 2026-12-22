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

//! `LeafSpan`: what a caller keeps of a leaf, and decodes later.

use jsonb::ArrayVisit;
use jsonb::LeafKind;
use jsonb::LeafSpan;
use jsonb::LeafValue;
use jsonb::Number;
use jsonb::OwnedJsonb;
use jsonb::RawJsonb;

use super::Leaves;
use super::Trie;
use super::ROOT;

/// The leaves of `doc`, in key order.
fn spans(doc: &[u8]) -> Vec<LeafSpan> {
    let mut trie = Trie::new();
    let mut visitor = Leaves {
        trie: &mut trie,
        arrays: ArrayVisit::Leaf,
        root: None,
        leaves: Vec::new(),
    };
    RawJsonb::new(doc).visit_leaves(ROOT, &mut visitor).unwrap();
    visitor.leaves.into_iter().map(|(_, span)| span).collect()
}

#[test]
#[cfg(target_pointer_width = "64")]
fn a_span_is_16_bytes() {
    assert_eq!(std::mem::size_of::<LeafSpan>(), 16);
}

#[test]
fn kinds_of_scalars() {
    let json = r#"{"a":null,"b":false,"c":true,"d":0,"e":7,"f":-7,"g":1.5e300,
        "i":"s","j":[],"k":{},"l":[1]}"#;
    let doc: OwnedJsonb = json.parse().unwrap();
    let kinds: Vec<LeafKind> = spans(doc.as_ref()).iter().map(LeafSpan::kind).collect();
    assert_eq!(
        kinds,
        [
            LeafKind::Null,
            LeafKind::False,
            LeafKind::True,
            LeafKind::UInt64,
            LeafKind::UInt64,
            LeafKind::Int64,
            LeafKind::Float64,
            LeafKind::String,
            LeafKind::Array,
            LeafKind::Object,
            LeafKind::Array,
        ]
    );
}

#[test]
fn a_span_moves_with_its_bytes() {
    let doc: OwnedJsonb = r#"{"a":"text","b":258,"c":null}"#.parse().unwrap();
    let doc = doc.as_ref();
    let leaves = spans(doc);

    // The rows of a column are one after another in a buffer.
    let mut buf = b"another row".to_vec();
    let base = buf.len();
    buf.extend_from_slice(doc);
    buf.extend_from_slice(b"and another");

    let [text, number, null] = leaves[..] else {
        panic!("{leaves:?}");
    };
    let text = text.rebase(base);
    assert_eq!(text.payload_offset(), base + leaves[0].payload_offset());
    assert!(matches!(text.value(&buf), Ok(LeafValue::String("text"))));
    let number = number.rebase(base).value(&buf).unwrap();
    assert!(matches!(number, LeafValue::Number(Number::UInt64(258))));
    assert!(matches!(null.rebase(base).value(&buf), Ok(LeafValue::Null)));
    assert!(null.payload_len() == 0 && leaves[0].payload_len() > 0);

    let mut out = Vec::new();
    text.write_jsonb_to(&buf, &mut out).unwrap();
    assert_eq!(RawJsonb::new(&out).to_string(), r#""text""#);
    assert_eq!(out.len(), text.jsonb_len());
}

#[test]
fn a_span_in_other_bytes_is_an_error_or_another_value() {
    let doc: OwnedJsonb = r#"{"a":"text","b":258,"c":[1,2]}"#.parse().unwrap();
    for span in spans(doc.as_ref()) {
        // Past the end of the buffer.
        let before = &doc.as_ref()[..span.payload_offset()];
        assert!(span.value(before).is_err() || span.payload_len() == 0);
        assert!(span
            .rebase(usize::MAX - span.payload_offset())
            .value(doc.as_ref())
            .is_err());
        let mut out = Vec::new();
        assert!(span
            .rebase(1 << 40)
            .write_jsonb_to(doc.as_ref(), &mut out)
            .is_err());
        assert!(out.is_empty());
        // Bytes that are not this value: decoding fails or gives another
        // value, and does not panic.
        let other = vec![0xff; doc.as_ref().len()];
        let _ = span.value(&other);
    }
}
