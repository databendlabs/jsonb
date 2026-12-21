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

use std::borrow::Cow;

use jsonb::jsonpath::parse_json_path;
use jsonb::jsonpath::Path;
use jsonb::jsonpath::Selector;
use jsonb::keypath::KeyPath;
use jsonb::Error;
use jsonb::OwnedJsonb;
use jsonb::RawJsonb;

/// Checks that `append` adds the bytes of `expected` after existing bytes,
/// and leaves them unchanged when nothing is found or the lookup fails.
fn assert_appends(
    expected: Result<Option<OwnedJsonb>, Error>,
    append: impl FnOnce(&mut Vec<u8>) -> Result<bool, Error>,
    what: &str,
) {
    let mut out = b"prefix".to_vec();
    let result = append(&mut out);
    match expected {
        Ok(Some(value)) => {
            assert_eq!(result, Ok(true), "{what}");
            assert_eq!(&out[..6], b"prefix", "{what}");
            assert_eq!(&out[6..], value.as_ref(), "{what}");
        }
        Ok(None) => {
            assert_eq!(result, Ok(false), "{what}");
            assert_eq!(out, b"prefix", "{what}");
        }
        Err(err) => {
            assert_eq!(result, Err(err), "{what}");
            assert_eq!(out, b"prefix", "{what}");
        }
    }
}

fn docs() -> Vec<Vec<u8>> {
    let texts = [
        r#"{"a":{"b":[1,"x",{"c":null}],"s":"str","0":false},"n":-1.5,"t":true,"A":2,"e":{}}"#,
        r#"[1,{"a":2},[3]]"#,
        r#""scalar""#,
        "{}",
        "[]",
    ];
    let mut docs: Vec<Vec<u8>> = texts
        .iter()
        .map(|text| jsonb::parse_owned_jsonb(text.as_bytes()).unwrap().to_vec())
        .collect();
    // An object whose only key is a number, which no encoder writes.
    let words = [0x4000_0001_u32, 0x2000_0001, 0x0000_0000];
    let mut malformed: Vec<u8> = words.iter().flat_map(|word| word.to_be_bytes()).collect();
    malformed.push(0);
    docs.push(malformed);
    docs
}

fn name(name: &str) -> KeyPath<'_> {
    KeyPath::Name(Cow::Borrowed(name))
}

#[test]
fn lookups_append_the_bytes_of_the_returned_value() {
    let keypaths = [
        vec![],
        vec![name("a"), name("b"), KeyPath::Index(-1)],
        vec![name("a"), name("b"), KeyPath::Index(3)],
        // An index into an object looks up the key spelled as the number.
        vec![name("a"), KeyPath::Index(0)],
        vec![name("a"), name("s")],
        vec![KeyPath::Index(1), name("a")],
        vec![name("n"), name("x")],
    ];
    for doc in docs() {
        let raw = RawJsonb::new(&doc);
        for index in [0, 2, 5] {
            assert_appends(
                raw.get_by_index(index),
                |out| raw.get_by_index_to(index, out),
                &format!("{doc:x?} [{index}]"),
            );
        }
        for (key, ignore_case) in [
            ("a", false),
            ("t", false),
            ("T", false),
            ("T", true),
            ("x", true),
        ] {
            assert_appends(
                raw.get_by_name(key, ignore_case),
                |out| raw.get_by_name_to(key, ignore_case, out),
                &format!("{doc:x?} {key} {ignore_case}"),
            );
        }
        for keypath in &keypaths {
            assert_appends(
                raw.get_by_keypath(keypath.iter()),
                |out| raw.get_by_keypath_to(keypath.iter(), out),
                &format!("{doc:x?} {keypath:?}"),
            );
        }
    }
}

#[test]
fn field_paths_select_what_the_selector_selects() {
    let field_paths = [
        "$",
        "$.a",
        "$.a.b",
        "$.a.s",
        "$.a.missing",
        "$.n.x",
        "$.a.b.c",
        r#"$["a"]["s"]"#,
        "$:a:s",
        "a.s",
    ];
    let other_paths = ["$.a.b[*]", "$.a.b[2].c", "$.*", "$.a.b[0 to last]"];
    for text in field_paths.iter().chain(&other_paths) {
        let path = parse_json_path(text.as_bytes()).unwrap();
        let is_field_chain = path.paths.iter().all(|p| {
            matches!(
                p,
                Path::Root | Path::DotField(_) | Path::ColonField(_) | Path::ObjectField(_)
            )
        });
        assert_eq!(is_field_chain, field_paths.contains(text), "{text}");
        for doc in docs() {
            let raw = RawJsonb::new(&doc);
            let what = format!("{doc:x?} {text}");
            let bytes =
                |value: Result<Option<OwnedJsonb>, Error>| value.map(|v| v.map(|v| v.to_vec()));

            let expected = Selector::new(raw).select_value(&path);
            assert_eq!(
                bytes(raw.select_value_by_path(&path)),
                bytes(expected.clone()),
                "{what}"
            );
            assert_appends(
                expected,
                |out| raw.select_value_by_path_to(&path, out),
                &what,
            );

            let first = Selector::new(raw).select_first(&path);
            assert_eq!(
                bytes(raw.select_first_by_path(&path)),
                bytes(first),
                "{what}"
            );
        }
    }
}

/// The bytes of a container: a header word, then `JEntry` words, then payload.
fn container(words: &[u32], payload: &[u8]) -> Vec<u8> {
    let mut data: Vec<u8> = words.iter().flat_map(|word| word.to_be_bytes()).collect();
    data.extend_from_slice(payload);
    data
}

/// `levels` arrays nested in each other.
fn nested_arrays(levels: usize) -> Vec<u8> {
    let mut data = container(&[0x8000_0000], &[]);
    for _ in 1..levels {
        data = container(&[0x8000_0001, 0x5000_0000 | data.len() as u32], &data);
    }
    data
}

fn member_docs() -> Vec<Vec<u8>> {
    let texts = [
        r#"[[1,[2]],{"a":[]},"s",1.5,-7,null,true,false,123456789012345678901234567890,"","é"]"#,
        r#"{"z":{"y":1},"a":[null],"m":"s","":0,"é":false}"#,
        r#"[{}]"#,
        r#"{"a":{}}"#,
        "null",
        "1",
    ];
    let mut docs = docs();
    // The malformed object, which the other members tests cover.
    docs.pop();
    docs.extend(
        texts
            .iter()
            .map(|text| jsonb::parse_owned_jsonb(text.as_bytes()).unwrap().to_vec()),
    );
    docs
}

/// Runs `array_values_to` after a prefix, returning its result, the appended
/// bytes and the ends of `out` passed to the callback.
fn array_values_to(raw: RawJsonb<'_>) -> (Result<Option<usize>, Error>, Vec<u8>, Vec<usize>) {
    let mut out = b"prefix".to_vec();
    let mut ends = Vec::new();
    let result = raw.array_values_to(&mut out, |end| ends.push(end));
    (result, out, ends)
}

/// Like `array_values_to`, for `object_each_to`, with the key of each end.
type EachTo = (Result<Option<usize>, Error>, Vec<u8>, Vec<(String, usize)>);
fn object_each_to(raw: RawJsonb<'_>) -> EachTo {
    let mut out = b"prefix".to_vec();
    let mut ends = Vec::new();
    let result = raw.object_each_to(&mut out, |key, end| ends.push((key.to_string(), end)));
    (result, out, ends)
}

/// The values between consecutive ends, after the 6-byte prefix.
fn split(out: &[u8], ends: impl Iterator<Item = usize>) -> Vec<&[u8]> {
    let mut start = 6;
    ends.map(|end| {
        let value = &out[start..end];
        start = end;
        value
    })
    .collect()
}

#[test]
fn members_append_the_bytes_of_the_returned_values() {
    for doc in member_docs() {
        let raw = RawJsonb::new(&doc);
        let what = format!("{doc:x?}");

        let (result, out, ends) = array_values_to(raw);
        match raw.array_values() {
            Ok(Some(values)) => {
                assert_eq!(result, Ok(Some(values.len())), "{what}");
                assert_eq!(&out[..6], b"prefix", "{what}");
                assert_eq!(ends.last().copied().unwrap_or(6), out.len(), "{what}");
                let expected: Vec<&[u8]> = values.iter().map(|v| v.as_ref()).collect();
                assert_eq!(split(&out, ends.into_iter()), expected, "{what}");
            }
            Ok(None) => {
                assert_eq!(
                    (result, &out[..], ends),
                    (Ok(None), &b"prefix"[..], vec![]),
                    "{what}"
                );
            }
            Err(err) => {
                assert_eq!(
                    (result, &out[..], ends),
                    (Err(err), &b"prefix"[..], vec![]),
                    "{what}"
                );
            }
        }

        let (result, out, ends) = object_each_to(raw);
        match raw.object_each() {
            Ok(Some(entries)) => {
                assert_eq!(result, Ok(Some(entries.len())), "{what}");
                assert_eq!(&out[..6], b"prefix", "{what}");
                assert_eq!(ends.last().map_or(6, |(_, end)| *end), out.len(), "{what}");
                let keys: Vec<&str> = ends.iter().map(|(key, _)| key.as_str()).collect();
                let values = split(&out, ends.iter().map(|(_, end)| *end));
                let expected_keys: Vec<&str> = entries.iter().map(|(k, _)| k.as_str()).collect();
                let expected: Vec<&[u8]> = entries.iter().map(|(_, v)| v.as_ref()).collect();
                assert_eq!((keys, values), (expected_keys, expected), "{what}");
            }
            Ok(None) => {
                assert_eq!(
                    (result, &out[..], ends),
                    (Ok(None), &b"prefix"[..], vec![]),
                    "{what}"
                );
            }
            Err(err) => {
                assert_eq!(
                    (result, &out[..], ends),
                    (Err(err), &b"prefix"[..], vec![]),
                    "{what}"
                );
            }
        }
    }
}

#[test]
fn members_are_checked_before_any_is_appended() {
    // In each document the first member is valid, so it would be appended if
    // members were checked one at a time.
    let null = 0x0000_0000;
    let object = |keys: &[u8], value: u32, payload: &[u8]| {
        let mut data = keys.to_vec();
        data.extend_from_slice(payload);
        container(&[0x4000_0002, 0x1000_0001, 0x1000_0001, null, value], &data)
    };
    let bad_number = container(&[0x8000_0001, 0x2000_0001], &[0xFF]);
    let cases = [
        (
            "bad string",
            container(&[0x8000_0002, null, 0x1000_0001], &[0xFF]),
        ),
        (
            "bad container",
            container(&[0x8000_0002, null, 0x5000_0004], &[0xFF; 4]),
        ),
        (
            "bad number",
            container(&[0x8000_0002, null, 0x2000_0001], &[0xFF]),
        ),
        // A date is 4 bytes after its type byte.
        (
            "bad date",
            container(&[0x8000_0002, null, 0x6000_0002], &[0x10, 0x01]),
        ),
        (
            "nested bad number",
            container(&[0x8000_0002, null, 0x5000_0009], &bad_number),
        ),
        ("bad key", object(&[b'a', 0xFF], null, &[])),
        ("bad value", object(b"ab", 0x5000_0004, &[0xFF; 4])),
        ("unsorted keys", object(b"ba", null, &[])),
        ("duplicate keys", object(b"aa", null, &[])),
        ("number key", docs().pop().unwrap()),
        (
            "bad scalar",
            container(&[0x2000_0000, 0x2000_0001], &[0xFF]),
        ),
    ];
    // The allocating versions copy members they do not decode unchecked.
    assert!(RawJsonb::new(&cases[1].1).array_values().is_ok());
    assert!(RawJsonb::new(&cases[2].1).array_values().is_ok());
    assert!(RawJsonb::new(&cases[6].1).object_each().is_ok());
    assert!(RawJsonb::new(&cases[7].1).object_each().is_ok());

    // The whole input is checked, whatever its type.
    for (what, doc) in &cases {
        let (result, out, ends) = array_values_to(RawJsonb::new(doc));
        assert!(result.is_err(), "array_values_to: {what}");
        assert_eq!((&out[..], ends), (&b"prefix"[..], vec![]), "{what}");
        let (result, out, ends) = object_each_to(RawJsonb::new(doc));
        assert!(result.is_err(), "object_each_to: {what}");
        assert_eq!((&out[..], ends), (&b"prefix"[..], vec![]), "{what}");
    }
}

#[test]
fn members_share_the_nesting_limit_of_raw() {
    for (levels, ok) in [(512, true), (513, false)] {
        let doc = nested_arrays(levels);
        let raw = RawJsonb::new(&doc);
        let embedded = jsonb::write_jsonb_to(&mut Vec::new(), |w| w.raw(raw));
        assert_eq!(embedded.is_ok(), ok, "raw() with {levels} levels");
        let (result, out, ends) = array_values_to(raw);
        if ok {
            assert_eq!(result, Ok(Some(1)), "{levels} levels");
        } else {
            assert_eq!(
                result,
                Err(Error::RecursionLimitExceeded),
                "{levels} levels"
            );
            assert_eq!(
                (&out[..], ends),
                (&b"prefix"[..], vec![]),
                "{levels} levels"
            );
        }
    }
}

#[test]
fn members_under_a_scalar_header_are_copied() {
    // The number 1 under a scalar header of its own, which no encoder nests
    // in a container but the readers decode, in an array and an object.
    let one = container(&[0x2000_0000, 0x2000_0002], &[0x50, 1]);
    let entry = 0x5000_0000 | one.len() as u32;
    let array = container(&[0x8000_0001, entry], &one);
    let object = container(
        &[0x4000_0001, 0x1000_0001, entry],
        &[b"a", &one[..]].concat(),
    );

    let (result, out, ends) = array_values_to(RawJsonb::new(&array));
    assert_eq!(result, Ok(Some(1)));
    let values = split(&out, ends.into_iter());
    assert_eq!(values, [&one[..]]);
    assert_eq!(RawJsonb::new(values[0]).to_string(), "1");

    let (result, out, ends) = object_each_to(RawJsonb::new(&object));
    assert_eq!(result, Ok(Some(1)));
    assert_eq!(split(&out, ends.iter().map(|(_, end)| *end)), [&one[..]]);
    assert_eq!(ends[0].0, "a");

    // Its scalar is checked as any other.
    let bad = container(&[0x2000_0000, 0x2000_0001], &[0xFF]);
    let array = container(&[0x8000_0001, 0x5000_0000 | bad.len() as u32], &bad);
    let (result, out, ends) = array_values_to(RawJsonb::new(&array));
    assert!(result.is_err());
    assert_eq!((&out[..], ends), (&b"prefix"[..], vec![]));
}
