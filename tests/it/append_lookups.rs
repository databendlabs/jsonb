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
