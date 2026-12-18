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

//! Shared checks for the jsonb fuzz targets.
//!
//! Every public API must handle arbitrary input without panicking, overflowing
//! the stack, or allocating memory out of proportion to the input. On top of
//! that, each check asserts invariants that hold by design, so a failing
//! assertion is a bug rather than a quirk of malformed input.

mod model;

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::sync::Once;
use std::sync::OnceLock;

use jsonb::jsonpath::parse_json_path;
use jsonb::keypath::parse_key_paths;
use jsonb::keypath::KeyPath;
use jsonb::keypath::OwnedKeyPaths;
use jsonb::*;
use serde::Deserialize;

/// Valid documents that path and binary-operation checks run against.
const DOCUMENTS: &[&str] = &[
    r#"{"a":{"b":[1,2,{"c":"d"}]},"e":3.25,"f":null,"g":[true,"x",[1,[2]]]}"#,
    r#"[1,"a",null,{"k":[true,2.5]},[[]],{"a":{"a":1}}]"#,
    r#""text""#,
    "-12",
];

fn documents() -> &'static [OwnedJsonb] {
    static PARSED: OnceLock<Vec<OwnedJsonb>> = OnceLock::new();
    PARSED.get_or_init(|| DOCUMENTS.iter().map(|text| text.parse().unwrap()).collect())
}

/// Types that drive most of serde's `Deserializer` entry points.
#[derive(Deserialize)]
#[allow(dead_code)]
struct Record {
    id: Option<u64>,
    name: String,
    tags: Vec<String>,
    pair: (bool, f64),
    kind: Kind,
    extra: BTreeMap<String, serde_json::Value>,
}

#[derive(Deserialize)]
#[allow(dead_code)]
enum Kind {
    Unit,
    Newtype(i32),
    Tuple(u8, char),
    Struct { x: i16 },
}

/// Calls every public read and transform API on one value, discarding the
/// results: arbitrary bytes may be rejected with any error, but never panic.
pub fn exercise_unary(raw: RawJsonb<'_>) {
    let keys = BTreeSet::from(["a", "k", ""]);
    let _ = (
        from_slice(raw.as_ref()),
        raw.to_value().map(|v| v.to_string()),
    );
    let _ = (raw.to_string(), raw.to_pretty_string());
    let _ = (serde_json::to_string(&raw), serde_json::to_value(raw));
    let _ = from_raw_jsonb::<serde_json::Value>(&raw);
    let _ = (from_raw_jsonb::<String>(&raw), from_raw_jsonb::<char>(&raw));
    let _ = (from_raw_jsonb::<i8>(&raw), from_raw_jsonb::<u64>(&raw));
    let _ = from_raw_jsonb::<f32>(&raw);
    let _ = from_raw_jsonb::<Vec<Option<bool>>>(&raw);
    let _ = from_raw_jsonb::<BTreeMap<String, String>>(&raw);
    let _ = (from_raw_jsonb::<Record>(&raw), from_raw_jsonb::<Kind>(&raw));
    let _ = jaq_json::Val::try_from(raw).map(|val| val.to_string());

    let _ = (raw.jsonb_item_type(), raw.type_of(), raw.is_null());
    let _ = (raw.is_string(), raw.as_null(), raw.as_bool(), raw.to_bool());
    let _ = (raw.as_str(), raw.to_str(), raw.as_i64(), raw.as_u64());
    let _ = (raw.as_f64(), raw.to_i64(), raw.to_u64(), raw.to_f64());
    let _ = raw.as_number().map(|n| n.map(|n| n.to_string()));
    let _ = raw.as_extension_value().map(|v| v.map(|v| v.to_string()));
    let _ = (
        raw.as_binary(),
        raw.as_date().map(|v| v.map(|v| v.to_string())),
    );
    let _ = raw.as_timestamp().map(|v| v.map(|v| v.to_string()));
    let _ = raw.as_timestamp_tz().map(|v| v.map(|v| v.to_string()));
    let _ = raw.as_timestamp_ntz().map(|v| v.map(|v| v.to_string()));
    let _ = raw.as_interval().map(|v| v.map(|v| v.to_string()));

    let _ = (raw.array_length(), raw.array_values(), raw.array_distinct());
    let _ = (raw.array_insert(0, &raw), raw.array_insert(-1, &raw));
    let _ = (raw.object_keys(), raw.object_each());
    let _ = (raw.object_delete(&keys), raw.object_pick(&keys));
    let _ = raw.object_insert("a", &raw, true);
    let _ = raw.object_insert("new", &raw, false);
    let _ = (raw.get_by_index(0), raw.get_by_index(usize::MAX));
    let _ = (raw.get_by_name("a", false), raw.get_by_name("A", true));
    let _ = (raw.delete_by_index(-1), raw.delete_by_index(i32::MIN));
    let _ = raw.delete_by_name("a");
    let _ = raw.exists_any_keys(["a", "k"].into_iter());
    let _ = raw.exists_all_keys(["a", "k"].into_iter());
    let _ = (raw.strip_nulls(), raw.convert_to_comparable());
    let _ = raw.traverse_check_string(|s| s.is_empty());
    let _ = raw.visit_scalar_key_paths(false, |_| Ok(()));
    let _ = raw.visit_scalar_key_values(true, |_, value| {
        let _ = value.to_string();
        Ok(())
    });
    exercise_binary(raw, raw);
}

/// Calls every two-value API on `left` and `right`, in both directions.
pub fn exercise_binary(left: RawJsonb<'_>, right: RawJsonb<'_>) {
    for (a, b) in [(left, right), (right, left)] {
        let _ = (a.partial_cmp(&b), a.cmp(&b), a.contains(&b));
        let _ = a.concat(&b).map(|o| o.to_string());
        let _ = (a.array_intersection(&b), a.array_except(&b));
        let _ = (a.array_overlap(&b), a.array_insert(1, &b));
        let _ = (
            a.object_insert("k", &b, true),
            a.object_insert("z", &b, false),
        );
        let _ = OwnedJsonb::build_array([a, b]).map(|o| o.to_string());
        let _ = OwnedJsonb::build_object([("a", a), ("b", b)]).map(|o| o.to_string());
    }
}

/// Fuzzes arbitrary bytes interpreted as JSONB.
///
/// A value that decodes must survive a round trip: re-encoding it and
/// decoding again yields an equal value, and that second encoding is stable.
pub fn check_raw_jsonb(data: &[u8]) {
    let raw = RawJsonb::new(data);
    exercise_unary(raw);
    for document in documents() {
        exercise_binary(raw, document.as_raw());
    }
    if let Ok(value) = raw.to_value() {
        let encoded = value.to_vec().expect("a decoded value re-encodes");
        let decoded = RawJsonb::new(&encoded)
            .to_value()
            .expect("re-encoded bytes decode");
        assert_eq!(value, decoded, "round trip changed the value");
        assert_eq!(encoded, decoded.to_vec().unwrap(), "encoding is not stable");
        check_canonical(RawJsonb::new(&encoded));
    }
}

/// Checks invariants of JSONB produced by this crate's own encoder.
fn check_canonical(raw: RawJsonb<'_>) {
    let value = raw.to_value().expect("canonical JSONB decodes");
    assert_eq!(
        from_slice(raw.as_ref()).unwrap(),
        value,
        "from_slice and to_value disagree"
    );
    assert_eq!(
        raw.partial_cmp(&raw),
        Some(Ordering::Equal),
        "a value must equal itself"
    );
    // With `arbitrary_precision`, `serde_json::Value` reads an object keyed
    // by its private number token as a number, from JSON text as well, so
    // such values are skipped.
    if !has_serde_json_token(&value) {
        let deserialized =
            from_raw_jsonb::<serde_json::Value>(&raw).expect("canonical JSONB deserializes");
        assert_eq!(
            deserialized,
            serde_json_model(&value),
            "from_raw_jsonb disagrees with to_value on {value}"
        );
    }
    check_functions(raw, &value);
}

/// The `serde_json::Value` that `from_raw_jsonb` reads for `value`: floats
/// and decimals as the nearest `f64`, and extension values as their text.
fn serde_json_model(value: &Value<'_>) -> serde_json::Value {
    use serde_json::Value as Json;
    let text = |v: ExtensionValue<'_>| Json::String(v.to_string());
    match value {
        Value::Null => Json::Null,
        Value::Bool(b) => Json::Bool(*b),
        Value::String(s) => Json::String(s.to_string()),
        Value::Number(Number::Int64(v)) => Json::from(*v),
        Value::Number(Number::UInt64(v)) => Json::from(*v),
        Value::Number(n) => {
            serde_json::Number::from_f64(n.as_f64()).map_or(Json::Null, Json::Number)
        }
        Value::Binary(v) => text(ExtensionValue::Binary(v)),
        Value::Date(v) => text(ExtensionValue::Date(v.clone())),
        Value::Timestamp(v) => text(ExtensionValue::Timestamp(v.clone())),
        Value::TimestampTz(v) => text(ExtensionValue::TimestampTz(v.clone())),
        Value::Interval(v) => text(ExtensionValue::Interval(v.clone())),
        Value::TimestampNtz(v) => text(ExtensionValue::TimestampNtz(v.clone())),
        Value::Array(items) => Json::Array(items.iter().map(serde_json_model).collect()),
        Value::Object(object) => Json::Object(
            object
                .iter()
                .map(|(key, v)| (key.clone(), serde_json_model(v)))
                .collect(),
        ),
    }
}

/// Returns whether `value` holds an object key reserved by serde_json.
fn has_serde_json_token(value: &Value<'_>) -> bool {
    match value {
        Value::Object(object) => object
            .iter()
            .any(|(key, v)| key.starts_with("$serde_json::private::") || has_serde_json_token(v)),
        Value::Array(items) => items.iter().any(has_serde_json_token),
        _ => false,
    }
}

/// Panics unless a function result matches its model. `None` stands for an
/// error, or for a missing value where the function returns an `Option`.
fn assert_model(got: Option<OwnedJsonb>, expect: Option<Value<'_>>, what: impl Fn() -> String) {
    let got = got.as_ref().map(decode);
    if got != expect {
        let show = |v: Option<&Value<'_>>| v.map_or("an error".to_string(), |v| v.to_string());
        panic!(
            "{}: got {}, expected {}",
            what(),
            show(got.as_ref()),
            show(expect.as_ref())
        );
    }
}

/// Names worth probing in `value`: its own keys or string elements, their
/// ASCII case variants, and names that are usually absent.
fn probe_names(value: &Value<'_>) -> Vec<String> {
    let mut names: BTreeSet<String> = match value {
        Value::Object(object) => object.keys().take(4).cloned().collect(),
        Value::Array(items) => {
            let strings = items.iter().filter_map(|item| item.as_str());
            strings.take(4).map(|s| s.to_string()).collect()
        }
        Value::String(s) => BTreeSet::from([s.to_string()]),
        _ => BTreeSet::new(),
    };
    let variants: Vec<String> = names
        .iter()
        .flat_map(|name| [name.to_ascii_uppercase(), name.to_ascii_lowercase()])
        .collect();
    names.extend(variants);
    names.extend(["", "a", "missing"].map(String::from));
    names.into_iter().collect()
}

/// Checks `RawJsonb` functions on valid JSONB against the models in
/// [`model`], with arguments taken from the value itself.
fn check_functions(raw: RawJsonb<'_>, value: &Value<'_>) {
    // Compares a result with its model; the message names the call.
    macro_rules! same {
        ($got:expr, $expect:expr) => {
            assert_model($got, $expect, || format!("{} on {value}", stringify!($got)))
        };
    }

    let names = probe_names(value);
    for name in &names {
        for flag in [false, true] {
            same!(
                raw.get_by_name(name, flag).unwrap(),
                model::get_by_name(value, name, flag)
            );
            let expect = model::object_insert(value, name, value, flag);
            same!(raw.object_insert(name, &raw, flag).ok(), expect);
        }
        same!(
            raw.delete_by_name(name).ok(),
            model::delete_by_name(value, name)
        );
    }

    let (first, second) = (names[0].as_str(), names[1].as_str());
    for keys in [vec![], vec![first], vec![first, second, "missing"]] {
        let any = raw.exists_any_keys(keys.iter().copied()).unwrap();
        let all = raw.exists_all_keys(keys.iter().copied()).unwrap();
        let expect = (
            model::exists_any_keys(value, &keys),
            model::exists_all_keys(value, &keys),
        );
        assert_eq!(
            (any, all),
            expect,
            "exists_any/all_keys({keys:?}) on {value}"
        );
        let set: BTreeSet<&str> = keys.iter().copied().collect();
        same!(
            raw.object_delete(&set).ok(),
            model::object_delete(value, &set)
        );
        same!(raw.object_pick(&set).ok(), model::object_pick(value, &set));
    }

    let items = value.as_array();
    assert_eq!(
        raw.array_length().unwrap(),
        items.map(Vec::len),
        "array_length of {value}"
    );
    let len = items.map_or(0, Vec::len);
    for index in BTreeSet::from([0, 1, len.wrapping_sub(1), len, len + 1, usize::MAX]) {
        same!(
            raw.get_by_index(index).unwrap(),
            items.and_then(|items| items.get(index)).cloned()
        );
    }
    let len = i32::try_from(len).unwrap_or(i32::MAX);
    for index in BTreeSet::from([
        0,
        1,
        -1,
        -2,
        len - 1,
        len,
        -len,
        -len - 1,
        i32::MIN,
        i32::MAX,
    ]) {
        same!(
            raw.delete_by_index(index).ok(),
            model::delete_by_index(value, index)
        );
    }

    let values = raw.array_values().unwrap();
    let values: Option<Vec<Value<'_>>> = values.as_ref().map(|v| v.iter().map(decode).collect());
    assert_eq!(values.as_ref(), items, "array_values of {value}");
    let each = raw.object_each().unwrap();
    let each: Option<Vec<(&str, Value<'_>)>> = each
        .as_ref()
        .map(|each| each.iter().map(|(k, v)| (k.as_str(), decode(v))).collect());
    let object = value.as_object();
    let expect = object.map(|o| o.iter().map(|(k, v)| (k.as_str(), v.clone())).collect());
    assert_eq!(each, expect, "object_each of {value}");
    same!(raw.object_keys().unwrap(), model::object_keys(value));
    same!(raw.strip_nulls().ok(), Some(model::strip_nulls(value)));
    let contains = raw.contains(&raw).unwrap();
    assert_eq!(
        contains,
        model::contains(value, value),
        "contains(self, self) of {value}"
    );

    // Extraction collects exactly what the visitor sees.
    for ignore_array in [false, true] {
        let extracted = raw.extract_scalar_key_values(ignore_array).unwrap();
        let extracted: Vec<(Vec<KeyPath<'_>>, Value<'_>)> = extracted
            .into_iter()
            .map(|(paths, value)| (paths.paths, value))
            .collect();
        let mut visited = Vec::new();
        raw.visit_scalar_key_values(ignore_array, |paths, value| {
            visited.push((paths.to_vec(), value));
            Ok(())
        })
        .unwrap();
        assert_eq!(extracted, visited, "extract_scalar_key_values of {value}");
    }
}

/// Decodes JSONB produced by a function under test.
fn decode(owned: &OwnedJsonb) -> Value<'_> {
    owned.as_raw().to_value().expect("function results decode")
}

/// Writes into a buffer that already holds bytes, and returns what was
/// appended. Writers must append, and a failed write must append nothing.
fn appended(write: impl FnOnce(&mut Vec<u8>) -> Result<(), Error>) -> Result<Vec<u8>, Error> {
    const PREFIX: &[u8] = b"prefix";
    let mut buf = PREFIX.to_vec();
    let result = write(&mut buf);
    assert_eq!(
        &buf[..PREFIX.len()],
        PREFIX,
        "a writer changed existing bytes"
    );
    let written = buf.split_off(PREFIX.len());
    assert!(
        result.is_ok() || written.is_empty(),
        "a failed write left output behind"
    );
    result.map(|()| written)
}

/// The JSON text parsers of one syntax mode: to JSONB, to JSONB in a given
/// buffer, and to a `Value`.
type ParseMode = (
    fn(&[u8]) -> Result<OwnedJsonb, Error>,
    fn(&[u8], &mut Vec<u8>) -> Result<(), Error>,
    fn(&[u8]) -> Result<Value<'_>, Error>,
);

/// Fuzzes arbitrary bytes interpreted as JSON text.
///
/// All encoders must agree byte for byte, `Value` and `RawJsonb` must format
/// the same JSON, and that text must parse back to an equal value. Standard
/// mode must also accept what `serde_json` accepts.
pub fn check_json_text(data: &[u8]) {
    check_against_serde_json(data);
    for options in [ParseOptions::new(), standard()] {
        check_reject_out_of_range_numbers(options, data);
        check_allow_duplicate_keys(options, data);
    }
    let modes: [ParseMode; 4] = [
        (parse_owned_jsonb, parse_owned_jsonb_with_buf, parse_value),
        (
            |data| standard().parse_owned_jsonb(data),
            |data, buf| standard().parse_owned_jsonb_with_buf(data, buf),
            |data: &[u8]| standard().parse_value(data),
        ),
        (
            |data| checked(ParseOptions::new()).parse_owned_jsonb(data),
            |data, buf| checked(ParseOptions::new()).parse_owned_jsonb_with_buf(data, buf),
            |data: &[u8]| checked(ParseOptions::new()).parse_value(data),
        ),
        (
            |data| checked(standard()).parse_owned_jsonb(data),
            |data, buf| checked(standard()).parse_owned_jsonb_with_buf(data, buf),
            |data: &[u8]| checked(standard()).parse_value(data),
        ),
    ];
    for (parse_owned, parse_owned_with_buf, parse) in modes {
        let owned = parse_owned(data);
        let with_buf = appended(|buf| parse_owned_with_buf(data, buf));
        let value = parse(data);
        let (owned, value) = match (owned, value) {
            (Ok(owned), Ok(value)) => (owned, value),
            (Err(_), Err(_)) => {
                assert!(
                    with_buf.is_err(),
                    "only the _with_buf parser accepts the input"
                );
                continue;
            }
            (owned, value) => panic!("parsers disagree: {owned:?} vs {value:?}"),
        };
        let encoded = value.to_vec().expect("a parsed value encodes");
        assert_eq!(
            owned.as_ref(),
            encoded,
            "parse_owned_jsonb and to_vec disagree"
        );
        let with_buf = with_buf.expect("only the _with_buf parser rejects the input");
        assert_eq!(with_buf, encoded, "the _with_buf parser disagrees");
        assert_eq!(
            appended(|buf| value.write_to_vec(buf)).unwrap(),
            encoded,
            "write_to_vec disagrees"
        );

        let raw = owned.as_raw();
        check_canonical(raw);
        exercise_unary(raw);

        // `Value` writes the same JSON as `RawJsonb`. `IgnoredAny` checks the
        // syntax only: a `serde_json::Value` would misread objects keyed by
        // serde_json's private number marker.
        let text = raw.to_string();
        assert_eq!(
            value.to_string(),
            text,
            "Value and RawJsonb format differently"
        );
        if let Err(err) = serde_json::from_str::<serde::de::IgnoredAny>(&text) {
            panic!("formatted text {text:?} is not JSON: {err}");
        }

        // Reparsing keeps the value. The text may change once, e.g. `-0.0` as
        // a float reparses as the decimal `0.0`, but is stable after that. JSON
        // has no NaN or infinity, which format as `null`, so only stability
        // holds for them.
        let reparse = |text: &str| {
            parse_owned_jsonb(text.as_bytes())
                .unwrap_or_else(|err| panic!("formatted text {text:?} does not parse: {err}"))
        };
        let reparsed = reparse(&text);
        if !has_non_finite_float(&value) {
            let order = reparsed.as_raw().partial_cmp(&raw);
            assert_eq!(
                order,
                Some(Ordering::Equal),
                "reparsing {text:?} changed the value"
            );
        }
        let stable = reparsed.to_string();
        assert_eq!(
            reparse(&stable).to_string(),
            stable,
            "formatting is not stable"
        );
    }
}

/// Checks that standard mode accepts what `serde_json` accepts, with the same
/// meaning.
///
/// Only this direction holds: standard mode knowingly accepts raw control
/// characters and lone surrogates that `serde_json` rejects. It rejects
/// duplicate object keys by default; with `allow_duplicate_keys`, it keeps the
/// last value of each key as `serde_json` does.
fn check_against_serde_json(data: &[u8]) {
    // With `arbitrary_precision`, serde_json reads an object keyed by this
    // marker as a number, so its `Value` is not a faithful reference.
    const SERDE_NUMBER_KEY: &[u8] = b"$serde_json::private::Number";
    if data
        .windows(SERDE_NUMBER_KEY.len())
        .any(|w| w == SERDE_NUMBER_KEY)
    {
        return;
    }
    let Ok(expect) = serde_json::from_slice::<serde_json::Value>(data) else {
        return;
    };
    match standard().parse_value(data) {
        Ok(got) => assert!(
            same_as_serde_json(&got, &expect),
            "standard mode parses {got}, serde_json parses {expect}"
        ),
        Err(err) if err.to_string().starts_with("duplicate object attribute") => {}
        Err(err) => panic!("standard mode rejects JSON that serde_json accepts: {err}"),
    }
    match standard().allow_duplicate_keys(true).parse_value(data) {
        Ok(got) => assert!(
            same_as_serde_json(&got, &expect),
            "with duplicate keys, standard mode parses {got}, serde_json parses {expect}"
        ),
        Err(err) => {
            panic!("with duplicate keys, standard mode rejects JSON that serde_json accepts: {err}")
        }
    }
}

/// Checks that allowing duplicate keys only accepts input that fails with a
/// duplicate key otherwise, and keeps everything else the same.
fn check_allow_duplicate_keys(options: ParseOptions, data: &[u8]) {
    let allowed = options.allow_duplicate_keys(true).parse_value(data);
    let is_duplicate = |err: &Error| err.to_string().starts_with("duplicate object attribute");
    match (options.parse_value(data), &allowed) {
        (Ok(a), Ok(b)) => assert_eq!(&a, b, "allowing duplicate keys changed a value"),
        (Ok(_), Err(err)) => panic!("allowing duplicate keys rejects more: {err}"),
        (Err(err), _) if is_duplicate(&err) => {}
        (Err(a), Err(b)) => assert_eq!(a.to_string(), b.to_string(), "errors differ"),
        (Err(err), Ok(_)) => panic!("allowing duplicate keys accepts input failing with {err}"),
    }
    if let Err(err) = &allowed {
        assert!(!is_duplicate(err), "duplicate keys are allowed, but {err}");
    }
}

/// Options for standard JSON syntax.
fn standard() -> ParseOptions {
    ParseOptions::new().standard_mode(true)
}

/// `options` with out-of-range numbers rejected.
fn checked(options: ParseOptions) -> ParseOptions {
    options.reject_out_of_range_numbers(true)
}

/// Checks that rejecting out-of-range numbers changes nothing but failing at
/// a number that would otherwise be stored as a different value: an integer
/// that no exact type holds, or a number beyond the `f64` range.
fn check_reject_out_of_range_numbers(options: ParseOptions, data: &[u8]) {
    let rounded = options.parse_value(data);
    let err = match (&rounded, &checked(options).parse_value(data)) {
        (Ok(a), Ok(b)) => {
            return assert_eq!(a, b, "rejecting out-of-range numbers changed a value")
        }
        (Err(a), Err(b)) if a.to_string() == b.to_string() => return,
        (Err(err), Ok(_)) => panic!("rejecting out-of-range numbers accepts more: {err}"),
        (_, Err(err)) => err.to_string(),
    };
    // The new error is earlier than the old one, or where parsing succeeded,
    // and at the end of a number.
    let pos = err
        .strip_prefix("invalid number, pos ")
        .and_then(|pos| pos.parse::<usize>().ok())
        .unwrap_or_else(|| {
            panic!("rejecting out-of-range numbers fails with {err}, otherwise {rounded:?}")
        });
    let before = &data[..pos];
    let start = before
        .iter()
        .rposition(|b| !(b.is_ascii_alphanumeric() || matches!(b, b'-' | b'+' | b'.')))
        .map_or(0, |i| i + 1);
    let token = &before[start..];
    // Parsed alone, the number becomes a float: infinity, or the rounded
    // value of an integer, written without fraction digits or exponent.
    let digits = token
        .strip_prefix(b"-")
        .or_else(|| token.strip_prefix(b"+"))
        .unwrap_or(token);
    let hex = digits.len() > 1 && digits[0] == b'0' && matches!(digits[1], b'x' | b'X');
    let integer = if hex {
        !digits.contains(&b'.')
    } else {
        !digits.iter().any(|b| matches!(b, b'e' | b'E'))
            && digits
                .split(|&b| b == b'.')
                .nth(1)
                .is_none_or(<[u8]>::is_empty)
    };
    let alone = options.parse_value(token);
    assert!(
        matches!(alone, Ok(Value::Number(Number::Float64(v))) if v.is_infinite() || integer),
        "rejected {:?}, which parses alone as {alone:?}",
        String::from_utf8_lossy(token)
    );
}

/// Compares a parsed `Value` with a `serde_json::Value` of the same text.
fn same_as_serde_json(got: &Value<'_>, expect: &serde_json::Value) -> bool {
    use serde_json::Value as Json;
    match (got, expect) {
        (Value::Null, Json::Null) => true,
        (Value::Bool(a), Json::Bool(b)) => a == b,
        (Value::String(a), Json::String(b)) => a == b,
        // Representations differ by design (decimals, overflow to infinity),
        // so compare with this crate's reading of the digits serde_json kept.
        (Value::Number(a), Json::Number(b)) => {
            matches!(standard().parse_value(b.to_string().as_bytes()), Ok(Value::Number(b)) if *a == b)
        }
        (Value::Array(a), Json::Array(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same_as_serde_json(a, b))
        }
        (Value::Object(a), Json::Object(b)) => {
            a.len() == b.len()
                && b.iter()
                    .all(|(k, b)| a.get(k).is_some_and(|a| same_as_serde_json(a, b)))
        }
        _ => false,
    }
}

/// Returns whether `value` contains NaN or an infinity.
fn has_non_finite_float(value: &Value<'_>) -> bool {
    match value {
        Value::Number(Number::Float64(v)) => !v.is_finite(),
        Value::Array(items) => items.iter().any(has_non_finite_float),
        Value::Object(object) => object.values().any(has_non_finite_float),
        _ => false,
    }
}

/// Checks that the two ways to parse JSON text agree: `parse_owned_jsonb_with_buf`
/// writes the bytes that encoding the `Value` of `parse_value` gives, which
/// decode, or both fail with the same error, at a position in the text, and
/// the buffer is left as it was. The first byte picks the options.
pub fn check_json_text_diff(data: &[u8]) {
    let Some((&bits, text)) = data.split_first() else {
        return;
    };
    let options = ParseOptions::new()
        .standard_mode(bits & 1 != 0)
        .reject_out_of_range_numbers(bits & 2 != 0)
        .allow_duplicate_keys(bits & 4 != 0);
    let prefix = [0xAA, 0xBB, 0xCC];

    let mut direct = prefix.to_vec();
    let direct_result = options.parse_owned_jsonb_with_buf(text, &mut direct);
    let expected = options.parse_value(text).and_then(|value| value.to_vec());
    match (&direct_result, &expected) {
        (Ok(()), Ok(expected)) => {
            let written = &direct[prefix.len()..];
            assert_eq!(written, expected);
            RawJsonb::new(written)
                .to_value()
                .expect("written JSONB must decode");
        }
        (Err(err), Err(expected)) => {
            assert_eq!(err, expected);
            assert_eq!(direct, prefix);
            if let Error::Syntax(_, pos) = err {
                assert!(*pos <= text.len() && (*pos > 0 || text.is_empty()));
            }
        }
        _ => panic!("{direct_result:?}, value {expected:?}"),
    }
}

/// Fuzzes arbitrary bytes interpreted as a JSONPath, key path, or canonical
/// key path.
///
/// Evaluating a path must not panic, and every path that parses must format to
/// text that parses back to the same path.
pub fn check_path(data: &[u8]) {
    let json_path = parse_json_path(data);
    let key_paths = parse_key_paths(data);
    for document in documents() {
        let raw = document.as_raw();
        if let Ok(path) = &json_path {
            let _ = (raw.select_by_path(path), raw.select_array_by_path(path));
            let _ = (
                raw.select_first_by_path(path),
                raw.select_value_by_path(path),
            );
            let _ = (raw.path_exists(path), raw.path_match(path));
        }
        if let Ok(key_paths) = &key_paths {
            let _ = raw.get_by_keypath(key_paths.paths.iter());
            let _ = raw.delete_by_keypath(key_paths.paths.iter());
        }
    }

    // Formatting checks run after evaluation, so that a formatting bug does
    // not keep the fuzzer from exploring evaluation.
    if let Ok(path) = json_path {
        let text = path.to_string();
        let reparsed = parse_json_path(text.as_bytes())
            .unwrap_or_else(|err| panic!("formatted path {text:?} does not parse: {err}"));
        assert_eq!(path, reparsed, "path changed after formatting as {text:?}");
    }
    if let Ok(key_paths) = key_paths {
        let text = key_paths.to_string();
        let reparsed = parse_key_paths(text.as_bytes())
            .unwrap_or_else(|err| panic!("formatted key path {text:?} does not parse: {err}"));
        assert_eq!(
            key_paths, reparsed,
            "key path changed after formatting as {text:?}"
        );

        // The canonical form used by virtual-column metadata round-trips. It
        // has no form for the empty path, which names no virtual column.
        let owned = key_paths.to_owned();
        if !owned.paths.is_empty() {
            let canonical = owned.to_canonical_path();
            let decoded = OwnedKeyPaths::from_canonical_path(&canonical).unwrap_or_else(|err| {
                panic!("canonical path {canonical:?} does not decode: {err}")
            });
            assert_eq!(
                decoded, owned,
                "canonical path {canonical:?} changed the key path"
            );
        }
    }
    if let Ok(Ok(decoded)) = std::str::from_utf8(data).map(OwnedKeyPaths::from_canonical_path) {
        let canonical = decoded.to_canonical_path();
        let again = OwnedKeyPaths::from_canonical_path(&canonical).ok();
        assert_eq!(
            again,
            Some(decoded),
            "re-encoding canonical path as {canonical:?} changed it"
        );
    }
}

/// Reads a `Number` of any variant from the front of `data`: a tag byte, a
/// scale byte for decimals, then the big-endian value.
fn read_number(data: &mut &[u8]) -> Option<Number> {
    fn take<const N: usize>(data: &mut &[u8]) -> Option<[u8; N]> {
        let (head, rest) = data.split_first_chunk::<N>()?;
        *data = rest;
        Some(*head)
    }
    let [tag] = take(data)?;
    Some(match tag % 6 {
        0 => Number::Int64(i64::from_be_bytes(take(data)?)),
        1 => Number::UInt64(u64::from_be_bytes(take(data)?)),
        2 => Number::Float64(f64::from_be_bytes(take(data)?)),
        tag => {
            let [scale] = take(data)?;
            match tag {
                3 => Number::Decimal64(Decimal64 {
                    scale,
                    value: i64::from_be_bytes(take(data)?),
                }),
                4 => Number::Decimal128(Decimal128 {
                    scale,
                    value: i128::from_be_bytes(take(data)?),
                }),
                _ => Number::Decimal256(Decimal256 {
                    scale,
                    value: ethnum::i256::from_be_bytes(take(data)?),
                }),
            }
        }
    })
}

/// The exact value of an integer `Number`, and whether its type is signed.
fn integer_value(number: &Number) -> Option<(i128, bool)> {
    match number {
        Number::Int64(v) => Some((i128::from(*v), true)),
        Number::UInt64(v) => Some((i128::from(*v), false)),
        _ => None,
    }
}

/// A `Number` arithmetic method, paired with the same operation on exact
/// integers.
type ArithmeticOp = (
    &'static str,
    fn(&Number, Number) -> Result<Number, Error>,
    fn(i128, i128) -> Option<i128>,
);

/// Fuzzes two `Number`s built from arbitrary bytes.
///
/// Arithmetic, conversion, and formatting must not panic. Integer `add`,
/// `sub`, `mul` and `rem` must never return a wrong value, and may fail only
/// when the exact result does not fit the result type; `div` divides as
/// `f64`. Comparison must be antisymmetric and the comparable encoding must
/// order the numbers the same way. Formatted numbers must parse
/// back to equal values. Encoding must accept exactly the decimals whose scale
/// and digits fit their precision.
pub fn check_number(mut data: &[u8]) {
    let (Some(a), Some(b)) = (read_number(&mut data), read_number(&mut data)) else {
        return;
    };
    check_number_unary(&a);
    check_number_unary(&b);

    let ops: [ArithmeticOp; 4] = [
        ("add", Number::add, i128::checked_add),
        ("sub", Number::sub, i128::checked_sub),
        ("mul", Number::mul, i128::checked_mul),
        ("rem", Number::rem, i128::checked_rem),
    ];
    for (x, y) in [(&a, &b), (&b, &a)] {
        check_div(x, y);
        for (name, op, exact) in ops {
            let result = op(x, y.clone());
            let _ = result.as_ref().map(Number::to_string);
            let (Some((xi, x_signed)), Some((yi, y_signed))) = (integer_value(x), integer_value(y))
            else {
                continue;
            };
            let expect = exact(xi, yi);
            match result {
                // A result is never silently wrong.
                Ok(got) => assert_eq!(
                    integer_value(&got).map(|(v, _)| v),
                    expect,
                    "{x:?} {name} {y:?} returned {got:?}"
                ),
                // An error means the exact result does not fit the result
                // type: `i64` for two `Int64`, `u64` for two `UInt64`, and
                // neither for mixed operands.
                Err(err) => {
                    let fits_i64 = |v: i128| i64::try_from(v).is_ok();
                    let fits_u64 = |v: i128| u64::try_from(v).is_ok();
                    let representable = expect.is_some_and(|v| match (x_signed, y_signed) {
                        (true, true) => fits_i64(v),
                        (false, false) => fits_u64(v),
                        _ => fits_i64(v) || fits_u64(v),
                    });
                    assert!(
                        !representable,
                        "{x:?} {name} {y:?} failed with {err:?}, expected {expect:?}"
                    );
                }
            }
        }
    }

    let order = a.cmp(&b);
    assert_eq!(
        order,
        b.cmp(&a).reverse(),
        "comparison is not antisymmetric: {a:?} vs {b:?}"
    );
    // Decimals beyond their precision do not encode.
    let comparable = |n: &Number| {
        let encoded = Value::Number(n.clone()).to_vec().ok()?;
        Some(RawJsonb::new(&encoded).convert_to_comparable())
    };
    if let (Some(a_encoded), Some(b_encoded)) = (comparable(&a), comparable(&b)) {
        assert_comparable_order(order, &a_encoded, &b_encoded, || format!("{a:?} vs {b:?}"));
    }
}

/// Checks `x.div(y)`, which divides the two values as `f64`: it fails only
/// for a zero divisor, and otherwise returns exactly that quotient.
fn check_div(x: &Number, y: &Number) {
    let result = x.div(y.clone());
    let divisor = y.as_f64();
    if divisor == 0.0 {
        assert!(result.is_err(), "{x:?} div {y:?} returned {result:?}");
        return;
    }
    let expect = x.as_f64() / divisor;
    match result {
        Ok(Number::Float64(got)) if got.to_bits() == expect.to_bits() => {}
        Ok(Number::Float64(got)) if got.is_nan() && expect.is_nan() => {}
        _ => panic!("{x:?} div {y:?} returned {result:?}, expected {expect:?}"),
    }
}

/// Panics unless the comparable encodings `a` and `b` of two valid values
/// order them as `order`, their exact comparison, does. An empty encoding
/// means the conversion failed, which valid values never do.
fn assert_comparable_order(order: Ordering, a: &[u8], b: &[u8], what: impl Fn() -> String) {
    assert!(
        !a.is_empty() && !b.is_empty(),
        "comparable encoding failed for {}",
        what()
    );
    assert_eq!(
        a.cmp(b),
        order,
        "comparable encoding orders {} differently",
        what()
    );
}

/// Checks that `n` encodes exactly when it is valid: always for integers and
/// floats, and for decimals when `DecimalXX::new` accepts its scale and value.
/// A decoded decimal keeps its width, scale and value; other numbers keep their
/// value, though e.g. `UInt64(0)` may decode as `Int64(0)`.
fn check_number_round_trip(n: &Number) {
    let valid = match n {
        Number::Decimal64(d) => Decimal64::new(d.scale, d.value).is_ok(),
        Number::Decimal128(d) => Decimal128::new(d.scale, d.value).is_ok(),
        Number::Decimal256(d) => Decimal256::new(d.scale, d.value).is_ok(),
        Number::Int64(_) | Number::UInt64(_) | Number::Float64(_) => true,
    };
    let encoded = match Value::Number(n.clone()).to_vec() {
        Ok(encoded) => encoded,
        Err(err) => {
            assert!(!valid, "{n:?} is valid but does not encode: {err:?}");
            return;
        }
    };
    assert!(valid, "{n:?} is beyond its precision but encodes");
    // `to_value`, unlike `from_slice`, does not fall back to parsing JSON text.
    match RawJsonb::new(&encoded).to_value() {
        Ok(Value::Number(decoded)) => match n {
            Number::Decimal64(_) | Number::Decimal128(_) | Number::Decimal256(_) => {
                assert_eq!(
                    format!("{decoded:?}"),
                    format!("{n:?}"),
                    "decimal changed in a round trip"
                );
            }
            _ => assert_eq!(
                decoded.cmp(n),
                Ordering::Equal,
                "{n:?} decodes as {decoded:?}"
            ),
        },
        other => panic!("{n:?} decodes as {other:?}"),
    }
}

/// Checks the single-number APIs on `n`.
fn check_number_unary(n: &Number) {
    check_number_round_trip(n);
    let _ = (
        n.as_i64(),
        n.as_u64(),
        n.to_i64(),
        n.to_u64(),
        n.to_i128(),
        n.as_f64(),
    );
    if let Some(v) = n.as_i128() {
        match n {
            // A float's `as_i128` is its exact binary value. From 2^53 up that
            // can differ from the shortest decimal the float compares as: 2^64
            // compares as 18446744073709552000. It converts back to the float.
            Number::Float64(f) => assert_eq!(v as f64, *f, "as_i128 of {n:?} returned {v}"),
            _ => {
                let exact = Number::Decimal128(Decimal128 { scale: 0, value: v });
                assert_eq!(
                    n.cmp(&exact),
                    Ordering::Equal,
                    "as_i128 of {n:?} returned {v}"
                );
            }
        }
    }
    // Negating back may overflow (`UInt64(2^63)` negates to `i64::MIN`), but
    // must not return a different value.
    if let Ok(back) = n.neg().and_then(|negated| negated.neg()) {
        assert_eq!(
            back.cmp(n),
            Ordering::Equal,
            "negating {n:?} twice returned {back:?}"
        );
    }
    if n.as_f64().is_finite() {
        let text = n.to_string();
        match parse_value(text.as_bytes()) {
            Ok(Value::Number(reparsed)) if reparsed.cmp(n) == Ordering::Equal => {}
            // The parser reads numbers with more than 76 digits, the precision
            // of `Decimal256`, as the nearest `f64`. Only corrupted bytes or
            // hand-built structs give decimals that format with more.
            Ok(Value::Number(Number::Float64(f))) if f == n.as_f64() => {}
            other => panic!("{n:?} formats as {text:?}, which parses as {other:?}"),
        }
    }
}

/// Fuzzes two or three values separated by `0x00` bytes.
///
/// Each part is parsed as JSON text when possible, so most inputs reach the
/// binary operations with valid JSONB; otherwise the raw bytes are used. For
/// valid values, `concat` and `contains` must match their models,
/// `RawJsonb::partial_cmp` and `Value::cmp` must agree and form a total
/// order, and the byte order of `convert_to_comparable` must match it. Valid
/// values are also checked against [`fixed_values`], which JSON text cannot
/// produce.
pub fn check_binary_ops(data: &[u8]) {
    static FIXED_CHECKED: Once = Once::new();
    FIXED_CHECKED.call_once(|| {
        for (a, a_value) in fixed_values() {
            for (b, b_value) in fixed_values() {
                check_pair(*a, a_value, *b, b_value);
            }
        }
    });

    let parts: Vec<&[u8]> = data.splitn(3, |&b| b == 0).collect();
    let owned: Vec<Option<OwnedJsonb>> = parts
        .iter()
        .map(|part| parse_owned_jsonb(part).ok())
        .collect();
    let raw = |i: usize| match (owned.get(i), parts.get(i)) {
        (Some(Some(owned)), _) => owned.as_raw(),
        (_, Some(part)) => RawJsonb::new(part),
        _ => RawJsonb::new(&[]),
    };
    exercise_binary(raw(0), raw(1));

    let valid: Vec<(RawJsonb<'_>, Value<'_>)> = owned
        .iter()
        .flatten()
        .map(|owned| (owned.as_raw(), owned.as_raw().to_value().unwrap()))
        .collect();
    for (a, a_value) in &valid {
        for (b, b_value) in &valid {
            check_pair(*a, a_value, *b, b_value);
        }
        for (b, b_value) in fixed_values() {
            check_pair(*a, a_value, *b, b_value);
            check_pair(*b, b_value, *a, a_value);
        }
    }
    let le = |x: &RawJsonb<'_>, y: &RawJsonb<'_>| x.partial_cmp(y) != Some(Ordering::Greater);
    for x in &valid {
        for y in &valid {
            for z in &valid {
                assert!(
                    !(le(&x.0, &y.0) && le(&y.0, &z.0)) || le(&x.0, &z.0),
                    "comparison is not transitive: {} <= {} <= {}",
                    x.1,
                    y.1,
                    z.1
                );
            }
        }
    }
}

/// Values that JSON text cannot produce or that are easy to misorder:
/// extension values with negative fields, timestamps whose offsets disagree
/// with their order, and strings, keys and binary values holding `\0`. Each
/// also appears as the first member of an array followed by another one,
/// where the bytes after its encoding must not decide the order.
fn fixed_values() -> &'static [(RawJsonb<'static>, Value<'static>)] {
    static ENCODED: OnceLock<Vec<OwnedJsonb>> = OnceLock::new();
    static DECODED: OnceLock<Vec<(RawJsonb<'static>, Value<'static>)>> = OnceLock::new();
    DECODED.get_or_init(|| {
        let encoded = ENCODED.get_or_init(|| {
            let tz = |offset, value| Value::TimestampTz(TimestampTz { offset, value });
            let interval = |months, days, micros| {
                Value::Interval(Interval {
                    months,
                    days,
                    micros,
                })
            };
            let string = |s: &'static str| Value::String(s.into());
            let object =
                |key: &str| Value::Object(Object::from([(key.to_string(), Value::Bool(false))]));
            let scalars = [
                Value::Date(Date { value: i32::MIN }),
                Value::Date(Date { value: -1 }),
                Value::Date(Date { value: 0 }),
                Value::Timestamp(Timestamp { value: i64::MIN }),
                Value::Timestamp(Timestamp { value: -1 }),
                Value::Timestamp(Timestamp { value: 0 }),
                tz(3600, -1),
                tz(-3600, 0),
                tz(3600, 0),
                tz(-3600, 1),
                interval(-1, 0, 0),
                interval(0, -1, 1),
                interval(0, 0, -1),
                interval(0, 0, 0),
                Value::TimestampNtz(TimestampNtz { value: i64::MIN }),
                Value::TimestampNtz(TimestampNtz { value: -1 }),
                Value::TimestampNtz(TimestampNtz { value: 0 }),
                Value::Binary(b""),
                Value::Binary(b"a"),
                Value::Binary(b"a\0"),
                Value::Binary(b"a\0\xff"),
                string("a"),
                string("a\0"),
                string("a\0a"),
                object("a"),
                object("a\0"),
            ];
            let one = Value::Number(Number::UInt64(1));
            scalars
                .into_iter()
                .flat_map(|v| [v.clone(), Value::Array(vec![v, one.clone()])])
                .map(|v| OwnedJsonb::new(v.to_vec().unwrap()))
                .collect()
        });
        encoded
            .iter()
            .map(|owned| (owned.as_raw(), owned.as_raw().to_value().unwrap()))
            .collect()
    })
}

/// Checks two valid values against each other.
fn check_pair(a: RawJsonb<'_>, a_value: &Value<'_>, b: RawJsonb<'_>, b_value: &Value<'_>) {
    let order = a.partial_cmp(&b).expect("valid values compare");
    assert_eq!(
        Some(order.reverse()),
        b.partial_cmp(&a),
        "comparison is not antisymmetric: {a_value} vs {b_value}"
    );
    assert_eq!(
        order,
        a_value.cmp(b_value),
        "RawJsonb and Value order differ: {a_value} vs {b_value}"
    );
    let (a_encoded, b_encoded) = (a.convert_to_comparable(), b.convert_to_comparable());
    assert_comparable_order(order, &a_encoded, &b_encoded, || {
        format!("{a_value} vs {b_value}")
    });

    let concat = model::concat(a_value, b_value);
    assert_model(a.concat(&b).ok(), Some(concat), || {
        format!("concat({a_value}, {b_value})")
    });
    let contains = a.contains(&b).unwrap();
    assert_eq!(
        contains,
        model::contains(a_value, b_value),
        "contains({a_value}, {b_value})"
    );
}
