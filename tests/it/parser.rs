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

use jsonb::{
    parse_owned_jsonb, parse_owned_jsonb_with_buf, parse_value, Number, Object, OwnedJsonb,
    ParseOptions, Value,
};

fn test_parse_err(errors: &[(&str, &'static str)]) {
    for &(s, err) in errors {
        let res = parse_value(s.as_bytes());
        assert!(res.is_err());
        assert_eq!(res.err().unwrap().to_string(), err);
    }
}

fn test_parse_ok(tests: Vec<(&str, Value<'_>)>) {
    for (s, val) in tests {
        assert_eq!(parse_value(s.as_bytes()).unwrap(), val);
    }
}

fn test_parse_standard_err(errors: &[(&str, &'static str)]) {
    for &(s, err) in errors {
        let res = ParseOptions::new()
            .standard_mode(true)
            .parse_value(s.as_bytes());
        assert!(res.is_err());
        assert_eq!(res.err().unwrap().to_string(), err);
    }
}

fn test_parse_standard_ok(tests: Vec<(&str, Value<'_>)>) {
    for (s, val) in tests {
        assert_eq!(
            ParseOptions::new()
                .standard_mode(true)
                .parse_value(s.as_bytes())
                .unwrap(),
            val
        );
    }
}

#[test]
fn test_parse_null() {
    test_parse_err(&[
        ("n", "EOF while parsing a value, pos 1"),
        ("nul", "EOF while parsing a value, pos 3"),
        ("nulla", "trailing characters, pos 5"),
    ]);

    test_parse_ok(vec![("null", Value::Null)]);
    // Extended JSON null syntax, allow uppercase letters and empty string is treated as NULL
    test_parse_ok(vec![
        ("  ", Value::Null),
        ("NULL", Value::Null),
        ("Null", Value::Null),
    ]);
}

#[test]
fn test_parse_boolean() {
    test_parse_err(&[
        ("t", "EOF while parsing a value, pos 1"),
        ("truz", "expected ident, pos 4"),
        ("f", "EOF while parsing a value, pos 1"),
        ("faz", "expected ident, pos 3"),
        ("truea", "trailing characters, pos 5"),
        ("falsea", "trailing characters, pos 6"),
    ]);

    test_parse_ok(vec![
        ("true", Value::Bool(true)),
        (" true ", Value::Bool(true)),
        ("false", Value::Bool(false)),
        (" false ", Value::Bool(false)),
    ]);
    // Extended JSON boolean syntax, allow uppercase letters
    test_parse_ok(vec![
        ("TRUE", Value::Bool(true)),
        (" True ", Value::Bool(true)),
        ("FALSE", Value::Bool(false)),
        (" falSE ", Value::Bool(false)),
    ]);
}

#[test]
fn test_parse_number_errors() {
    test_parse_err(&[
        ("+", "invalid number, pos 1"),
        (".", "invalid number, pos 1"),
        ("-", "invalid number, pos 1"),
        ("\\0", "expected value, pos 1"),
        ("1.a", "trailing characters, pos 3"),
        ("1e", "invalid number, pos 2"),
        ("1e+", "invalid number, pos 3"),
        ("1a", "trailing characters, pos 2"),
    ]);

    test_parse_standard_err(&[
        ("+", "expected value, pos 1"),
        (".", "expected value, pos 1"),
        ("-", "invalid number, pos 1"),
        ("0x80", "trailing characters, pos 2"),
        ("\\0", "expected value, pos 1"),
        ("1.a", "invalid number, pos 3"),
        ("1e", "invalid number, pos 2"),
        ("1e+", "invalid number, pos 3"),
        ("1a", "trailing characters, pos 2"),
        // Extended JSON number syntax return error in standard mode
        ("+1", "expected value, pos 1"),
        ("00", "invalid number, pos 2"),
        (".0", "expected value, pos 1"),
        ("0.", "invalid number, pos 2"),
        ("1.", "invalid number, pos 2"),
        ("1.e1", "invalid number, pos 3"),
    ]);
}

#[test]
fn test_parse_i64() {
    let i64_min = i64::MIN.to_string();
    let i64_max = i64::MAX.to_string();
    let tests = vec![
        ("-2", Value::Number(Number::Int64(-2))),
        ("-1234", Value::Number(Number::Int64(-1234))),
        (" -1234 ", Value::Number(Number::Int64(-1234))),
        (&i64_min, Value::Number(Number::Int64(i64::MIN))),
        (&i64_max, Value::Number(Number::UInt64(i64::MAX as u64))),
    ];
    test_parse_ok(tests.clone());
    test_parse_standard_ok(tests);
}

#[test]
fn test_parse_u64() {
    let u64_max = u64::MAX.to_string();
    let tests = vec![
        ("0", Value::Number(Number::UInt64(0u64))),
        ("3", Value::Number(Number::UInt64(3u64))),
        ("1234", Value::Number(Number::UInt64(1234))),
        (&u64_max, Value::Number(Number::UInt64(u64::MAX))),
    ];
    test_parse_ok(tests.clone());
    test_parse_standard_ok(tests);
}

#[test]
fn test_parse_f64() {
    let i64_min_minus_one = format!("{}", (i64::MIN as f64) - 1.0);
    let u64_max_plus_one = format!("{}", (u64::MAX as f64) + 1.0);
    let epsilon = format!("{}", f64::EPSILON);

    let tests = vec![
        (
            "100e777777777777777777777777777",
            Value::Number(Number::Float64(f64::INFINITY)),
        ),
        (
            "-100e777777777777777777777777777",
            Value::Number(Number::Float64(f64::NEG_INFINITY)),
        ),
        (
            "1000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000",
            Value::Number(Number::Float64(f64::INFINITY)),
        ),
        (
            "1000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             .0e9",
            Value::Number(Number::Float64(f64::INFINITY)),
        ),
        (
            "1000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             e9",
            Value::Number(Number::Float64(f64::INFINITY)),
        ),
        ("0.0", Value::Number(Number::Float64(0.0f64))),
        ("3.0", Value::Number(Number::Float64(3.0f64))),
        ("3.1", Value::Number(Number::Float64(3.1f64))),
        ("-1.2", Value::Number(Number::Float64(-1.2f64))),
        ("0.4", Value::Number(Number::Float64(0.4f64))),
        ("0.4", Value::Number(Number::Float64(0.4f64))),
        (
            "2.638344616030823e-256",
            Value::Number(Number::Float64(2.638344616030823e-256)),
        ),
        ("3.00", Value::Number(Number::Float64(3.0f64))),
        ("0.4e5", Value::Number(Number::Float64(0.4e5))),
        ("0.4e+5", Value::Number(Number::Float64(0.4e5))),
        ("0.4e15", Value::Number(Number::Float64(0.4e15))),
        ("0.4e+15", Value::Number(Number::Float64(0.4e15))),
        ("0.4e-01", Value::Number(Number::Float64(0.4e-1))),
        (" 0.4e-01 ", Value::Number(Number::Float64(0.4e-1))),
        ("0.4e-001", Value::Number(Number::Float64(0.4e-1))),
        ("0.4e-0", Value::Number(Number::Float64(0.4e0))),
        ("0.00e00", Value::Number(Number::Float64(0.0))),
        ("0.00e+00", Value::Number(Number::Float64(0.0))),
        ("0.00e-00", Value::Number(Number::Float64(0.0))),
        ("3.5E-2147483647", Value::Number(Number::Float64(0.0))),
        (
            &i64_min_minus_one,
            Value::Number(Number::Float64((i64::MIN as f64) - 1.0)),
        ),
        (
            &u64_max_plus_one,
            Value::Number(Number::Float64((u64::MAX as f64) + 1.0)),
        ),
        (&epsilon, Value::Number(Number::Float64(f64::EPSILON))),
        (
            "0.0000000000000000000000000000000000000000000000000123e50",
            Value::Number(Number::Float64(1.23)),
        ),
        (
            "100e-777777777777777777777777777",
            Value::Number(Number::Float64(0.0)),
        ),
        (
            "0e1000000000000000000000000000000000000000000000",
            Value::Number(Number::Float64(0.0)),
        ),
        (
            "1000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             00000000",
            Value::Number(Number::Float64(1e308)),
        ),
        (
            "1000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             .0e8",
            Value::Number(Number::Float64(1e308)),
        ),
        (
            "1000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             e8",
            Value::Number(Number::Float64(1e308)),
        ),
        (
            "1000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000000000000000000000000000000000000000000000\
             000000000000000000e-10",
            Value::Number(Number::Float64(1e308)),
        ),
    ];
    test_parse_ok(tests.clone());
    test_parse_standard_ok(tests);

    // More significant digits than `f64` holds. The standard mode parses them
    // as the nearest `f64`, and so does the extended mode without
    // `arbitrary_precision`; with it, they parse as exact decimals. These used
    // to expect floats from both modes, and passed only because decimals
    // compared with floats as `f64`.
    let long = [
        ("0.0100000000000000000001", 0.01),
        (
            "1010101010101010101010101010101010101010",
            1.010_101_010_101_01e39,
        ),
        (
            "0.1010101010101010101010101010101010101010",
            0.101_010_101_010_101_01,
        ),
    ];
    let floats = long.map(|(s, f)| (s, Value::Number(Number::Float64(f))));
    test_parse_standard_ok(floats.to_vec());
    #[cfg(not(feature = "arbitrary_precision"))]
    test_parse_ok(floats.to_vec());
    #[cfg(feature = "arbitrary_precision")]
    {
        let digits: ethnum::i256 = "1010101010101010101010101010101010101010".parse().unwrap();
        let decimals = [
            Number::Decimal128(jsonb::Decimal128 {
                scale: 22,
                value: 100000000000000000001,
            }),
            Number::Decimal256(jsonb::Decimal256 {
                scale: 0,
                value: digits,
            }),
            Number::Decimal256(jsonb::Decimal256 {
                scale: 40,
                value: digits,
            }),
        ];
        let tests = long.iter().zip(decimals);
        test_parse_ok(tests.map(|((s, _), n)| (*s, Value::Number(n))).collect());
    }

    // Extended JSON number syntax
    let extended_tests = vec![
        ("+1", Value::Number(Number::Int64(1))),
        ("00", Value::Number(Number::UInt64(0))),
        (".0", Value::Number(Number::UInt64(0))),
        ("0.", Value::Number(Number::UInt64(0))),
        ("1.", Value::Number(Number::UInt64(1))),
        ("1.e1", Value::Number(Number::Float64(10.0))),
        ("nan", Value::Number(Number::Float64(f64::NAN))),
        ("+infinity", Value::Number(Number::Float64(f64::INFINITY))),
        ("INFINITY", Value::Number(Number::Float64(f64::INFINITY))),
        (
            "-INFINITY",
            Value::Number(Number::Float64(f64::NEG_INFINITY)),
        ),
        ("0xdecaf", Value::Number(Number::UInt64(912559))),
        (
            "0xdecaf.124",
            Value::Number(Number::Float64(912559.0712890625)),
        ),
    ];
    test_parse_ok(extended_tests);
}

/// Extended syntax that Snowflake's `PARSE_JSON` accepts: a comma after the
/// last member of an object, `undefined`, `inf` and the `\'` escape.
#[test]
fn extended_syntax_accepts_snowflake_extensions() {
    // The text, and standard JSON text for the value it parses to.
    let accepted = [
        // A comma after the last member.
        ("{a:1,}", r#"{"a":1}"#),
        (r#"{"a":1,}"#, r#"{"a":1}"#),
        ("{a:1,b:2,}", r#"{"a":1,"b":2}"#),
        ("{ 'a' : 1 , \n }", r#"{"a":1}"#),
        ("{a:{b:[1,2],},}", r#"{"a":{"b":[1,2]}}"#),
        // `undefined` is null, in any case.
        ("undefined", "null"),
        ("Undefined", "null"),
        ("UNDEFINED", "null"),
        ("[undefined]", "[null]"),
        ("[undefined,1]", "[null,1]"),
        ("[1,undefined,]", "[1,null,null]"),
        ("{a:undefined}", r#"{"a":null}"#),
        // As a key, it is the key.
        ("{undefined:1}", r#"{"undefined":1}"#),
        // `\'` in a string of either quote.
        (r#"'a\'b'"#, r#""a'b""#),
        (r#""a\'b""#, r#""a'b""#),
        (r#""\'""#, r#""'""#),
        (r#"'中\'文\n'"#, r#""中'文\n""#),
        (r#"{'it\'s':'it\'s'}"#, r#"{"it's":"it's"}"#),
    ];
    for (text, expected) in accepted {
        let expected = ParseOptions::new()
            .standard_mode(true)
            .parse_value(expected.as_bytes())
            .unwrap();
        let value = parse_value(text.as_bytes()).unwrap_or_else(|err| panic!("{text}: {err}"));
        assert_eq!(value, expected, "{text}");
        let owned = parse_owned_jsonb(text.as_bytes()).unwrap();
        assert_eq!(owned.as_raw().to_value().unwrap(), expected, "{text}");
    }

    // `inf` in any case is infinity, with a sign or without.
    for (text, expected) in [
        ("inf", f64::INFINITY),
        ("Inf", f64::INFINITY),
        ("INF", f64::INFINITY),
        ("+inf", f64::INFINITY),
        ("-inf", f64::NEG_INFINITY),
        ("-INF", f64::NEG_INFINITY),
        ("Infinity", f64::INFINITY),
        ("-infinity", f64::NEG_INFINITY),
    ] {
        for text in [
            text.to_string(),
            format!("[{text}]"),
            format!("{{a:{text}}}"),
        ] {
            let owned = parse_owned_jsonb(text.as_bytes()).unwrap();
            for value in [
                parse_value(text.as_bytes()).unwrap(),
                owned.as_raw().to_value().unwrap(),
            ] {
                let number = match &value {
                    Value::Array(values) => &values[0],
                    Value::Object(object) => &object["a"],
                    value => value,
                };
                assert_eq!(number, &Value::Number(Number::Float64(expected)), "{text}");
            }
        }
    }

    // What stays an error, and where.
    test_parse_err(&[
        // Snowflake rejects a comma anywhere else in an object too.
        (
            "{,}",
            "object attribute name cannot be invalid character, pos 2",
        ),
        (
            "{,a:1}",
            "object attribute name cannot be invalid character, pos 2",
        ),
        (
            "{a:1,,}",
            "object attribute name cannot be invalid character, pos 6",
        ),
        (
            "{a:1,,b:2}",
            "object attribute name cannot be invalid character, pos 6",
        ),
        ("{a:1,", "EOF while parsing a value, pos 5"),
        ("undefine", "EOF while parsing a value, pos 8"),
        ("undefinedx", "trailing characters, pos 10"),
        ("undefinex", "expected ident, pos 9"),
        ("in", "EOF while parsing a value, pos 2"),
        ("infx", "trailing characters, pos 4"),
        ("infi", "EOF while parsing a value, pos 4"),
        ("Infinit", "EOF while parsing a value, pos 7"),
        ("infinix", "expected ident, pos 7"),
        ("-infx", "trailing characters, pos 5"),
        (r#"'a\'"#, "EOF while parsing a value, pos 4"),
    ]);

    // Standard mode accepts none of them.
    test_parse_standard_err(&[
        (r#"{"a":1,}"#, "expected ident, pos 8"),
        ("undefined", "expected value, pos 1"),
        ("[undefined]", "expected value, pos 2"),
        ("inf", "expected value, pos 1"),
        ("-inf", "invalid number, pos 2"),
        (r#""a\'b""#, "invalid escaped '27', pos 4"),
    ]);
    for text in [r#"{"a":1,}"#, "undefined", "inf", r#""a\'b""#] {
        let standard = ParseOptions::new().standard_mode(true);
        assert_eq!(
            standard.parse_owned_jsonb(text.as_bytes()).map(drop),
            standard.parse_value(text.as_bytes()).map(drop),
            "{text}"
        );
    }
}

#[test]
fn syntax_positions_are_source_bytes() {
    // Expected positions are in the original bytes, not character columns or
    // offsets in the decoded string. Check both sinks and buffer rollback.
    let cases: &[(&[u8], &str, usize)] = &[
        (r#""中\n\q""#.as_bytes(), "invalid escaped '71'", 8),
        (r#"{"中":"\uZ123"}"#.as_bytes(), "invalid hex '5A'", 11),
        (r#""文\uD800\u{12G4}""#.as_bytes(), "invalid hex '47'", 16),
        (
            r#""中\u{0041!""#.as_bytes(),
            "unexpected end of hex escape",
            12,
        ),
        (b"\"a\xffxyz\"", "invalid string", 3),
        (b"[\"\\u4E2D\\n\xffxyz\"]", "invalid string", 11),
        // Long enough for SIMD validation, which does not locate the byte.
        (
            &[b"\"".as_slice(), &"中".repeat(40).into_bytes(), b"\xffx\""].concat(),
            "invalid string",
            122,
        ),
        (r#"["中文" 0]"#.as_bytes(), "expected `,` or `]`", 11),
        (r#"{"中" 0}"#.as_bytes(), "expected `:`", 8),
        // A `\u` escape that the closing quote cuts short is reported at the
        // quote, where it should go on, and not as the end of the input.
        (r#""中\u""#.as_bytes(), "unexpected end of hex escape", 7),
        (
            r#"["中\u",0]"#.as_bytes(),
            "unexpected end of hex escape",
            8,
        ),
        (
            r#"["中\u12",0]"#.as_bytes(),
            "unexpected end of hex escape",
            10,
        ),
        (
            r#"["中\u{0041",0]"#.as_bytes(),
            "unexpected end of hex escape",
            13,
        ),
        // A byte that is not a hex digit is reported where it is, whatever
        // follows the string.
        (r#"["中\u{41}"]"#.as_bytes(), "invalid hex '7D'", 11),
        (r#"["中\u{41}",0]"#.as_bytes(), "invalid hex '7D'", 11),
        (r#"["中\u1x",0]"#.as_bytes(), "invalid hex '78'", 9),
        // A string that the input ends is an EOF error, even after a
        // malformed escape.
        (
            r#""中\uZZZZ 文"#.as_bytes(),
            "EOF while parsing a value",
            14,
        ),
        (r#""中\u12"#.as_bytes(), "EOF while parsing a value", 8),
        (r#""中\u{12"#.as_bytes(), "EOF while parsing a value", 9),
        (b"\"\xe4\xb8", "EOF while parsing a value", 3),
        (
            r#"{"中":0,"中":1}"#.as_bytes(),
            "duplicate object attribute \"中\"",
            10,
        ),
        (b"1e+", "invalid number", 3),
        (b"1e+]", "invalid number", 4),
    ];
    for standard in [false, true] {
        let options = ParseOptions::new().standard_mode(standard);
        for &(input, reason, pos) in cases {
            let expected = format!("{reason}, pos {pos}");
            let err = options.parse_value(input).unwrap_err();
            assert_eq!(err.to_string(), expected, "{input:?}");
            // An EOF error is at the end of the input.
            assert!(
                !reason.starts_with("EOF") || pos == input.len(),
                "{input:?}"
            );
            let mut out = vec![0xaa];
            assert_eq!(
                options.parse_owned_jsonb_with_buf(input, &mut out),
                Err(err)
            );
            assert_eq!(out, [0xaa]);
        }
    }

    // Extended syntax only: unquoted keys, and literals in any case, where
    // `n` starts both `null` and `NaN`.
    let extended: &[(&[u8], &str, usize)] = &[
        // An incomplete multibyte sequence ends the input.
        (b"{\xe4\xb8", "EOF while parsing a value", 3),
        // An invalid byte in a key is reported where it is, not as the end
        // of the input that the bytes skipped after it used to reach.
        (b"{a\xff:1}", "invalid string", 3),
        (b"{\xe4\xb8\xad\xff:1}", "invalid string", 5),
        (b"{\xe4\xb8\xad\xe4:1}", "invalid string", 5),
        // A truncated literal ends the input; a wrong byte is reported.
        (b"nul", "EOF while parsing a value", 3),
        (b"nu", "EOF while parsing a value", 2),
        (b"na", "EOF while parsing a value", 2),
        ("[\"中\",nul".as_bytes(), "EOF while parsing a value", 10),
        ("[\"中\",nulx]".as_bytes(), "expected ident", 11),
        (b"nax", "expected ident", 3),
        (b"nx", "expected ident", 2),
    ];
    for &(input, reason, pos) in extended {
        let err = parse_value(input).unwrap_err();
        assert_eq!(err.to_string(), format!("{reason}, pos {pos}"), "{input:?}");
        assert!(
            !reason.starts_with("EOF") || pos == input.len(),
            "{input:?}"
        );
        assert_eq!(parse_owned_jsonb(input).unwrap_err(), err, "{input:?}");
    }
}

#[test]
fn test_parse_string() {
    test_parse_err(&[
        ("\"", "EOF while parsing a value, pos 1"),
        ("\"lol", "EOF while parsing a value, pos 4"),
        ("\"lol\"a", "trailing characters, pos 6"),
    ]);

    test_parse_ok(vec![
        ("\"abc\"", Value::String(Cow::from("abc"))),
        ("\"n\"", Value::String(Cow::from("n"))),
        ("\"\\\"\"", Value::String(Cow::from("\""))),
        ("\"\\\\\"", Value::String(Cow::from("\\"))),
        ("\"/\"", Value::String(Cow::from("/"))),
        ("\"\\b\"", Value::String(Cow::from("\x08"))),
        ("\"\\f\"", Value::String(Cow::from("\x0c"))),
        ("\"\\n\"", Value::String(Cow::from("\n"))),
        ("\"\\r\"", Value::String(Cow::from("\r"))),
        ("\"\\t\"", Value::String(Cow::from("\t"))),
        ("\"\\u000b\"", Value::String(Cow::from("\x0B"))),
        ("\"\\u000B\"", Value::String(Cow::from("\x0B"))),
        ("\"\u{3A3}\"", Value::String(Cow::from("\u{3A3}"))),
    ]);

    test_parse_ok(vec![
        ("\"\"", Value::String(Cow::from(""))),
        ("\"foo\"", Value::String(Cow::from("foo"))),
        (" \"foo\" ", Value::String(Cow::from("foo"))),
        ("\"\\\"\"", Value::String(Cow::from("\""))),
        ("\"\\b\"", Value::String(Cow::from("\x08"))),
        ("\"\\n\"", Value::String(Cow::from("\n"))),
        ("\"\\r\"", Value::String(Cow::from("\r"))),
        ("\"\\t\"", Value::String(Cow::from("\t"))),
        ("\"\\u12ab\"", Value::String(Cow::from("\u{12ab}"))),
        ("\"\\uAB12\"", Value::String(Cow::from("\u{AB12}"))),
        ("\"\\uD83C\\uDF95\"", Value::String(Cow::from("\u{1F395}"))),
        (r#""\u5b57""#, Value::String(Cow::from("字"))),
        (r#""\u0000""#, Value::String(Cow::from("\0"))),
        (r#""\uDEAD""#, Value::String(Cow::from("\\uDEAD"))),
        (
            r#""\uDC00\uD800""#,
            Value::String(Cow::from("\\uDC00\\uD800")),
        ),
        (
            r#""\uD800\uDA00""#,
            Value::String(Cow::from("\\uD800\\uDA00")),
        ),
        (r#""\uD803\uDC0B""#, Value::String(Cow::from("𐰋"))),
        (r#""\uD83D\uDC8E""#, Value::String(Cow::from("💎"))),
        (
            r#""\\\uD83D\\\uDC8E""#,
            Value::String(Cow::from("\\\\uD83D\\\\uDC8E")),
        ),
        (
            r#""\"ab\"\uD803\uDC0B测试""#,
            Value::String(Cow::from("\"ab\"𐰋测试")),
        ),
        (r#""⚠\u{fe0f}""#, Value::String(Cow::from("⚠\u{fe0f}"))),
    ]);

    // Extended JSON string syntax
    let extended_tests = vec![("'abcd'", Value::String(Cow::from("abcd")))];
    test_parse_ok(extended_tests);
}

#[test]
fn test_parse_array() {
    test_parse_err(&[
        ("[", "EOF while parsing a value, pos 1"),
        ("[ ", "EOF while parsing a value, pos 2"),
        ("[1", "EOF while parsing a value, pos 2"),
        ("[1,", "EOF while parsing a value, pos 3"),
        ("[1 2]", "expected `,` or `]`, pos 4"),
        ("[]a", "trailing characters, pos 3"),
    ]);

    test_parse_standard_err(&[
        ("[", "EOF while parsing a value, pos 1"),
        ("[ ", "EOF while parsing a value, pos 2"),
        ("[1", "EOF while parsing a value, pos 2"),
        ("[1,", "EOF while parsing a value, pos 3"),
        ("[1 2]", "expected `,` or `]`, pos 4"),
        ("[]a", "trailing characters, pos 3"),
        // Extended JSON array syntax return error in standard mode
        ("[1, ]", "expected value, pos 5"),
        ("[ , 2, 3]", "expected value, pos 3"),
        ("[ , ]", "expected value, pos 3"),
    ]);

    let tests = vec![
        ("[]", Value::Array(vec![])),
        ("[ ]", Value::Array(vec![])),
        ("[null]", Value::Array(vec![Value::Null])),
        (" [ null ]", Value::Array(vec![Value::Null])),
        ("[true]", Value::Array(vec![Value::Bool(true)])),
        (
            "[3,1]",
            Value::Array(vec![
                Value::Number(Number::UInt64(3)),
                Value::Number(Number::UInt64(1)),
            ]),
        ),
        (
            "[[3], [1, 2]]",
            Value::Array(vec![
                Value::Array(vec![Value::Number(Number::UInt64(3))]),
                Value::Array(vec![
                    Value::Number(Number::UInt64(1)),
                    Value::Number(Number::UInt64(2)),
                ]),
            ]),
        ),
        ("[1]", Value::Array(vec![Value::Number(Number::UInt64(1))])),
        (
            "[1, 2]",
            Value::Array(vec![
                Value::Number(Number::UInt64(1)),
                Value::Number(Number::UInt64(2)),
            ]),
        ),
        (
            "[1, 2, 3]",
            Value::Array(vec![
                Value::Number(Number::UInt64(1)),
                Value::Number(Number::UInt64(2)),
                Value::Number(Number::UInt64(3)),
            ]),
        ),
        (
            "[1, [2, 3]]",
            Value::Array(vec![
                Value::Number(Number::UInt64(1)),
                Value::Array(vec![
                    Value::Number(Number::UInt64(2)),
                    Value::Number(Number::UInt64(3)),
                ]),
            ]),
        ),
    ];

    test_parse_ok(tests.clone());
    test_parse_standard_ok(tests);

    // Extended JSON array syntax
    let extended_tests = vec![
        (
            "[1, ]",
            Value::Array(vec![Value::Number(Number::UInt64(1)), Value::Null]),
        ),
        (
            "[ , 2, 3]",
            Value::Array(vec![
                Value::Null,
                Value::Number(Number::UInt64(2)),
                Value::Number(Number::UInt64(3)),
            ]),
        ),
        ("[ , ]", Value::Array(vec![Value::Null, Value::Null])),
    ];
    test_parse_ok(extended_tests);
}

#[test]
fn test_parse_object() {
    test_parse_err(&[
        ("{", "EOF while parsing a value, pos 1"),
        ("{ ", "EOF while parsing a value, pos 2"),
        ("{1", "object attribute name cannot be a number, pos 2"),
        ("{ \"a\"", "EOF while parsing a value, pos 5"),
        ("{\"a\"", "EOF while parsing a value, pos 4"),
        ("{\"a\" ", "EOF while parsing a value, pos 5"),
        ("{\"a\" 1", "expected `:`, pos 6"),
        ("{\"a\":", "EOF while parsing a value, pos 5"),
        ("{\"a\":1", "EOF while parsing a value, pos 6"),
        ("{\"a\":1 1", "expected `,` or `}`, pos 8"),
        ("{\"a\":1,", "EOF while parsing a value, pos 7"),
        ("{}a", "trailing characters, pos 3"),
        (
            "{\"k\":\"v\",\"k\":\"v2\"}",
            "duplicate object attribute \"k\", pos 10",
        ),
    ]);

    let mut obj1 = Object::new();
    obj1.insert("a".to_string(), Value::Number(Number::UInt64(3)));
    let mut obj2 = Object::new();
    obj2.insert("a".to_string(), Value::Number(Number::UInt64(3)));
    obj2.insert("b".to_string(), Value::Number(Number::UInt64(4)));
    let mut obj3 = Object::new();
    let mut obj3val = Object::new();
    obj3val.insert("b".to_string(), Value::Number(Number::UInt64(3)));
    obj3val.insert("c".to_string(), Value::Number(Number::UInt64(4)));
    obj3.insert("a".to_string(), Value::Object(obj3val));
    let mut obj4 = Object::new();
    obj4.insert("c".to_string(), Value::Null);
    let mut obj5 = Object::new();
    obj5.insert("d".to_string(), Value::Number(Number::UInt64(5)));
    let mut obj6 = Object::new();
    obj6.insert("_test123中文".to_string(), Value::Number(Number::UInt64(6)));

    test_parse_ok(vec![
        (r#"{}"#, Value::Object(Object::new())),
        (r#"{ }"#, Value::Object(Object::new())),
        (r#"{"a":3}"#, Value::Object(obj1.clone())),
        (r#"{ "a" : 3 }"#, Value::Object(obj1.clone())),
        (r#"{"a":3,"b":4}"#, Value::Object(obj2.clone())),
        (r#" { "a" : 3 , "b" : 4 } "#, Value::Object(obj2)),
        (r#"{"a": {"b": 3, "c": 4}}"#, Value::Object(obj3.clone())),
        (r#"{"c":null}"#, Value::Object(obj4)),
        (r#"{\t\n\r "d":  5}"#, Value::Object(obj5.clone())),
        (r#"{ \x0C "d":  5}"#, Value::Object(obj5.clone())),
    ]);

    // Extended JSON string syntax
    let extended_tests = vec![
        ("{'a':3}", Value::Object(obj1)),
        ("{a:{b:3, c:4}}", Value::Object(obj3)),
        ("{d:5}", Value::Object(obj5)),
        ("{_test123中文 :6}", Value::Object(obj6)),
    ];
    test_parse_ok(extended_tests);
}

#[test]
fn test_value_display_is_json() {
    // `Value` used to format strings with Rust's `{:?}` (`"\0"`, `"\u{7f}"`)
    // and object keys without any escaping. It must write JSON, escaped the
    // same way as `RawJsonb::to_string`.
    let cases = [
        r#""\u0000\u0008\u000c\n\r\t\u001f""#,
        r#""\u007f\u2028\u00e9""#,
        r#""quote \" backslash \\ slash /""#,
        r#"{"k\"ey\\":"v","\u0000":[" \u0001 "]}"#,
        r#"[{"a":{"":"\b"}}]"#,
    ];
    for text in cases {
        let value = parse_value(text.as_bytes()).unwrap();
        let formatted = value.to_string();
        let raw = jsonb::RawJsonb::new(&value.to_vec().unwrap()).to_string();
        assert_eq!(formatted, raw, "{text}");
        let reparsed = ParseOptions::new()
            .standard_mode(true)
            .parse_value(formatted.as_bytes())
            .unwrap();
        assert_eq!(reparsed, value, "{text}");
        serde_json::from_str::<serde_json::Value>(&formatted)
            .unwrap_or_else(|err| panic!("{formatted} is not JSON: {err}"));
    }
}

#[test]
fn test_value_display_non_finite_floats_as_null() {
    // JSON has no NaN or infinity. `Value` writes `null` for them, like
    // `RawJsonb::to_string`, while `Number` keeps `NaN`/`inf` for JSONPath.
    let value = parse_value(br#"[NaN, Infinity, -Infinity, 1e400, {"a": NaN}, 1.5]"#).unwrap();
    let formatted = value.to_string();
    assert_eq!(formatted, r#"[null,null,null,null,{"a":null},1.5]"#);
    let raw = jsonb::RawJsonb::new(&value.to_vec().unwrap()).to_string();
    assert_eq!(formatted, raw);
    assert_eq!(Number::Float64(f64::NAN).to_string(), "NaN");
    assert_eq!(Number::Float64(f64::NEG_INFINITY).to_string(), "-inf");
}

#[test]
fn test_parse_negative_hex_at_i64_min() {
    // `-0x8000000000000000` is `i64::MIN`; negating its `i64` cast overflowed
    // (a panic with overflow checks, found by fuzzing).
    let value = parse_value(b"-0x8000000000000000").unwrap();
    assert_eq!(value, Value::Number(Number::Int64(i64::MIN)));
    let value = parse_value(b"-0x7fffffffffffffff").unwrap();
    assert_eq!(value, Value::Number(Number::Int64(-i64::MAX)));
    // One past `i64::MIN` needs a decimal, which only `arbitrary_precision`
    // keeps exact.
    #[cfg(feature = "arbitrary_precision")]
    assert_eq!(
        parse_value(b"-0x8000000000000001").unwrap().to_string(),
        "-9223372036854775809"
    );
}

/// `-0x4b3b4ca85a86c47a098a224000000000` is `-10^38`, one digit beyond a
/// `Decimal128`; it used to become one, which decoding rejects.
#[cfg(feature = "arbitrary_precision")]
#[test]
fn test_parse_negative_hex_beyond_decimal128() {
    let value = parse_value(b"-0x4b3b4ca85a86c47a098a223fffffffff").unwrap();
    assert!(
        matches!(value, Value::Number(Number::Decimal128(ref d)) if d.value == 1 - 10_i128.pow(38)),
        "{value:?}"
    );
    let value = parse_value(b"-0x4b3b4ca85a86c47a098a224000000000").unwrap();
    assert!(
        matches!(value, Value::Number(Number::Decimal256(_))),
        "{value:?}"
    );
    let data = value.to_vec().unwrap();
    assert_eq!(
        jsonb::from_slice(&data).unwrap().to_string(),
        format!("-1{}", "0".repeat(38))
    );
}

#[test]
fn reject_out_of_range_numbers() {
    let digits_80 = "9".repeat(80);
    let rejected = [
        (
            ParseOptions::new().standard_mode(true),
            "18446744073709551616",
            20,
        ),
        (
            ParseOptions::new().standard_mode(true),
            "-9223372036854775809",
            20,
        ),
        (
            ParseOptions::new().standard_mode(true),
            "123456789012345678901234567890",
            30,
        ),
        (
            ParseOptions::new().standard_mode(true),
            r#"{"n": 18446744073709551616}"#,
            26,
        ),
        (ParseOptions::new().standard_mode(true), "[1, 1e400]", 9),
        (ParseOptions::new().standard_mode(true), "-1e400", 6),
        (ParseOptions::new(), "1e400", 5),
        (ParseOptions::new(), "[+1E+400]", 8),
        // More digits than a decimal holds.
        (ParseOptions::new(), &digits_80, 80),
        (ParseOptions::new(), &format!("-{digits_80}."), 82),
    ];
    // Without `arbitrary_precision`, integers that a decimal would hold
    // exactly are rounded too.
    #[cfg(not(feature = "arbitrary_precision"))]
    let rejected = [
        rejected.as_slice(),
        &[
            (ParseOptions::new(), "18446744073709551616", 20),
            (ParseOptions::new(), "-0009223372036854775809", 23),
            (ParseOptions::new(), "123456789012345678901234567890.", 31),
            (ParseOptions::new(), "0x10000000000000000", 19),
            (ParseOptions::new(), "-0x8000000000000001", 19),
        ],
    ]
    .concat();
    for (options, s, pos) in rejected {
        let options = options.reject_out_of_range_numbers(true);
        let expect = format!("invalid number, pos {pos}");
        let err = |res: Result<(), jsonb::Error>| res.unwrap_err().to_string();
        assert_eq!(
            err(options.parse_value(s.as_bytes()).map(drop)),
            expect,
            "{s}"
        );
        assert_eq!(
            err(options.parse_owned_jsonb(s.as_bytes()).map(drop)),
            expect,
            "{s}"
        );
        let mut buf = Vec::new();
        assert_eq!(
            err(options.parse_owned_jsonb_with_buf(s.as_bytes(), &mut buf)),
            expect,
            "{s}"
        );
        // The default options round the same numbers instead.
        let rounded = options
            .reject_out_of_range_numbers(false)
            .parse_value(s.as_bytes());
        assert!(rounded.is_ok(), "{s}");
    }

    // Everything else parses as with the default options, which match the
    // `parse_*` functions.
    let accepted = [
        "18446744073709551615",
        "-9223372036854775808",
        "0.1",
        "1.7976931348623157e308",
        "1e-400",
        "123456789012345678901234567890.0",
        r#"{"a":[1,-2,3.5,"x",null,true]}"#,
    ];
    let extended_only = [
        "Infinity",
        "-infinity",
        "0xFFFFFFFFFFFFFFFF",
        "+.5e3",
        #[cfg(feature = "arbitrary_precision")]
        "123456789012345678901234567890",
        #[cfg(feature = "arbitrary_precision")]
        "0x10000000000000000",
    ];
    type ParseValue = for<'a> fn(&'a [u8]) -> Result<Value<'a>, jsonb::Error>;
    type ParseOwned = fn(&[u8]) -> Result<OwnedJsonb, jsonb::Error>;
    type ParseWithBuf = fn(&[u8], &mut Vec<u8>) -> Result<(), jsonb::Error>;
    // The deprecated standard mode functions still match the options.
    #[allow(deprecated)]
    let functions: [(ParseOptions, ParseValue, ParseOwned, ParseWithBuf); 2] = [
        (
            ParseOptions::new().standard_mode(true),
            jsonb::parse_value_standard_mode,
            jsonb::parse_owned_jsonb_standard_mode,
            jsonb::parse_owned_jsonb_standard_mode_with_buf,
        ),
        (
            ParseOptions::new(),
            parse_value,
            parse_owned_jsonb,
            parse_owned_jsonb_with_buf,
        ),
    ];
    for (options, value, owned, with_buf) in functions {
        let extra: &[&str] = if options == ParseOptions::new() {
            &extended_only
        } else {
            &[]
        };
        for s in accepted.iter().chain(extra) {
            let s = s.as_bytes();
            let owned: OwnedJsonb = owned(s).unwrap();
            let mut buf = vec![1];
            with_buf(s, &mut buf).unwrap();
            assert_eq!(&buf[1..], owned.as_ref());
            for options in [options, options.reject_out_of_range_numbers(true)] {
                assert_eq!(
                    options.parse_value(s).unwrap(),
                    value(s).unwrap(),
                    "{options:?}"
                );
                assert_eq!(options.parse_owned_jsonb(s).unwrap(), owned, "{options:?}");
                let mut buf = vec![1];
                options.parse_owned_jsonb_with_buf(s, &mut buf).unwrap();
                assert_eq!(&buf[1..], owned.as_ref(), "{options:?}");
            }
        }
    }
    assert_eq!(ParseOptions::default(), ParseOptions::new());
}

#[test]
fn allow_duplicate_keys() {
    let cases = [
        (r#"{"a":1,"a":2}"#, r#"{"a":2}"#),
        (
            r#"{"b":1,"a":2,"b":3,"a":4,"c":5}"#,
            r#"{"a":4,"b":3,"c":5}"#,
        ),
        (
            r#"{"a":{"x":1,"x":2},"a":[{"y":1,"y":{}}]}"#,
            r#"{"a":[{"y":{}}]}"#,
        ),
        (
            r#"[{"a":null,"a":true},{"a":1}]"#,
            r#"[{"a":true},{"a":1}]"#,
        ),
    ];
    for syntax in [ParseOptions::new().standard_mode(true), ParseOptions::new()] {
        for (s, expect) in cases {
            // Rejected by default, with the error of the `parse_*` functions.
            let err = syntax.parse_value(s.as_bytes()).unwrap_err().to_string();
            assert!(err.starts_with("duplicate object attribute"), "{s}: {err}");
            assert_eq!(err, parse_value(s.as_bytes()).unwrap_err().to_string());

            let options = syntax.allow_duplicate_keys(true);
            let expect_value = parse_value(expect.as_bytes()).unwrap();
            assert_eq!(
                options.parse_value(s.as_bytes()).unwrap(),
                expect_value,
                "{s}"
            );
            let owned = options.parse_owned_jsonb(s.as_bytes()).unwrap();
            assert_eq!(owned, parse_owned_jsonb(expect.as_bytes()).unwrap(), "{s}");
            let mut buf = Vec::new();
            options
                .parse_owned_jsonb_with_buf(s.as_bytes(), &mut buf)
                .unwrap();
            assert_eq!(buf, owned.to_vec(), "{s}");
        }
    }
    // Unquoted and single-quoted keys of extended syntax are the same key.
    let options = ParseOptions::new().allow_duplicate_keys(true);
    assert_eq!(
        options.parse_value(br#"{a:1,'a':2,"a":3}"#).unwrap(),
        parse_value(br#"{"a":3}"#).unwrap()
    );
    // Both options combine.
    let options = options.reject_out_of_range_numbers(true);
    assert!(options.parse_value(br#"{"a":1,"a":1e400}"#).is_err());
}
