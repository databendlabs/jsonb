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

use jsonb::i256;
use jsonb::write_jsonb_to;
use jsonb::Date;
use jsonb::Decimal128;
use jsonb::Decimal256;
use jsonb::Decimal64;
use jsonb::DuplicateKeyPolicy;
use jsonb::Error;
use jsonb::ExtensionValue;
use jsonb::Interval;
use jsonb::Number;
use jsonb::ObjectTemplate;
use jsonb::OwnedJsonb;
use jsonb::RawJsonb;
use jsonb::Timestamp;
use jsonb::TimestampNtz;
use jsonb::TimestampTz;
use jsonb::Value;
use jsonb::ValueWriter;
use jsonb::JSONB_NULL;

/// Checks that `write` produces the bytes of `expected`, both as a root value
/// appended after existing bytes and as the only element of an array, since
/// roots and members store scalars differently.
fn assert_matches_value(
    expected: &Value<'_>,
    mut write: impl FnMut(&mut ValueWriter<'_>) -> Result<(), Error>,
) {
    let mut expected_bytes = b"prefix".to_vec();
    expected.write_to_vec(&mut expected_bytes).unwrap();
    let mut out = b"prefix".to_vec();
    write_jsonb_to(&mut out, &mut write).unwrap();
    assert_eq!(out, expected_bytes, "root {expected:?}");

    let member = Value::Array(vec![expected.clone()]).to_vec().unwrap();
    out.clear();
    write_jsonb_to(&mut out, |w| w.array(1, |_, child| write(child))).unwrap();
    assert_eq!(out, member, "member {expected:?}");
}

/// Writes `levels` nested single-element arrays around the value `leaf` writes.
fn wrap_in_arrays(
    w: &mut ValueWriter<'_>,
    levels: usize,
    leaf: &dyn Fn(&mut ValueWriter<'_>) -> Result<(), Error>,
) -> Result<(), Error> {
    match levels {
        0 => leaf(w),
        n => w.array(1, |_, child| wrap_in_arrays(child, n - 1, leaf)),
    }
}

/// Encodes big-endian 32-bit words followed by `tail`.
fn words(words: &[u32], tail: &[u8]) -> Vec<u8> {
    let mut bytes: Vec<u8> = words.iter().flat_map(|word| word.to_be_bytes()).collect();
    bytes.extend_from_slice(tail);
    bytes
}

#[test]
fn scalar_bytes_match_value_encoder() {
    assert_matches_value(&Value::Null, |w| w.null());
    assert_eq!(JSONB_NULL, Value::Null.to_vec().unwrap());
    for b in [true, false] {
        assert_matches_value(&Value::Bool(b), |w| w.boolean(b));
    }
    for s in ["", "中文🚀", "nul\0newline\n"] {
        assert_matches_value(&Value::String(s.into()), |w| w.string(s));
    }
    let signed = [
        i64::MIN,
        i32::MIN as i64 - 1,
        i32::MIN as i64,
        i16::MIN as i64 - 1,
        i16::MIN as i64,
        i8::MIN as i64 - 1,
        i8::MIN as i64,
        -1,
        0,
        1,
        i8::MAX as i64,
        i8::MAX as i64 + 1,
        i16::MAX as i64,
        i16::MAX as i64 + 1,
        i32::MAX as i64,
        i32::MAX as i64 + 1,
        i64::MAX,
    ];
    let unsigned = [
        0,
        1,
        u8::MAX as u64,
        u8::MAX as u64 + 1,
        u16::MAX as u64,
        u16::MAX as u64 + 1,
        u32::MAX as u64,
        u32::MAX as u64 + 1,
        u64::MAX,
    ];
    let floats = [
        0.0,
        -0.0,
        0.125,
        5e-324,
        f64::MIN_POSITIVE,
        f64::MIN,
        f64::MAX,
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
    ];
    let decimals = [
        Number::Decimal64(Decimal64::new(3, -125).unwrap()),
        Number::Decimal128(Decimal128::new(15, 1 << 72).unwrap()),
        Number::Decimal256(Decimal256::new(30, i256::ONE << 130).unwrap()),
    ];
    for n in signed
        .into_iter()
        .map(Number::Int64)
        .chain(unsigned.into_iter().map(Number::UInt64))
        .chain(floats.into_iter().map(Number::Float64))
        .chain(decimals)
    {
        assert_matches_value(&Value::Number(n.clone()), |w| match &n {
            Number::Int64(v) => w.int64(*v),
            Number::UInt64(v) => w.uint64(*v),
            Number::Float64(v) => w.float64(*v),
            Number::Decimal64(v) => w.decimal64(v.scale, v.value),
            Number::Decimal128(v) => w.decimal128(v.scale, v.value),
            Number::Decimal256(v) => w.decimal256(v.scale, v.value),
        });
        assert_matches_value(&Value::Number(n.clone()), |w| w.number(n.clone()));
    }

    for bytes in [b"".as_slice(), b"\x00\xff", b"\x00\x01\xfe\xff"] {
        assert_matches_value(&Value::Binary(bytes), |w| w.binary(bytes));
        assert_matches_value(&Value::Binary(bytes), |w| {
            w.extension(ExtensionValue::Binary(bytes))
        });
    }
    let date = Date { value: -10 };
    assert_matches_value(&Value::Date(date.clone()), |w| w.date(date.value));
    assert_matches_value(&Value::Date(date.clone()), |w| {
        w.extension(ExtensionValue::Date(date.clone()))
    });
    let ts = Timestamp { value: 12345 };
    assert_matches_value(&Value::Timestamp(ts.clone()), |w| w.timestamp(ts.value));
    assert_matches_value(&Value::Timestamp(ts.clone()), |w| {
        w.extension(ExtensionValue::Timestamp(ts.clone()))
    });
    let tz = TimestampTz {
        value: -23456,
        offset: 18034,
    };
    assert_matches_value(&Value::TimestampTz(tz.clone()), |w| {
        w.timestamp_tz(tz.value, tz.offset)
    });
    assert_matches_value(&Value::TimestampTz(tz.clone()), |w| {
        w.extension(ExtensionValue::TimestampTz(tz.clone()))
    });
    let ntz = TimestampNtz { value: -56789 };
    assert_matches_value(&Value::TimestampNtz(ntz.clone()), |w| {
        w.timestamp_ntz(ntz.value)
    });
    assert_matches_value(&Value::TimestampNtz(ntz.clone()), |w| {
        w.extension(ExtensionValue::TimestampNtz(ntz.clone()))
    });
    let interval = Interval {
        months: -3,
        days: 5,
        micros: -17,
    };
    assert_matches_value(&Value::Interval(interval.clone()), |w| {
        w.interval(interval.months, interval.days, interval.micros)
    });
    assert_matches_value(&Value::Interval(interval.clone()), |w| {
        w.extension(ExtensionValue::Interval(interval.clone()))
    });
}

#[test]
fn nested_and_templated_bytes_match_value_encoder() {
    let template =
        ObjectTemplate::try_new(["", "é"].into_iter(), DuplicateKeyPolicy::Reject).unwrap();
    let empty = ObjectTemplate::try_new(std::iter::empty(), DuplicateKeyPolicy::KeepLast).unwrap();
    for (text, number) in [("-128", Number::Int64(-128)), ("300", Number::UInt64(300))] {
        let text = format!(r#"{{"":[{text},[],{{}}],"é":{{"a":"字","b":true}}}}"#);
        let expected = jsonb::parse_value(text.as_bytes()).unwrap();
        assert_matches_value(&expected, |w| {
            w.object_with_template(&template, |i, field| match i {
                0 => field.array(3, |i, item| match i {
                    0 => item.number(number.clone()),
                    1 => item.array(0, |_, _| unreachable!("empty array")),
                    2 => item.object_with_template(&empty, |_, _| unreachable!("empty object")),
                    _ => unreachable!("three elements"),
                }),
                1 => field.object(2, |object| {
                    object.key("a")?;
                    object.key("b")?;
                    object.value(|w| w.string("字"))?;
                    object.value(|w| w.boolean(true))
                }),
                _ => unreachable!("two fields"),
            })
        });
    }
    assert_matches_value(&Value::Object(Default::default()), |w| {
        w.object(0, |_| Ok(()))
    });
    assert_matches_value(&Value::Array(Vec::new()), |w| {
        w.array(0, |_, _| unreachable!("empty array"))
    });
}

#[test]
fn sorted_objects_and_templates_handle_key_order_and_duplicates() {
    use DuplicateKeyPolicy::*;
    type Case<'a> = (
        &'a [&'a str],
        DuplicateKeyPolicy,
        Result<&'a str, Error>,
        &'a [usize],
    );

    assert_eq!(DuplicateKeyPolicy::default(), Reject);
    let unicode = ["", "", "a", "a", "a", "é", "字", "字"];
    let cases: &[Case] = &[
        (&[], Reject, Ok("{}"), &[]),
        (&[], KeepLast, Ok("{}"), &[]),
        (&["a", "b"], Reject, Ok(r#"{"a":0,"b":1}"#), &[0, 1]),
        (&["a", "b"], KeepLast, Ok(r#"{"a":0,"b":1}"#), &[0, 1]),
        (
            &["a", "z", "z"],
            Reject,
            Err(Error::ObjectDuplicateKey),
            &[],
        ),
        (
            &unicode,
            KeepLast,
            Ok(r#"{"":1,"a":4,"é":5,"字":7}"#),
            &[1, 4, 5, 7],
        ),
        (&["b", "a"], Reject, Err(Error::InvalidObject), &[]),
        (&["b", "a"], KeepLast, Err(Error::InvalidObject), &[]),
        (
            &["a", "a", "c", "b"],
            KeepLast,
            Err(Error::InvalidObject),
            &[],
        ),
    ];
    for (keys, policy, expected, visited) in cases {
        let (keys, policy) = (keys.iter().copied(), *policy);
        let template = ObjectTemplate::try_new(keys.clone(), policy);
        let mut sorted_visited = Vec::new();
        let mut out = b"prefix".to_vec();
        let sorted = write_jsonb_to(&mut out, |w| {
            w.object_from_sorted_keys(keys.clone(), policy, |i, child| {
                sorted_visited.push(i);
                child.uint64(i as u64)
            })
        });
        let expected = match expected {
            Err(err) => {
                assert_eq!(sorted.as_ref(), Err(err), "{policy:?}");
                // Keys are checked before any value is written.
                assert!(sorted_visited.is_empty());
                assert_eq!(out, b"prefix");
                assert_eq!(template.err().as_ref(), Some(err));
                continue;
            }
            Ok(json) => jsonb::parse_value(json.as_bytes()).unwrap(),
        };
        sorted.unwrap();
        assert_eq!(&sorted_visited, visited);
        assert_matches_value(&expected, |w| {
            w.object_from_sorted_keys(keys.clone(), policy, |i, child| child.uint64(i as u64))
        });
        // The helper writes the template twice, so this also checks reuse.
        let template = template.unwrap();
        let mut template_visited = Vec::new();
        assert_matches_value(&expected, |w| {
            w.object_with_template(&template, |i, child| {
                template_visited.push(i);
                child.uint64(i as u64)
            })
        });
        assert_eq!(template_visited, [*visited, *visited].concat());
    }
}

#[test]
fn sorted_keys_reject_an_incorrect_iterator_length() {
    /// Yields the keys of `.0` but claims `.1` of them.
    #[derive(Clone)]
    struct Claims<I>(I, usize);
    impl<'a, I: Iterator<Item = &'a str>> Iterator for Claims<I> {
        type Item = &'a str;
        fn next(&mut self) -> Option<&'a str> {
            self.0.next()
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            (self.1, Some(self.1))
        }
    }
    impl<'a, I: Iterator<Item = &'a str>> ExactSizeIterator for Claims<I> {}

    for claimed in [1, 3] {
        let keys = Claims(["a", "b"].into_iter(), claimed);
        for policy in [DuplicateKeyPolicy::Reject, DuplicateKeyPolicy::KeepLast] {
            assert!(matches!(
                ObjectTemplate::try_new(keys.clone(), policy),
                Err(Error::InvalidObject)
            ));
            let mut out = b"prefix".to_vec();
            let err = write_jsonb_to(&mut out, |w| {
                w.object_from_sorted_keys(keys.clone(), policy, |_, child| child.null())
            });
            assert_eq!(err, Err(Error::InvalidObject));
            assert_eq!(out, b"prefix");
        }
    }
}

#[test]
fn sorted_object_rolls_back_when_a_retained_value_fails() {
    let mut out = b"prefix".to_vec();
    let truncated_bytes = [0x80, 0, 0, 1];
    let mut visited = Vec::new();
    let err = write_jsonb_to(&mut out, |w| {
        w.object_from_sorted_keys(
            ["a", "b", "b"].into_iter(),
            DuplicateKeyPolicy::KeepLast,
            |i, child| {
                visited.push(i);
                if i == 0 {
                    child.string("this value was already written")
                } else {
                    child.raw(RawJsonb::new(&truncated_bytes))
                }
            },
        )
    });
    assert_eq!(err, Err(Error::InvalidEOF));
    assert_eq!(visited, [0, 2]);
    assert_eq!(out, b"prefix");
}

#[test]
fn raw_members_match_existing_builders() {
    let scalar = jsonb::parse_owned_jsonb(br#""abc""#).unwrap();
    let array = jsonb::parse_owned_jsonb(br#"[1,{"a":["x",true]}]"#).unwrap();
    let obj = jsonb::parse_owned_jsonb(br#"{"a":1,"b":{}}"#).unwrap();
    let values = [scalar.as_raw(), array.as_raw(), obj.as_raw()];
    let mut out = Vec::new();
    for raw in values {
        let start = out.len();
        write_jsonb_to(&mut out, |w| w.raw(raw)).unwrap();
        assert_eq!(&out[start..], raw.as_ref());
    }
    out.clear();
    write_jsonb_to(&mut out, |w| {
        w.array(values.len(), |i, child| child.raw(values[i]))
    })
    .unwrap();
    assert_eq!(out, OwnedJsonb::build_array(values).unwrap().as_ref());

    let keys = ["a", "b", "c"];
    let template = ObjectTemplate::try_new(keys.into_iter(), DuplicateKeyPolicy::Reject).unwrap();
    out.clear();
    write_jsonb_to(&mut out, |w| {
        w.object_with_template(&template, |i, child| child.raw(values[i]))
    })
    .unwrap();
    assert_eq!(
        out,
        OwnedJsonb::build_object(keys.into_iter().zip(values))
            .unwrap()
            .as_ref()
    );
}

#[test]
fn raw_accepts_what_the_readers_accept() {
    const ARRAY: u32 = 0x8000_0001;
    const SCALAR: u32 = 0x2000_0000;
    const STRING: u32 = 0x1000_0001;
    let raw_bytes = |raw: &[u8]| {
        let mut out = Vec::new();
        write_jsonb_to(&mut out, |w| w.raw(RawJsonb::new(raw))).unwrap();
        out
    };
    let as_member = |raw: &[u8]| {
        let mut out = Vec::new();
        write_jsonb_to(&mut out, |w| {
            w.array(1, |_, child| child.raw(RawJsonb::new(raw)))
        })
        .unwrap();
        RawJsonb::new(&out).to_string()
    };

    // The decoder ignores bit 31 of a JEntry; depth still counts through it.
    let mut masked = jsonb::parse_owned_jsonb(b"[[]]").unwrap().to_vec();
    masked[4] |= 0x80;
    assert_eq!(raw_bytes(&masked), masked);
    assert_eq!(as_member(&masked), "[[[]]]");
    let mut out = Vec::new();
    write_jsonb_to(&mut out, |w| {
        wrap_in_arrays(w, 510, &|w| w.raw(RawJsonb::new(&masked)))
    })
    .unwrap();
    let err = write_jsonb_to(&mut out, |w| {
        wrap_in_arrays(w, 511, &|w| w.raw(RawJsonb::new(&masked)))
    });
    assert_eq!(err, Err(Error::RecursionLimitExceeded));

    // A legacy container entry wrapping a scalar header, which no encoder writes.
    let legacy = words(&[ARRAY, 0x5000_0009, SCALAR, STRING], b"a");
    assert_eq!(as_member(&legacy), r#"[["a"]]"#);

    // Trailing bytes are tolerated: a scalar keeps only its payload, while a
    // container is copied whole and reads back the same.
    let scalar = words(&[SCALAR, STRING], b"a");
    let mut trailing = scalar.clone();
    trailing.extend_from_slice(b"XYZ");
    assert_eq!(raw_bytes(&trailing), scalar);
    let array = words(&[ARRAY, STRING], b"a");
    let mut trailing = array.clone();
    trailing.extend_from_slice(b"XYZ");
    assert_eq!(raw_bytes(&trailing), trailing);
    assert_eq!(as_member(&trailing), as_member(&array));
}

#[test]
fn rollback_preserves_preceding_rows_and_allows_appending() {
    let mut out = Vec::new();
    write_jsonb_to(&mut out, |w| w.string("first row")).unwrap();
    let prefix = out.clone();
    let template =
        ObjectTemplate::try_new(["a", "b"].into_iter(), DuplicateKeyPolicy::Reject).unwrap();
    let err = write_jsonb_to(&mut out, |w| {
        w.object_with_template(&template, |i, w| {
            if i == 0 {
                w.string("this field was already written")
            } else {
                w.array(2, |i, w| {
                    w.string("this payload was already written too")?;
                    if i == 1 {
                        Err(Error::InvalidCast)
                    } else {
                        Ok(())
                    }
                })
            }
        })
    });
    assert_eq!(err, Err(Error::InvalidCast));
    assert_eq!(out, prefix);
    write_jsonb_to(&mut out, |w| w.boolean(false)).unwrap();
    assert_eq!(&out[..prefix.len()], prefix);
    assert_eq!(
        &out[prefix.len()..],
        jsonb::parse_owned_jsonb(b"false").unwrap().as_ref()
    );
}

#[test]
fn writer_misuse_is_reported_separately_from_invalid_data() {
    type Write<'a> = &'a dyn Fn(&mut ValueWriter<'_>) -> Result<(), Error>;
    let template = ObjectTemplate::try_new(["a"].into_iter(), DuplicateKeyPolicy::Reject).unwrap();
    let mut out = b"prefix".to_vec();
    let writes_nothing: [Write; 4] = [
        &|_| Ok(()),
        &|w| w.array(1, |_, _| Ok(())),
        &|w| {
            w.object(1, |object| {
                object.key("a")?;
                object.value(|_| Ok(()))
            })
        },
        &|w| w.object_with_template(&template, |_, _| Ok(())),
    ];
    for write in writes_nothing {
        assert_eq!(
            write_jsonb_to(&mut out, write),
            Err(Error::InvalidWriterUsage)
        );
        assert_eq!(out, b"prefix");
    }

    let writes_twice: [Write; 2] = [
        &|w| {
            w.null()?;
            w.string("again")
        },
        &|w| {
            w.array(1, |_, item| {
                item.int64(1)?;
                item.raw(RawJsonb::new(JSONB_NULL))
            })
        },
    ];
    for write in writes_twice {
        assert_eq!(
            write_jsonb_to(&mut out, write),
            Err(Error::InvalidWriterUsage)
        );
        assert_eq!(out, b"prefix");
    }

    // An unknown container header is still a data error.
    let err = write_jsonb_to(&mut out, |w| w.raw(RawJsonb::new(&[0xE0, 0, 0, 0])));
    assert_eq!(err, Err(Error::InvalidJsonb));
    assert_eq!(out, b"prefix");
}

#[test]
fn rejected_member_can_be_retried_even_after_writing() {
    let expected = jsonb::parse_value(br#"{"a":"right","b":null}"#).unwrap();
    assert_matches_value(&expected, |w| {
        let bad = w.array(1, |_, _| Ok(()));
        assert_eq!(bad, Err(Error::InvalidWriterUsage));
        w.object(2, |object| {
            object.key("a")?;
            object.key("b")?;
            let bad = object.value(|w| {
                w.string("wrong")?;
                Err(Error::InvalidCast)
            });
            assert_eq!(bad, Err(Error::InvalidCast));
            object.value(|w| w.string("right"))?;
            object.value(|w| w.null())
        })
    });
}

#[test]
fn incomplete_objects_and_invalid_decimals_roll_back() {
    let mut out = b"prefix".to_vec();
    let err = write_jsonb_to(&mut out, |w| {
        w.object(2, |o| {
            o.key("a")?;
            o.key("a")
        })
    });
    assert_eq!(err, Err(Error::ObjectDuplicateKey));
    let err = write_jsonb_to(&mut out, |w| {
        w.object(2, |o| {
            o.key("b")?;
            o.key("a")
        })
    });
    assert_eq!(err, Err(Error::InvalidObject));
    let err = write_jsonb_to(&mut out, |w| {
        w.object(1, |o| {
            o.key("a")?;
            Ok(())
        })
    });
    assert_eq!(err, Err(Error::InvalidObject));
    let err = write_jsonb_to(&mut out, |w| w.object(1, |o| o.value(|w| w.null())));
    assert_eq!(err, Err(Error::InvalidObject));
    let err = write_jsonb_to(&mut out, |w| w.object(0, |o| o.key("extra")));
    assert_eq!(err, Err(Error::InvalidObject));
    let err = write_jsonb_to(&mut out, |w| w.object(0, |o| o.value(|w| w.null())));
    assert_eq!(err, Err(Error::InvalidObject));
    for err in [
        write_jsonb_to(&mut out, |w| w.decimal64(19, 1)),
        write_jsonb_to(&mut out, |w| w.decimal128(39, 1)),
        write_jsonb_to(&mut out, |w| w.decimal256(77, i256::ONE)),
    ] {
        assert_eq!(err, Err(Error::InvalidJsonbNumber));
    }
    assert_eq!(out, b"prefix");
}

#[test]
fn oversized_count_does_not_call_member_callbacks() {
    let mut out = b"prefix".to_vec();
    let limit = 1 << 29;
    let err = write_jsonb_to(&mut out, |w| {
        w.array(limit, |_, _| unreachable!("oversized array"))
    });
    assert_eq!(err, Err(Error::ValueTooLarge));
    let err = write_jsonb_to(&mut out, |w| {
        w.object(limit, |_| unreachable!("oversized object"))
    });
    assert_eq!(err, Err(Error::ValueTooLarge));
    assert_eq!(out, b"prefix");
}

#[test]
#[ignore = "uses about 512 MiB for the JEntry length boundary"]
fn jentry_length_limit_does_not_apply_to_the_root_container() {
    let limit = 1 << 28;
    let text = "a".repeat(limit);
    // One string entry and the array header take eight bytes, so the whole
    // array is too large for a member JEntry, but legal as a root.
    let item = &text[..limit - 8];
    let mut out = Vec::with_capacity(limit + 16);
    write_jsonb_to(&mut out, |w| w.array(1, |_, child| child.string(item))).unwrap();
    assert_eq!(out.len(), limit);
    let mut prefix = b"prefix".to_vec();
    let err = write_jsonb_to(&mut prefix, |w| {
        w.array(1, |_, child| child.raw(RawJsonb::new(&out)))
    });
    assert_eq!(err, Err(Error::ValueTooLarge));
    assert_eq!(prefix, b"prefix");

    out.clear();
    out.extend_from_slice(b"prefix");
    let err = write_jsonb_to(&mut out, |w| {
        w.array(1, |_, child| child.array(1, |_, child| child.string(item)))
    });
    assert_eq!(err, Err(Error::ValueTooLarge));
    assert_eq!(out, b"prefix");
    assert_eq!(
        write_jsonb_to(&mut out, |w| w.string(&text)),
        Err(Error::ValueTooLarge)
    );
    assert_eq!(
        write_jsonb_to(&mut out, |w| w.binary(&text.as_bytes()[..limit - 1])),
        Err(Error::ValueTooLarge)
    );
    assert_eq!(out, b"prefix");
}

#[test]
fn raw_structure_errors_roll_back_without_reading_the_next_member() {
    let mut out = b"prefix".to_vec();
    let invalid: &[(&[u32], Error)] = &[
        (&[], Error::InvalidEOF),
        // A scalar string missing its payload.
        (&[0x20000000, 0x10000001], Error::InvalidJsonb),
        // An invalid JEntry type.
        (&[0x20000000, 0x70000000], Error::InvalidJsonb),
        // An object key that is not a string.
        (&[0x40000001, 0x00000000, 0x00000000], Error::InvalidJsonb),
        // The first array's missing string must not borrow bytes from the next member.
        (
            &[
                0x80000002, 0x50000008, 0x10000001, 0x80000001, 0x10000001, 0x78000000,
            ],
            Error::InvalidJsonb,
        ),
        // A boolean with a payload.
        (
            &[0x80000001, 0x30000001, 0x78000000],
            Error::InvalidJsonbJEntry,
        ),
    ];
    for (raw, expected) in invalid {
        let bytes = words(raw, b"");
        assert_eq!(
            write_jsonb_to(&mut out, |w| w.raw(RawJsonb::new(&bytes))).as_ref(),
            Err(expected),
            "{raw:x?}"
        );
        assert_eq!(
            write_jsonb_to(&mut out, |w| w.array(2, |i, child| {
                if i == 0 {
                    child.string("first payload")
                } else {
                    child.raw(RawJsonb::new(&bytes))
                }
            }))
            .as_ref(),
            Err(expected),
            "{raw:x?}"
        );
        assert_eq!(out, b"prefix");
    }
}

#[test]
fn depth_limit_counts_generated_and_raw_containers() {
    // 512 generated arrays fit; a 513th level does not.
    let mut expected = jsonb::parse_owned_jsonb(b"[]").unwrap();
    for _ in 1..512 {
        expected = OwnedJsonb::build_array([expected.as_raw()]).unwrap();
    }
    let empty_array = |w: &mut ValueWriter<'_>| w.array(0, |_, _| unreachable!("empty array"));
    let mut out = Vec::new();
    write_jsonb_to(&mut out, |w| wrap_in_arrays(w, 511, &empty_array)).unwrap();
    assert_eq!(out, expected.as_ref());
    let err = write_jsonb_to(&mut out, |w| wrap_in_arrays(w, 512, &empty_array));
    assert_eq!(err, Err(Error::RecursionLimitExceeded));
    assert_eq!(out, expected.as_ref());

    // Raw arrays and objects each use a level; scalars do not. Embedding a raw
    // value adds its levels to those of the containers around it.
    let null = RawJsonb::new(JSONB_NULL);
    let wrap = |raw: &OwnedJsonb, level: usize| {
        if level % 2 == 0 {
            OwnedJsonb::build_object([("abc", raw.as_raw())]).unwrap()
        } else {
            OwnedJsonb::build_array([null, raw.as_raw()]).unwrap()
        }
    };
    let mut raw_511 = OwnedJsonb::build_object([("leaf", null)]).unwrap();
    for level in 1..511 {
        raw_511 = wrap(&raw_511, level);
    }
    let raw_512 = wrap(&raw_511, 511);
    let (raw_511, raw_512) = (raw_511.as_raw(), raw_512.as_raw());
    out.clear();
    write_jsonb_to(&mut out, |w| w.raw(raw_512)).unwrap();
    assert_eq!(out, raw_512.as_ref());
    out.clear();
    write_jsonb_to(&mut out, |w| wrap_in_arrays(w, 1, &|w| w.raw(raw_511))).unwrap();
    assert_eq!(out, OwnedJsonb::build_array([raw_511]).unwrap().as_ref());
    type Write<'a> = &'a dyn Fn(&mut ValueWriter<'_>) -> Result<(), Error>;
    let template =
        ObjectTemplate::try_new(["value"].into_iter(), DuplicateKeyPolicy::Reject).unwrap();
    let too_deep: [Write; 2] = [&|w| wrap_in_arrays(w, 1, &|w| w.raw(raw_512)), &|w| {
        w.object_with_template(&template, |_, child| child.raw(raw_512))
    }];
    for write in too_deep {
        out = b"prefix".to_vec();
        assert_eq!(
            write_jsonb_to(&mut out, write),
            Err(Error::RecursionLimitExceeded)
        );
        assert_eq!(out, b"prefix");
    }
}

#[test]
#[cfg(panic = "unwind")]
fn unwind_rolls_back() {
    use std::panic::catch_unwind;
    use std::panic::AssertUnwindSafe;

    let mut out = b"prefix".to_vec();
    let result = catch_unwind(AssertUnwindSafe(|| {
        let _ = write_jsonb_to(&mut out, |w| {
            w.array(2, |i, child| {
                assert_eq!(i, 0, "simulated callback panic");
                child.string("already written")
            })
        });
    }));
    assert!(result.is_err());
    assert_eq!(out, b"prefix");
}
