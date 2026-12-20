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

//! Inputs for the tests: values of every kind, and bytes that no encoder
//! writes.

use std::borrow::Cow;

use ethnum::i256;
use jsonb::Date;
use jsonb::Decimal128;
use jsonb::Decimal256;
use jsonb::Decimal64;
use jsonb::Interval;
use jsonb::Number;
use jsonb::Object;
use jsonb::Timestamp;
use jsonb::TimestampNtz;
use jsonb::TimestampTz;
use jsonb::Value;

/// A small deterministic generator, so that a failure can be run again.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

const KEYS: [&str; 10] = [
    "", "a", "b", "ab", "a.b", "k1", "k2", "中", "key", "long_key",
];

fn scalar(rng: &mut Rng) -> Value<'static> {
    let n = rng.next() as i64 >> rng.below(64);
    match rng.below(20) {
        0 => Value::Null,
        1 => Value::Bool(n & 1 == 0),
        2 => Value::Number(Number::UInt64(n as u64 >> 1)),
        3 => Value::Number(Number::Int64(n)),
        4 => Value::Number(Number::UInt64(0)),
        5 => Value::Number(Number::Float64(n as f64 / 7.0)),
        6 => Value::Number(Number::Float64([f64::NAN, f64::INFINITY][rng.below(2)])),
        7 => Value::Number(Number::Decimal64(Decimal64 {
            scale: 2,
            value: n >> 8,
        })),
        8 => Value::Number(Number::Decimal128(Decimal128 {
            scale: 3,
            value: i128::from(n) << 40,
        })),
        9 => Value::Number(Number::Decimal256(Decimal256 {
            scale: 4,
            value: i256::from(n) << 130,
        })),
        10 => Value::Binary(&b"\x00\xffbin"[..rng.below(6)]),
        11 => Value::Date(Date { value: n as i32 }),
        12 => Value::Timestamp(Timestamp { value: n }),
        13 => Value::TimestampNtz(TimestampNtz { value: n }),
        14 => Value::TimestampTz(TimestampTz {
            offset: 3600 * (rng.below(24) as i32 - 12) + rng.below(2) as i32,
            value: n,
        }),
        15 => Value::Interval(Interval {
            months: n as i32,
            days: 3,
            micros: n,
        }),
        16 => Value::String(Cow::Borrowed("")),
        17 => Value::String(Cow::Borrowed("中文 é")),
        _ => Value::String(Cow::Owned("x".repeat(rng.below(40)))),
    }
}

/// A value nested at `depth`: objects and arrays of up to 5 values, some of
/// them empty, down to 5 levels.
pub fn value(rng: &mut Rng, depth: usize) -> Value<'static> {
    let kinds = if depth >= 5 { 2 } else { 5 };
    match rng.below(kinds) {
        0 | 1 => scalar(rng),
        2 => {
            let len = rng.below(6);
            Value::Array((0..len).map(|_| value(rng, depth + 1)).collect())
        }
        _ => {
            let mut object = Object::new();
            for _ in 0..rng.below(6) {
                object.insert(
                    KEYS[rng.below(KEYS.len())].to_owned(),
                    value(rng, depth + 1),
                );
            }
            Value::Object(object)
        }
    }
}

/// An object, as most documents are.
pub fn document(rng: &mut Rng) -> Vec<u8> {
    let mut object = Object::new();
    for _ in 0..1 + rng.below(6) {
        object.insert(KEYS[rng.below(KEYS.len())].to_owned(), value(rng, 1));
    }
    Value::Object(object).to_vec().unwrap()
}

/// Changes `bytes` into what may not be JSONB: cuts them short, or changes
/// a byte, or a bit of one of the first words.
pub fn damage(rng: &mut Rng, bytes: &mut Vec<u8>) {
    if bytes.is_empty() {
        return;
    }
    match rng.below(4) {
        0 => bytes.truncate(rng.below(bytes.len() + 1)),
        1 => {
            let at = rng.below(bytes.len());
            bytes[at] = rng.next() as u8;
        }
        2 => {
            let at = rng.below(bytes.len().min(48));
            bytes[at] ^= 1 << rng.below(8);
        }
        _ => {
            let at = rng.below(bytes.len());
            bytes[at] ^= 1 << rng.below(8);
        }
    }
}

/// JSONB bytes from the words of the headers and the `JEntry`s, followed by
/// the payloads.
pub fn jsonb(words: &[u32], payload: &[u8]) -> Vec<u8> {
    let mut bytes: Vec<u8> = words.iter().flat_map(|w| w.to_be_bytes()).collect();
    bytes.extend_from_slice(payload);
    bytes
}
