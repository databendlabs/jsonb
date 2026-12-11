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

use std::fs;
use std::io::Read;

use std::hint::black_box;

use criterion::{criterion_group, criterion_main, BatchSize, BenchmarkId, Criterion, Throughput};

fn parse_jsonb(data: &[u8]) {
    let v: jsonb::OwnedJsonb = jsonb::parse_owned_jsonb(data).unwrap();
    black_box(v);
}

fn parse_jsonb_with_buf(data: &[u8], buf: &mut Vec<u8>) {
    buf.clear();
    jsonb::parse_owned_jsonb_with_buf(data, buf).unwrap();
    black_box(&buf);
}

fn parse_jsonb_standard(data: &[u8]) {
    let v: jsonb::OwnedJsonb = jsonb::ParseOptions::new()
        .standard_mode(true)
        .parse_owned_jsonb(data)
        .unwrap();
    black_box(v);
}

fn parse_jsonb_standard_with_buf(data: &[u8], buf: &mut Vec<u8>) {
    buf.clear();
    jsonb::ParseOptions::new()
        .standard_mode(true)
        .parse_owned_jsonb_with_buf(data, buf)
        .unwrap();
    black_box(&buf);
}

fn parse_jsonb_value(data: &[u8]) {
    let v = jsonb::parse_value(data).unwrap();
    black_box(v);
}

fn parse_serde_json(data: &[u8]) {
    let v: serde_json::Value = serde_json::from_slice(data).unwrap();
    black_box(v);
}

fn parse_json_deserializer(data: &[u8]) {
    let v: json_deserializer::Value = json_deserializer::parse(data).unwrap();
    black_box(v);
}

fn parse_simd_json(data: &mut [u8]) {
    let v = simd_json::to_borrowed_value(data).unwrap();
    black_box(v);
}

fn parse_sonic_rs(data: &[u8]) {
    let v: sonic_rs::Value = sonic_rs::from_slice(data).unwrap();
    black_box(v);
}

fn read(file: &str) -> Vec<u8> {
    let mut f = fs::File::open(file).unwrap();
    let mut data = vec![];
    f.read_to_end(&mut data).unwrap();
    data
}

fn compact_object() -> Vec<u8> {
    let mut s = String::from("{");
    for i in 0..96 {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&format!(
            r#""key_{i}":{{"id":{i},"name":"item-{i}","active":{},"values":[1,2,3,4]}}"#,
            i % 2 == 0
        ));
    }
    s.push('}');
    s.into_bytes()
}

fn pretty_object() -> Vec<u8> {
    let mut s = String::from("{\n");
    for i in 0..96 {
        if i > 0 {
            s.push_str(",\n");
        }
        s.push_str(&format!(
            "  \"key_{i}\": {{\n    \"id\": {i},\n    \"name\": \"item-{i}\",\n    \"active\": {},\n    \"values\": [1, 2, 3, 4]\n  }}",
            i % 2 == 0
        ));
    }
    s.push_str("\n}");
    s.into_bytes()
}

fn large_array() -> Vec<u8> {
    let mut s = String::from("[");
    for i in 0..4096 {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&(i * 17).to_string());
    }
    s.push(']');
    s.into_bytes()
}

fn large_string() -> Vec<u8> {
    let payload = "abcdefghijklmnopqrstuvwxyz0123456789".repeat(1024);
    format!(r#"{{"payload":"{payload}"}}"#).into_bytes()
}

fn escaped_string() -> Vec<u8> {
    let mut payload = String::new();
    for i in 0..1024 {
        payload.push_str(r#"line\n\t\"quoted\"\\slash\u0041"#);
        payload.push_str(&i.to_string());
    }
    format!(r#"{{"payload":"{payload}"}}"#).into_bytes()
}

fn decimal_heavy() -> Vec<u8> {
    let mut s = String::from("[");
    for i in 0..512 {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&format!("{i}.12345678901234567890123456789012345678"));
    }
    s.push(']');
    s.into_bytes()
}

fn extended_json5_like() -> Vec<u8> {
    let mut s = String::from("{");
    for i in 0..128 {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&format!(
            "key_{i}: {{hex: 0x{:x}, single: 'value-{i}', plus: +{i}, sparse: [1,,3,]}}",
            i * 31
        ));
    }
    s.push('}');
    s.into_bytes()
}

fn deep_nested() -> Vec<u8> {
    let depth = 256;
    format!(
        "{}{}{}",
        r#"{"a":["#.repeat(depth),
        r#""leaf""#,
        "]}".repeat(depth)
    )
    .into_bytes()
}

/// Short documents like table rows, each parsed by its own call.
fn short_documents() -> Vec<Vec<u8>> {
    (0..1024)
        .map(|i| {
            format!(
                r#"{{"id":{i},"name":"user-{i}","tags":["a","b"],"score":{}.5,"active":{}}}"#,
                i % 100,
                i % 2 == 0
            )
            .into_bytes()
        })
        .collect()
}

fn synthetic_standard_cases() -> Vec<(&'static str, Vec<u8>)> {
    vec![
        ("compact_object", compact_object()),
        ("pretty_object", pretty_object()),
        ("large_array", large_array()),
        ("large_string", large_string()),
        ("escaped_string", escaped_string()),
        ("decimal_heavy", decimal_heavy()),
    ]
}

fn synthetic_extended_cases() -> Vec<(&'static str, Vec<u8>)> {
    vec![
        ("compact_object", compact_object()),
        ("pretty_object", pretty_object()),
        ("large_array", large_array()),
        ("large_string", large_string()),
        ("escaped_string", escaped_string()),
        ("decimal_heavy", decimal_heavy()),
        ("json5_like", extended_json5_like()),
    ]
}

fn bench_file_inputs(c: &mut Criterion) {
    let paths = fs::read_dir("./data/").unwrap();
    for path in paths {
        let file = format!("{}", path.unwrap().path().display());
        let bytes = read(&file);
        let mut group = c.benchmark_group(format!("parser/file/{file}"));
        group.throughput(Throughput::Bytes(bytes.len() as u64));

        group.bench_function("jsonb_owned", |b| b.iter(|| parse_jsonb(&bytes)));

        group.bench_function("jsonb_owned_with_buf", |b| {
            let mut buf = Vec::with_capacity(bytes.len());
            b.iter(|| parse_jsonb_with_buf(&bytes, &mut buf))
        });

        group.bench_function("jsonb_standard_owned", |b| {
            b.iter(|| parse_jsonb_standard(&bytes))
        });

        group.bench_function("jsonb_standard_owned_with_buf", |b| {
            let mut buf = Vec::with_capacity(bytes.len());
            b.iter(|| parse_jsonb_standard_with_buf(&bytes, &mut buf))
        });

        group.bench_function("jsonb_value", |b| b.iter(|| parse_jsonb_value(&bytes)));
        group.bench_function("serde_json", |b| b.iter(|| parse_serde_json(&bytes)));
        group.bench_function("sonic_rs", |b| b.iter(|| parse_sonic_rs(&bytes)));

        group.bench_function("json_deserializer", |b| {
            b.iter(|| parse_json_deserializer(&bytes))
        });

        let bytes = bytes.clone();
        group.bench_function("simd_json", move |b| {
            b.iter_batched(
                || bytes.clone(),
                |mut data| parse_simd_json(&mut data),
                BatchSize::SmallInput,
            )
        });
        group.finish();
    }
}

fn bench_synthetic_standard_inputs(c: &mut Criterion) {
    let mut group = c.benchmark_group("parser/synthetic_standard");
    for (name, bytes) in synthetic_standard_cases() {
        group.throughput(Throughput::Bytes(bytes.len() as u64));

        group.bench_with_input(BenchmarkId::new("jsonb_owned", name), &bytes, |b, data| {
            b.iter(|| parse_jsonb(data))
        });

        group.bench_with_input(BenchmarkId::new("jsonb_value", name), &bytes, |b, data| {
            b.iter(|| parse_jsonb_value(data))
        });

        group.bench_with_input(
            BenchmarkId::new("jsonb_owned_with_buf", name),
            &bytes,
            |b, data| {
                let mut buf = Vec::with_capacity(data.len());
                b.iter(|| parse_jsonb_with_buf(data, &mut buf))
            },
        );

        group.bench_with_input(
            BenchmarkId::new("jsonb_standard_owned", name),
            &bytes,
            |b, data| b.iter(|| parse_jsonb_standard(data)),
        );

        group.bench_with_input(
            BenchmarkId::new("jsonb_standard_owned_with_buf", name),
            &bytes,
            |b, data| {
                let mut buf = Vec::with_capacity(data.len());
                b.iter(|| parse_jsonb_standard_with_buf(data, &mut buf))
            },
        );

        group.bench_with_input(BenchmarkId::new("serde_json", name), &bytes, |b, data| {
            b.iter(|| parse_serde_json(data))
        });

        group.bench_with_input(BenchmarkId::new("sonic_rs", name), &bytes, |b, data| {
            b.iter(|| parse_sonic_rs(data))
        });

        group.bench_with_input(
            BenchmarkId::new("json_deserializer", name),
            &bytes,
            |b, data| b.iter(|| parse_json_deserializer(data)),
        );

        group.bench_with_input(BenchmarkId::new("simd_json", name), &bytes, |b, data| {
            b.iter_batched(
                || data.clone(),
                |mut data| parse_simd_json(&mut data),
                BatchSize::SmallInput,
            )
        });
    }
    group.finish();
}

fn bench_synthetic_extended_inputs(c: &mut Criterion) {
    let mut group = c.benchmark_group("parser/synthetic_extended");
    for (name, bytes) in synthetic_extended_cases() {
        group.throughput(Throughput::Bytes(bytes.len() as u64));

        group.bench_with_input(BenchmarkId::new("jsonb_owned", name), &bytes, |b, data| {
            b.iter(|| parse_jsonb(data))
        });

        group.bench_with_input(BenchmarkId::new("jsonb_value", name), &bytes, |b, data| {
            b.iter(|| parse_jsonb_value(data))
        });

        group.bench_with_input(
            BenchmarkId::new("jsonb_owned_with_buf", name),
            &bytes,
            |b, data| {
                let mut buf = Vec::with_capacity(data.len());
                b.iter(|| parse_jsonb_with_buf(data, &mut buf))
            },
        );
    }
    group.finish();
}

/// Only jsonb, as other parsers limit nesting to fewer levels.
fn bench_deep_nested(c: &mut Criterion) {
    let bytes = deep_nested();
    let mut group = c.benchmark_group("parser/deep_nested");
    group.throughput(Throughput::Bytes(bytes.len() as u64));
    group.bench_function("jsonb_owned", |b| b.iter(|| parse_jsonb(&bytes)));
    group.bench_function("jsonb_owned_with_buf", |b| {
        let mut buf = Vec::with_capacity(bytes.len());
        b.iter(|| parse_jsonb_with_buf(&bytes, &mut buf))
    });
    group.bench_function("jsonb_value", |b| b.iter(|| parse_jsonb_value(&bytes)));
    group.bench_function("jsonb_standard_owned", |b| {
        b.iter(|| parse_jsonb_standard(&bytes))
    });
    group.finish();
}

/// An array of about 64 KiB of ASCII strings, each `len` bytes long.
fn strings_of_len(len: usize) -> Vec<u8> {
    let text: String = "abcdefghijklmnopqrstuvwxyz0123456789"
        .chars()
        .cycle()
        .take(len)
        .collect();
    let count = (64 * 1024 / (len + 3)).max(1);
    let mut s = String::from("[");
    for i in 0..count {
        if i > 0 {
            s.push(',');
        }
        s.push('"');
        s.push_str(&text);
        s.push('"');
    }
    s.push(']');
    s.into_bytes()
}

/// How the time to scan a string depends on its length.
fn bench_string_lengths(c: &mut Criterion) {
    let mut group = c.benchmark_group("parser/string_length");
    for len in [8, 16, 32, 64, 128, 256, 1024, 8192] {
        let bytes = strings_of_len(len);
        group.throughput(Throughput::Bytes(bytes.len() as u64));
        group.bench_function(format!("jsonb_owned/{len}"), |b| {
            b.iter(|| parse_jsonb(&bytes))
        });
        group.bench_function(format!("sonic_rs/{len}"), |b| {
            b.iter(|| parse_sonic_rs(&bytes))
        });
    }
    group.finish();
}

fn bench_short_documents(c: &mut Criterion) {
    let docs = short_documents();
    let total: usize = docs.iter().map(Vec::len).sum();
    let mut group = c.benchmark_group("parser/short_documents");
    group.throughput(Throughput::Bytes(total as u64));
    group.bench_function("jsonb_owned_with_buf", |b| {
        let mut buf = Vec::with_capacity(total * 2);
        b.iter(|| {
            buf.clear();
            for doc in &docs {
                jsonb::parse_owned_jsonb_with_buf(doc, &mut buf).unwrap();
            }
            black_box(&buf);
        })
    });
    group.bench_function("jsonb_owned", |b| {
        b.iter(|| {
            for doc in &docs {
                black_box(jsonb::parse_owned_jsonb(doc).unwrap());
            }
        })
    });
    group.bench_function("jsonb_value", |b| {
        b.iter(|| {
            for doc in &docs {
                black_box(jsonb::parse_value(doc).unwrap());
            }
        })
    });
    group.bench_function("sonic_rs", |b| {
        b.iter(|| {
            for doc in &docs {
                parse_sonic_rs(doc);
            }
        })
    });
    group.finish();
}

fn add_benchmark(c: &mut Criterion) {
    bench_file_inputs(c);
    bench_synthetic_standard_inputs(c);
    bench_synthetic_extended_inputs(c);
    bench_deep_nested(c);
    bench_string_lengths(c);
    bench_short_documents(c);
}

criterion_group!(benches, add_benchmark);
criterion_main!(benches);
