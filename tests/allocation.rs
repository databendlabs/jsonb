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

//! Checks that work on untrusted input allocates in proportion to the input,
//! not to the lengths it claims or to how often a value is reused. This is a
//! separate test binary because it installs a global allocator that records
//! allocation sizes.

use std::alloc::GlobalAlloc;
use std::alloc::Layout;
use std::alloc::System;
use std::cell::Cell;

use jsonb::jsonpath::parse_json_path;
use jsonb::*;

struct RecordSizes;

thread_local! {
    // Per thread, so tests running in parallel do not see each other's
    // allocations. Constant-initialized cells never allocate themselves.
    static LARGEST: Cell<usize> = const { Cell::new(0) };
    static TOTAL: Cell<usize> = const { Cell::new(0) };
    static COUNT: Cell<usize> = const { Cell::new(0) };
}

// SAFETY: forwards every call to `System` unchanged; it only records sizes.
unsafe impl GlobalAlloc for RecordSizes {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let size = layout.size();
        LARGEST.with(|largest| largest.set(largest.get().max(size)));
        TOTAL.with(|total| total.set(total.get() + size));
        COUNT.with(|count| count.set(count.get() + 1));
        // SAFETY: the caller upholds `GlobalAlloc::alloc`'s contract.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: `ptr` was allocated by `System` with this `layout`.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: RecordSizes = RecordSizes;

/// Runs `f` and returns the largest single allocation it made.
fn largest_allocation(f: impl FnOnce()) -> usize {
    LARGEST.with(|largest| largest.set(0));
    f();
    LARGEST.with(Cell::get)
}

/// Runs `f` and returns how many allocations it made. A reallocation counts
/// as one, as `GlobalAlloc::realloc` allocates through `alloc`.
fn allocation_count(f: impl FnOnce()) -> usize {
    COUNT.with(|count| count.set(0));
    f();
    COUNT.with(Cell::get)
}

/// Runs `f` and returns the total size of the allocations it made.
fn total_allocation(f: impl FnOnce()) -> usize {
    TOTAL.with(|total| total.set(0));
    f();
    TOTAL.with(Cell::get)
}

#[test]
fn parsing_an_empty_array_needs_no_heap_allocation() {
    let total = total_allocation(|| {
        assert!(matches!(parse_value(b"[]").unwrap(), Value::Array(v) if v.is_empty()));
    });
    assert_eq!(total, 0);
}

#[test]
fn parsing_simple_escapes_allocates_only_the_decoded_string() {
    let total = total_allocation(|| {
        let value = parse_value(br#""abc\nxyz""#).unwrap();
        assert!(matches!(value, Value::String(s) if s == "abc\nxyz"));
    });
    assert_eq!(total, "abc\nxyz".len());
}

#[test]
fn claimed_lengths_do_not_size_allocations() {
    // JSON text read as JSONB: `[` is an object header claiming about 457
    // million entries, which used to reserve 7.3 GB before reading any of them
    // (found in review). The binary headers claim 2^29 - 1 entries.
    let inputs: [&[u8]; 5] = [
        b"[1,2,3]",
        br#"["a",{"b":null}]"#,
        br#""hello world""#,
        &0x9FFF_FFFF_u32.to_be_bytes(),
        &0x5FFF_FFFF_u32.to_be_bytes(),
    ];
    for input in inputs {
        let raw = RawJsonb::new(input);
        let largest = largest_allocation(|| {
            let _ = from_slice(input);
            let _ = raw.to_value();
            let _ = raw.to_string();
            let _ = from_raw_jsonb::<serde_json::Value>(&raw);
            let _ = serde_json::to_string(&raw);
            let _ = (raw.array_length(), raw.object_keys(), raw.array_values());
            let _ = (
                raw.object_each(),
                raw.strip_nulls(),
                raw.convert_to_comparable(),
            );
        });
        assert!(largest < 64 * 1024, "{input:?}: allocated {largest} bytes");
    }

    // Text that is not valid JSONB still parses as JSON text.
    assert_eq!(from_slice(b"[1,2,3]").unwrap().to_string(), "[1,2,3]");
}

#[test]
fn json_path_comparisons_do_not_copy_literals() {
    // A 100 KiB literal with an escape is stored as an owned string. Every
    // comparison used to clone it, so comparing 2000 strings against it
    // allocated about 200 to 600 MiB, outside the copy budget (found in review).
    let doc: OwnedJsonb = format!("[{}]", vec![r#""x""#; 2000].join(","))
        .parse()
        .unwrap();
    let literal = format!(r"\n{}", "a".repeat(100 * 1024));
    for path in [
        format!(r#"$[*] ? (@ == "{literal}")"#),
        format!(r#"$[*] ? (@ starts with "{literal}")"#),
        format!(r#"$ ? ($[*] == "{literal}")"#),
    ] {
        let path = parse_json_path(path.as_bytes()).unwrap();
        let mut selected = None;
        let total = total_allocation(|| {
            selected = Some(doc.as_raw().select_by_path(&path).map(|v| v.len()));
        });
        assert_eq!(selected, Some(Ok(0)));
        assert!(total < 1024 * 1024, "allocated {total} bytes");
    }
}

#[test]
#[cfg(feature = "databend")]
fn streaming_writer_needs_no_intermediate_allocations() {
    let raw = parse_owned_jsonb(br#"[{"id":7},"nested"]"#).unwrap();
    let template =
        ObjectTemplate::try_new(["id", "members"].into_iter(), DuplicateKeyPolicy::Reject).unwrap();
    let mut out = Vec::with_capacity(192 * 1000);
    let total = total_allocation(|| {
        for id in 0..1000 {
            write_jsonb_to(&mut out, |row| {
                row.object_with_template(&template, |i, field| {
                    if i == 0 {
                        field.number(Number::UInt64(id))
                    } else {
                        field.array(2, |j, member| match j {
                            0 => member.raw(raw.as_raw()),
                            _ => member.object_from_sorted_keys(
                                ["a", "a", "b"].into_iter(),
                                DuplicateKeyPolicy::KeepLast,
                                |k, value| value.uint64(k as u64),
                            ),
                        })
                    }
                })
            })
            .unwrap();
        }
    });
    assert!(!out.is_empty());
    assert_eq!(total, 0, "allocated {total} bytes");
}

#[test]
fn appending_lookups_need_no_allocations() {
    use jsonb::keypath::KeyPath;

    let doc = parse_owned_jsonb(br#"{"a":{"b":"x","c":[1,2]}}"#).unwrap();
    let raw = doc.as_raw();
    let path = parse_json_path(b"$.a.b").unwrap();
    let keypath = [
        KeyPath::Name("a".into()),
        KeyPath::Name("c".into()),
        KeyPath::Index(-1),
    ];
    let mut out = Vec::with_capacity(4096);
    let total = total_allocation(|| {
        for _ in 0..10 {
            assert_eq!(raw.select_value_by_path_to(&path, &mut out), Ok(true));
            assert_eq!(raw.get_by_name_to("a", false, &mut out), Ok(true));
            assert_eq!(raw.get_by_keypath_to(keypath.iter(), &mut out), Ok(true));
        }
    });
    assert!(!out.is_empty());
    assert_eq!(total, 0, "allocated {total} bytes");
}

#[test]
fn appending_members_needs_no_allocations() {
    let array = parse_owned_jsonb(br#"[1,"x",[true],{"a":null}]"#).unwrap();
    let object = parse_owned_jsonb(br#"{"a":1,"b":"x","c":[true]}"#).unwrap();
    let mut out = Vec::with_capacity(4096);
    let mut ends = Vec::with_capacity(256);
    let total = total_allocation(|| {
        for _ in 0..10 {
            let len = array
                .as_raw()
                .array_values_to(&mut out, |end| ends.push(end));
            assert_eq!(len, Ok(Some(4)));
            let len = object.as_raw().object_each_to(&mut out, |key, end| {
                assert!(!key.is_empty());
                ends.push(end);
            });
            assert_eq!(len, Ok(Some(3)));
        }
    });
    assert_eq!(ends.len(), 70);
    assert_eq!(total, 0, "allocated {total} bytes");
}

#[test]
fn built_containers_are_allocated_once() {
    // Strings long enough that the output is the largest allocation, larger
    // than the collected members.
    let values: Vec<OwnedJsonb> = (0..1000)
        .map(|i| format!("\"{i:0>100}\"").parse().unwrap())
        .collect();
    let keys: Vec<String> = (0..values.len()).map(|i| format!("key_{i:04}")).collect();

    let mut array = OwnedJsonb::new(Vec::new());
    let count = allocation_count(|| {
        let largest = largest_allocation(|| {
            array = OwnedJsonb::build_array(values.iter().map(|v| v.as_raw())).unwrap();
        });
        // The output was never regrown: its one buffer is exactly its size.
        assert_eq!(largest, array.len());
    });
    // The collected members, and the output.
    assert_eq!(count, 2);
    assert_eq!(array.as_raw().array_length(), Ok(Some(values.len())));

    let mut object = OwnedJsonb::new(Vec::new());
    let largest = largest_allocation(|| {
        object = OwnedJsonb::build_object(
            keys.iter()
                .zip(&values)
                .map(|(k, v)| (k.as_str(), v.as_raw())),
        )
        .unwrap();
    });
    assert_eq!(largest, object.len());
    let value = object.as_raw().get_by_name("key_0999", false).unwrap();
    assert_eq!(
        value.map(|v| v.to_vec()),
        Some(values[999].as_ref().to_vec())
    );
}

#[test]
fn oversized_binary_values_fail_before_copying() {
    // A binary payload is a type byte and the bytes, so `2^28 - 1` bytes need
    // a 2^28-byte payload, one more than the length field holds. The encoder
    // used to copy them into the output before checking the length.
    let big = vec![0u8; (1 << 28) - 1];
    let value = Value::Binary(&big);
    let largest = largest_allocation(|| {
        assert_eq!(value.to_vec().err(), Some(Error::ValueTooLarge));
    });
    assert!(largest < 1 << 20, "allocated {largest} bytes");
}
