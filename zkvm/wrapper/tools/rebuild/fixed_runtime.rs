//! Dependency surface for the pinned fixed-column generators, not a prover.
//! Source modules and opcode dispatch are inserted by fixed_generators.py.
#![allow(dead_code, unused_imports)]

extern crate self as clap;
extern crate self as proofman_common;
extern crate self as proofman_fields;
extern crate self as zisk_core;
extern crate self as zisk_precomp_helpers;
extern crate self as zisk_sm_frequent_ops;

use std::any::Any;
use std::fs::OpenOptions;
use std::io::{BufWriter, Seek, SeekFrom, Write};
use std::sync::OnceLock;

const P: u64 = 0xffff_ffff_0000_0001;
static OUTPUT: OnceLock<String> = OnceLock::new();

// Only integer constructors and ZERO are used by the pinned generators. No
// field operation is replaced. Every stored value is checked to be canonical.
#[derive(Clone, Copy, Debug)]
#[repr(transparent)]
pub struct Goldilocks(u64);
pub trait Field: Copy {
    const ZERO: Self;
    fn from_u8(value: u8) -> Self;
    fn from_u32(value: u32) -> Self;
    fn from_u64(value: u64) -> Self;
    fn from_bool(value: bool) -> Self;
}
pub trait PrimeField64: Field { fn as_canonical_u64(&self) -> u64; }
impl Field for Goldilocks {
    const ZERO: Self = Self(0);
    fn from_u8(value: u8) -> Self { Self(value.into()) }
    fn from_u32(value: u32) -> Self { Self(value.into()) }
    fn from_u64(value: u64) -> Self { assert!(value < P); Self(value) }
    fn from_bool(value: bool) -> Self { Self(value.into()) }
}
impl PrimeField64 for Goldilocks {
    fn as_canonical_u64(&self) -> u64 { assert!(self.0 < P); self.0 }
}

// The real entrypoints retain their CLI expressions. This intentionally small
// adapter only supplies the single --output value parsed strictly by main.
pub struct Arg;
impl Arg {
    pub fn new(name: &str) -> Self { assert_eq!(name, "output"); Self }
    pub fn short(self, value: char) -> Self { assert_eq!(value, 'o'); self }
    pub fn long(self, value: &str) -> Self { assert_eq!(value, "output"); self }
    pub fn value_name(self, _: &str) -> Self { self }
    pub fn help(self, _: &str) -> Self { self }
    pub fn default_value(self, _: &str) -> Self { self }
}
pub struct Command;
pub struct Matches;
impl Command {
    pub fn new(_: &str) -> Self { Self }
    pub fn version(self, _: &str) -> Self { self }
    pub fn arg(self, _: Arg) -> Self { self }
    pub fn get_matches(self) -> Matches { Matches }
}
impl Matches {
    pub fn get_one<T: Any>(&self, name: &str) -> Option<&T> {
        assert_eq!(name, "output");
        (OUTPUT.get().unwrap() as &dyn Any).downcast_ref()
    }
}

#[derive(Clone, Debug)]
pub struct FixedColsInfo<F: PrimeField64> {
    name: String,
    lengths: Vec<u64>,
    values: Vec<F>,
}
impl<F: PrimeField64> FixedColsInfo<F> {
    pub fn new(name: &str, lengths: Option<Vec<u64>>, values: Vec<F>) -> Self {
        Self { name: name.to_string(), lengths: lengths.unwrap_or_default(), values }
    }
}

// __GENERATED_MODULES__

fn validate_columns<F: PrimeField64>(air: &str, n: usize, cols: &[FixedColsInfo<F>]) {
    for column in cols {
        assert_eq!(column.values.len(), n);
        assert!(!column.name.contains('\0'));
        assert!(column.lengths.iter().all(|&x| x <= u32::MAX as u64));
    }
    if air == "WriterProbe" { return; }
    let value = |column: usize, row: usize| cols[column].values[row].as_canonical_u64();
    if air == "JumpDestBitmapTable" {
        assert_eq!(n, JUMP_DEST_BITMAP_TABLE_ROWS);
        let names = ["STATE_CDATA4_MEM_LOAD", "BYTES_USED", "BITMAP_BYTE", "STATE_OUT"];
        assert_eq!(cols.len(), names.len());
        for (col, name) in cols.iter().zip(names) {
            assert_eq!(col.name, format!("{air}.{name}"));
            assert!(col.lengths.is_empty());
        }
        for row in 0..n {
            let packed = value(0, row);
            assert!(packed < 1 << 39);
            let state = packed & 63;
            assert!(state <= 33);
            assert_eq!(packed >> 38, u64::from(state < 8));
            for shift in [6, 14, 22, 30] { assert!((packed >> shift) & 255 < 137); }
            assert!(value(1, row) <= 8);
            assert!(value(2, row) <= 255);
            assert!(value(3, row) <= 33);
        }
        return;
    }
    match air {
        "ArithFrops" => validate_frops(air, n, cols, 2_068_210, arith_entry::arith_frops::ArithFrops::get_row,
                         arith_entry::arith_frops::ArithFrops::is_frequent_op),
        "BinaryBasicFrops" => validate_frops(air, n, cols, 18_663_811, basic_entry::binary_basic_frops::BinaryBasicFrops::get_row,
                               basic_entry::binary_basic_frops::BinaryBasicFrops::is_frequent_op),
        "BinaryExtensionFrops" => validate_frops(air, n, cols, 3_528_279, extension_entry::binary_extension_frops::BinaryExtensionFrops::get_row,
                                   extension_entry::binary_extension_frops::BinaryExtensionFrops::is_frequent_op),
        _ => panic!("unexpected AIR {air}"),
    }
}

// Generic function items preserve static dispatch in the complete row check.
fn validate_frops<F, G, I>(air: &str, n: usize, cols: &[FixedColsInfo<F>], expected_rows: usize, get_row: G, is_frequent: I)
where F: PrimeField64, G: Fn(u8, u64, u64) -> usize, I: Fn(u8, u64, u64) -> bool {
    assert_eq!(n, expected_rows);
    assert_eq!(cols.len(), 8);
    let names = ["OP", "A", "A", "B", "B", "C", "C", "FLAG"];
    let lengths = [vec![], vec![0], vec![1], vec![0], vec![1], vec![0], vec![1], vec![]];
    for ((col, name), dimensions) in cols.iter().zip(names).zip(lengths) {
        assert_eq!(col.name, format!("{air}.{name}"));
        assert_eq!(col.lengths, dimensions);
    }
    let value = |column: usize, row: usize| cols[column].values[row].as_canonical_u64();
    let mut previous_op = 0;
    for row in 0..n {
        let opcode = value(0, row);
        assert!(opcode <= 255 && opcode >= previous_op);
        previous_op = opcode;
        for col in 1..7 { assert!(value(col, row) <= u32::MAX as u64); }
        let a = value(1, row) | (value(2, row) << 32);
        let b = value(3, row) | (value(4, row) << 32);
        let c = value(5, row) | (value(6, row) << 32);
        let flag = value(7, row);
        assert!(flag <= 1);
        let op = opcode as u8;
        assert!(is_frequent(op, a, b));
        assert_eq!(get_row(op, a, b), row, "pinned row-index formula disagrees");
        assert_eq!(zisk_ops::ZiskOp::try_from_code(op).unwrap().call_ab(a, b), (c, flag != 0));
    }
}

pub fn write_fixed_cols_bin<F: PrimeField64>(path: &str, group: &str, air: &str, n: u64, cols: &mut [FixedColsInfo<F>]) {
    assert_eq!(group, "Zisk");
    validate_columns(air, usize::try_from(n).unwrap(), cols);
    let file = OpenOptions::new().write(true).create_new(true).open(path).unwrap();
    let mut out = BufWriter::with_capacity(1024 * 1024, file);
    out.write_all(b"cnst").unwrap();
    out.write_all(&1u32.to_le_bytes()).unwrap();
    out.write_all(&1u32.to_le_bytes()).unwrap();
    out.write_all(&1u32.to_le_bytes()).unwrap();
    out.write_all(&0u64.to_le_bytes()).unwrap();
    for text in [group, air] { out.write_all(text.as_bytes()).unwrap(); out.write_all(&[0]).unwrap(); }
    out.write_all(&n.to_le_bytes()).unwrap();
    out.write_all(&u32::try_from(cols.len()).unwrap().to_le_bytes()).unwrap();
    let mut buffer = [0u8; 65536];
    for column in cols.iter() {
        out.write_all(column.name.as_bytes()).unwrap();
        out.write_all(&[0]).unwrap();
        out.write_all(&u32::try_from(column.lengths.len()).unwrap().to_le_bytes()).unwrap();
        for &length in &column.lengths { out.write_all(&(length as u32).to_le_bytes()).unwrap(); }
        for chunk in column.values.chunks(buffer.len() / 8) {
            for (value, bytes) in chunk.iter().zip(buffer.chunks_exact_mut(8)) {
                bytes.copy_from_slice(&value.as_canonical_u64().to_le_bytes());
            }
            out.write_all(&buffer[..chunk.len() * 8]).unwrap();
        }
    }
    let end = out.stream_position().unwrap();
    out.seek(SeekFrom::Start(16)).unwrap();
    out.write_all(&(end - 24).to_le_bytes()).unwrap();
    out.flush().unwrap();
    out.get_ref().sync_all().unwrap();
    println!("FIXED_AUDIT {{\"air\":\"{air}\",\"rows\":{n},\"columns\":{},\"bytes\":{end},\"all_values_validated\":true}}", cols.len());
}

fn writer_probe(path: &str, empty: bool) {
    let values = if empty { vec![] } else { vec![0, 1, u32::MAX as u64, P - 1, 17] };
    let mut cols = [
        FixedColsInfo::new("WriterProbe.scalar", None, values.iter().copied().map(Goldilocks::from_u64).collect()),
        FixedColsInfo::new("WriterProbe.array", Some(vec![2, 3]), values.iter().rev().copied().map(Goldilocks::from_u64).collect()),
        FixedColsInfo::new("WriterProbe.empty_values", Some(vec![0]), values.iter().copied().map(Goldilocks::from_u64).collect()),
    ];
    write_fixed_cols_bin(path, "Zisk", "WriterProbe", values.len() as u64, &mut cols);
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().collect();
    assert_eq!(args.len(), 4, "usage: fixed-generator TABLE --output FILE");
    assert_eq!(args[2], "--output");
    OUTPUT.set(args[3].clone()).unwrap();
    match args[1].as_str() {
        "arith" => arith_entry::main(),
        "binary-basic" => basic_entry::main(),
        "binary-extension" => extension_entry::main(),
        "jump-dest" => jump_entry::main(),
        "probe" => { writer_probe(&args[3], false); Ok(()) },
        "probe-empty" => { writer_probe(&args[3], true); Ok(()) },
        _ => panic!("unknown table"),
    }
}
