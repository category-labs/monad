//! Explicit synthetic native-source workload, separate from registered ZisK.
//!
//! Every repetition exercises all seven gate families (both FFT4 radices).
//! Public words and gate intermediates share source wires. Deterministic values
//! are correctness fixtures, not private randomness or a ZisK execution witness.

use std::collections::BTreeMap;
use std::ops::Range;

use anyhow::{Result, ensure};
use hypercat::Goldilocks;
use monad_zisk_relation::{
    profile::FLAG_WIRE,
    r1cs::{Constraint, GateApplication, GateDefinition, Header, R1cs, Term},
};
use plonky2::field::{
    ops::Square,
    types::{Field, PrimeField64},
};
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::{
    F,
    compiler::{PendingBridge, compile_r1cs_with_inner_repetitions},
    input::{PUBLIC_WORDS, STATEMENT_BYTES, check_source_equations},
    profiles::InnerRepetitions,
};

/// Deliberately distinct from every accepted application program key.
pub const SYNTHETIC_PROGRAM: [u64; 4] = [
    0x5359_4e54_4845_5449,
    0x435f_5a49_534b_5f31,
    0x504c_4f4e_4b59_325f,
    0x4252_4944_4745_5f31,
];
pub const MAX_REPETITIONS: usize = 64;
const GATE_NAMES: [&str; 8] = [
    "CMul",
    "Poseidon2_16",
    "CustPoseidon2_16",
    "EvPol4",
    "FFT4",
    "FFT4",
    "TreeSelector4",
    "SelectValueArity4",
];
type Cubic = [F; 3];

#[derive(Debug, Serialize)]
pub struct SyntheticStats {
    pub mode: &'static str,
    pub is_zisk_execution: bool,
    pub deterministic_correctness_witness: bool,
    pub repetitions: usize,
    pub statement_seed: u64,
    pub statement_sha256: String,
    /// Includes the complete source structure and fixed synthetic program key.
    pub source_structure_sha256: String,
    pub source_wires: usize,
    pub ordinary_constraints: usize,
    pub custom_gate_applications: usize,
    pub custom_applications_by_family: BTreeMap<String, usize>,
    pub public_words: usize,
    pub fixed_program_words: usize,
    pub virtual_statement_words: usize,
    pub source_equations_independently_checked: bool,
    pub program_key: [u64; 4],
}

pub struct SyntheticFixture {
    pub pending: PendingBridge,
    /// Canonical Goldilocks words indexed by the source wire number.
    pub raw: Vec<u64>,
    pub expected: [F; PUBLIC_WORDS],
    pub statement: [u8; STATEMENT_BYTES],
    pub stats: SyntheticStats,
}

/// The verifier derives all 68 words from public bytes alone. Only the first
/// four program words are circuit constants; the remaining 64 are public targets.
pub fn expected_publics(statement: &[u8]) -> Result<[F; PUBLIC_WORDS]> {
    ensure!(
        statement.len() == STATEMENT_BYTES,
        "synthetic statement must be exactly 209 bytes"
    );
    let mut padded = [0u8; 256];
    padded[..STATEMENT_BYTES].copy_from_slice(statement);
    let mut expected = [F::ZERO; PUBLIC_WORDS];
    for (word, value) in expected[..4].iter_mut().zip(SYNTHETIC_PROGRAM) {
        *word = F::from_canonical_u64(value);
    }
    for (word, bytes) in expected[4..].iter_mut().zip(padded.chunks_exact(4)) {
        *word = F::from_canonical_u32(u32::from_le_bytes(bytes.try_into().unwrap()));
    }
    Ok(expected)
}

/// Construct a bounded synthetic relation, check its independent source
/// semantics, and compile it without passing any witness values to the compiler.
pub fn build(repetitions: usize, statement_seed: u64) -> Result<SyntheticFixture> {
    build_with_inner_repetitions(repetitions, statement_seed, InnerRepetitions::default())
}

/// Build the synthetic fixture with the selected inner PLONK repetitions.
pub fn build_with_inner_repetitions(
    repetitions: usize,
    statement_seed: u64,
    inner_repetitions: InnerRepetitions,
) -> Result<SyntheticFixture> {
    let fixture = source_fixture(repetitions, statement_seed)?;
    let pending = compile_r1cs_with_inner_repetitions(
        &fixture.source,
        SYNTHETIC_PROGRAM.map(F::from_canonical_u64),
        inner_repetitions,
    )?;
    ensure!(
        pending.stats.custom_applications_by_family == fixture.stats.custom_applications_by_family,
        "synthetic/compiler gate inventories differ"
    );
    Ok(SyntheticFixture {
        pending,
        raw: fixture.raw,
        expected: fixture.expected,
        statement: fixture.statement,
        stats: fixture.stats,
    })
}

struct SourceFixture {
    source: R1cs,
    raw: Vec<u64>,
    expected: [F; PUBLIC_WORDS],
    statement: [u8; STATEMENT_BYTES],
    stats: SyntheticStats,
}

struct Writer {
    source: R1cs,
    raw: Vec<u64>,
}

impl Writer {
    fn new(expected: &[F; PUBLIC_WORDS], repetitions: usize) -> Self {
        let mut raw = Vec::with_capacity(160 + 128 * repetitions);
        raw.resize(FLAG_WIRE as usize + 1, 0);
        raw[0] = 1;
        raw[FLAG_WIRE as usize] = 1;
        for (dst, src) in raw[1..=PUBLIC_WORDS].iter_mut().zip(expected) {
            *dst = src.to_canonical_u64();
        }
        let gate_definitions = GATE_NAMES
            .iter()
            .enumerate()
            .map(|(i, name)| GateDefinition {
                name: (*name).into(),
                parameters: match i {
                    4 => vec![2, 3, 5, 2],
                    5 => vec![2, 3, 5, 4],
                    _ => vec![],
                },
            })
            .collect();
        Self {
            raw,
            source: R1cs {
                header: Header {
                    wire_count: 0,
                    public_output_count: PUBLIC_WORDS as u32,
                    public_input_count: 0,
                    private_input_count: 0,
                    label_count: 0,
                    ordinary_constraint_count: 0,
                },
                constraints: Vec::with_capacity(65 + 19 * repetitions),
                terms: Vec::with_capacity(258 + 76 * repetitions),
                wire_to_label: vec![],
                gate_definitions,
                gate_applications: Vec::with_capacity(8 * repetitions),
                gate_wires: Vec::with_capacity(189 * repetitions),
            },
        }
    }
    fn value(&self, wire: u32) -> F {
        F::from_canonical_u64(self.raw[wire as usize])
    }
    fn value3(&self, wires: [u32; 3]) -> Cubic {
        wires.map(|w| self.value(w))
    }
    fn push(&mut self, value: F) -> u32 {
        let wire = self.raw.len() as u32;
        self.raw.push(value.to_canonical_u64());
        wire
    }
    fn push_array<const N: usize>(&mut self, values: [F; N]) -> [u32; N] {
        values.map(|v| self.push(v))
    }
    fn terms(&mut self, values: &[(u32, u64)]) -> Range<u32> {
        let start = self.source.terms.len() as u32;
        self.source
            .terms
            .extend(values.iter().map(|&(wire, coefficient)| Term {
                wire,
                coefficient: Goldilocks::from(coefficient),
            }));
        start..self.source.terms.len() as u32
    }
    fn constraint(&mut self, a: &[(u32, u64)], b: &[(u32, u64)], c: &[(u32, u64)]) {
        let a = self.terms(a);
        let b = self.terms(b);
        let c = self.terms(c);
        self.source.constraints.push(Constraint { a, b, c });
    }
    fn application(&mut self, definition: u32, wires: &[u32]) {
        let start = self.source.gate_wires.len() as u32;
        self.source.gate_wires.extend_from_slice(wires);
        self.source.gate_applications.push(GateApplication {
            definition,
            wires: start..self.source.gate_wires.len() as u32,
        });
    }
    fn finish(mut self) -> (R1cs, Vec<u64>) {
        self.source.header.wire_count = self.raw.len() as u32;
        self.source.header.label_count = self.raw.len() as u64;
        self.source.header.ordinary_constraint_count = self.source.constraints.len() as u32;
        self.source.wire_to_label = (0..self.raw.len() as u64).collect();
        (self.source, self.raw)
    }
}

fn source_fixture(repetitions: usize, seed: u64) -> Result<SourceFixture> {
    ensure!(
        (1..=MAX_REPETITIONS).contains(&repetitions),
        "synthetic repetitions must be 1..64"
    );
    let statement = statement_for_seed(seed);
    let expected = expected_publics(&statement)?;
    let mut w = Writer::new(&expected, repetitions);
    // Every statement public participates in an actual multiplication constraint.
    // Padding words are still virtual/public targets even when their value is 0.
    let squares: [u32; 64] = core::array::from_fn(|i| {
        let public = 5 + i as u32;
        let square = w.push(w.value(public).square());
        w.constraint(&[(public, 1)], &[(public, 1)], &[(square, 1)]);
        square
    });
    let sum = w.push(squares.iter().fold(F::ZERO, |s, &wire| s + w.value(wire)));
    let sum_terms: [(u32, u64); 64] = squares.map(|wire| (wire, 1));
    w.constraint(&sum_terms, &[(FLAG_WIRE, 1)], &[(sum, 1)]);
    let mut state = [sum, squares[0], squares[1]];
    for repetition in 0..repetitions {
        // Known permutation vectors avoid introducing another cryptographic
        // evaluator. These are private virtual wires, connected to public words
        // by independent private offsets, not circuit constants.
        let input: [u32; 16] = core::array::from_fn(|i| w.push(F::from_canonical_usize(i)));
        for (i, &wire) in input.iter().enumerate() {
            let public = 5 + ((16 * repetition + i) % 64) as u32;
            let offset = w.push(w.value(wire) - w.value(public));
            w.constraint(&[(public, 1), (offset, 1)], &[(FLAG_WIRE, 1)], &[(wire, 1)]);
        }
        let key = repetition % 4;
        let keys = w.push_array([
            F::from_canonical_usize(key & 1),
            F::from_canonical_usize(key >> 1),
        ]);
        let rhs = [input[2], input[3], input[5]];
        let product = w.push_array(cmul(w.value3(state), w.value3(rhs)));
        let mut cmul_wires = [0; 9];
        cmul_wires[..3].copy_from_slice(&state);
        cmul_wires[3..6].copy_from_slice(&rhs);
        cmul_wires[6..].copy_from_slice(&product);
        w.application(0, &cmul_wires);

        let coeffs = [
            product,
            state,
            [input[6], input[7], input[8]],
            [input[9], input[10], input[11]],
            [input[12], input[13], input[14]],
        ];
        let x = [input[0], input[1], input[0]];
        let xv = w.value3(x);
        let square_v = cmul(xv, xv);
        let hi_v = cadd(
            cadd(
                cmul(w.value3(coeffs[4]), square_v),
                cmul(w.value3(coeffs[3]), xv),
            ),
            w.value3(coeffs[2]),
        );
        let mut out_v = [F::ZERO; 3];
        for c in coeffs.iter().rev() {
            out_v = cadd(cmul(out_v, xv), w.value3(*c));
        }
        let evaluated = w.push_array(out_v);
        let square = w.push_array(square_v);
        let hi = w.push_array(hi_v);
        let mut ev = [0; 27];
        for (dst, src) in ev[..15].chunks_exact_mut(3).zip(coeffs) {
            dst.copy_from_slice(&src);
        }
        ev[15..18].copy_from_slice(&x);
        ev[18..21].copy_from_slice(&evaluated);
        ev[21..24].copy_from_slice(&square);
        ev[24..].copy_from_slice(&hi);
        w.application(3, &ev);

        let fft_inputs = [product, evaluated, hi, square];
        let fft_values = fft_inputs.map(|a| w.value3(a));
        let mut fft_outputs = [[0u32; 12]; 2];
        for (i, radix) in [2u64, 4].into_iter().enumerate() {
            let values = fft4(fft_values, radix);
            let outputs = w.push_array(values);
            let mut wires = [0; 24];
            for (dst, src) in wires[..12].chunks_exact_mut(3).zip(fft_inputs) {
                dst.copy_from_slice(&src);
            }
            wires[12..].copy_from_slice(&outputs);
            w.application(4 + i as u32, &wires);
            fft_outputs[i] = outputs;
        }
        let plain = w.push_array(POSEIDON_BY_KEY[0].map(F::from_canonical_u64));
        let mut poseidon = [0; 32];
        poseidon[..16].copy_from_slice(&input);
        poseidon[16..].copy_from_slice(&plain);
        w.application(1, &poseidon);
        let conditional = w.push_array(POSEIDON_BY_KEY[key].map(F::from_canonical_u64));
        let mut cust = [0; 34];
        cust[..16].copy_from_slice(&input);
        cust[16..18].copy_from_slice(&keys);
        cust[18..].copy_from_slice(&conditional);
        w.application(2, &cust);
        let tree = w.push_array(core::array::from_fn::<_, 3, _>(|j| {
            w.value(fft_outputs[1][3 * key + j])
        }));
        let mut tree_wires = [0; 17];
        tree_wires[..12].copy_from_slice(&fft_outputs[1]);
        tree_wires[12..14].copy_from_slice(&keys);
        tree_wires[14..].copy_from_slice(&tree);
        w.application(6, &tree_wires);
        let value = w.push_array(core::array::from_fn::<_, 4, _>(|j| {
            w.value(plain[4 * key + j])
        }));
        let mut selected = [0; 22];
        selected[..16].copy_from_slice(&plain);
        selected[16..18].copy_from_slice(&keys);
        selected[18..].copy_from_slice(&value);
        w.application(7, &selected);
        let hashes = [value[0], conditional[0], value[3]];
        state = core::array::from_fn(|i| {
            let next = w.push(w.value(tree[i]) + w.value(hashes[i]));
            w.constraint(
                &[(tree[i], 1), (hashes[i], 1)],
                &[(FLAG_WIRE, 1)],
                &[(next, 1)],
            );
            next
        });
    }
    let (source, raw) = w.finish();
    ensure!(
        raw[0] == 1 && raw[FLAG_WIRE as usize] == 1,
        "synthetic constant/flag binding changed"
    );
    ensure!(
        raw[1..=PUBLIC_WORDS]
            .iter()
            .copied()
            .eq(expected.iter().map(|x| x.to_canonical_u64())),
        "synthetic public words do not match the statement"
    );
    check_source_equations(&source, &raw)?;
    let mut families = BTreeMap::new();
    for app in &source.gate_applications {
        *families
            .entry(
                source.gate_definitions[app.definition as usize]
                    .name
                    .clone(),
            )
            .or_default() += 1;
    }
    let stats = SyntheticStats {
        mode: "synthetic-native-extended-r1cs-v1",
        is_zisk_execution: false,
        deterministic_correctness_witness: true,
        repetitions,
        statement_seed: seed,
        statement_sha256: format!("{:x}", Sha256::digest(statement)),
        source_structure_sha256: source_digest(&source),
        source_wires: raw.len(),
        ordinary_constraints: source.constraints.len(),
        custom_gate_applications: source.gate_applications.len(),
        custom_applications_by_family: families,
        public_words: PUBLIC_WORDS,
        fixed_program_words: 4,
        virtual_statement_words: 64,
        source_equations_independently_checked: true,
        program_key: SYNTHETIC_PROGRAM,
    };
    Ok(SourceFixture {
        source,
        raw,
        expected,
        statement,
        stats,
    })
}

fn statement_for_seed(seed: u64) -> [u8; STATEMENT_BYTES] {
    let mut state = seed ^ 0x5359_4e54_485f_5631;
    let mut statement = [0; STATEMENT_BYTES];
    for chunk in statement.chunks_mut(8) {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^= z >> 31;
        chunk.copy_from_slice(&z.to_le_bytes()[..chunk.len()]);
    }
    statement
}

#[inline]
fn cadd(x: Cubic, y: Cubic) -> Cubic {
    [x[0] + y[0], x[1] + y[1], x[2] + y[2]]
}

#[inline]
fn cmul(x: Cubic, y: Cubic) -> Cubic {
    // Fixed six-product native schedule, modulo u^3-u-1.
    let a = (x[0] + x[1]) * (y[0] + y[1]);
    let c = (x[0] + x[2]) * (y[0] + y[2]);
    let d = (x[1] + x[2]) * (y[1] + y[2]);
    let e = x[0] * y[0];
    let f = x[1] * y[1];
    let g = x[2] * y[2];
    let h = e - f;
    [d + h - g, a + d - f.double() - e, c - h]
}

fn fft4(input: [Cubic; 4], radix: u64) -> [F; 12] {
    let first = F::from_canonical_u64(2);
    let increment = F::from_canonical_u64(3);
    let scale = F::from_canonical_u64(5);
    let mut out = [F::ZERO; 12];
    for coordinate in 0..3 {
        let [a, b, c, d] = input.map(|v| v[coordinate]);
        let expected = if radix == 4 {
            let b = b * first.square();
            let even = a + b;
            let odd = a - b;
            let c = c * first;
            let d = d * first.square() * first;
            let plus = c + d;
            let minus = (c - d) * increment;
            [even + plus, odd + minus, even - plus, odd - minus]
        } else {
            let b = b * first;
            let d = d * first * increment;
            [a + b, a - b, c + d, c - d]
        };
        for row in 0..4 {
            out[3 * row + coordinate] = scale * expected[row];
        }
    }
    out
}

fn source_digest(source: &R1cs) -> String {
    let mut h = Sha256::new();
    h.update(b"synthetic-native-extended-r1cs-v1\0");
    for word in SYNTHETIC_PROGRAM {
        h.update(word.to_le_bytes());
    }
    for word in [
        source.header.wire_count as u64,
        source.header.public_output_count as u64,
        source.header.public_input_count as u64,
        source.header.private_input_count as u64,
        source.header.label_count,
        source.header.ordinary_constraint_count as u64,
    ] {
        h.update(word.to_le_bytes());
    }
    for count in [
        source.constraints.len(),
        source.terms.len(),
        source.gate_definitions.len(),
        source.gate_applications.len(),
        source.gate_wires.len(),
        source.wire_to_label.len(),
    ] {
        h.update((count as u64).to_le_bytes());
    }
    for c in &source.constraints {
        for r in [&c.a, &c.b, &c.c] {
            h.update(r.start.to_le_bytes());
            h.update(r.end.to_le_bytes());
        }
    }
    for t in &source.terms {
        h.update(t.wire.to_le_bytes());
        h.update(t.coefficient.as_canonical_u64().to_le_bytes());
    }
    for d in &source.gate_definitions {
        h.update((d.name.len() as u64).to_le_bytes());
        h.update(d.name.as_bytes());
        h.update((d.parameters.len() as u64).to_le_bytes());
        for p in &d.parameters {
            h.update(p.to_le_bytes());
        }
    }
    for a in &source.gate_applications {
        h.update(a.definition.to_le_bytes());
        h.update(a.wires.start.to_le_bytes());
        h.update(a.wires.end.to_le_bytes());
    }
    for w in &source.gate_wires {
        h.update(w.to_le_bytes());
    }
    for l in &source.wire_to_label {
        h.update(l.to_le_bytes());
    }
    format!("{:x}", h.finalize())
}

// Pinned native 0..15 input vectors, also used by adapter/src/gates.rs tests
// and the native gadget regressions. GateKind independently checks each use.
const POSEIDON_BY_KEY: [[u64; 16]; 4] = [
    [
        0x85c54702470d9756,
        0xaa53c7a7d52d9898,
        0x285128096efb0dd7,
        0xf3fde5edd3050ac8,
        0xc7b65efd040df908,
        0x4be3f6c467f57ae9,
        0x274e9a67b41754fb,
        0x0f7d39cd5de94dac,
        0xd0224b9794d0b78c,
        0x372f6139570042e1,
        0xce6e8a93dc4ec26c,
        0xace65e30a4daf7af,
        0x016f2824cc1ba3db,
        0x2e8f3af37c434dec,
        0xc80831bb6e09da01,
        0x3a7d670bf1a86ee8,
    ],
    [
        0xedae1eebd4f515f8,
        0xc2f1c1c0baf86bb1,
        0xd804ed6686609b57,
        0xaee19470e0c7740b,
        0xf35b7523e76f845c,
        0x0f57f7082aea54cc,
        0x176065e172e34267,
        0x35fbadcc0ab76ba8,
        0x65fc2b1e6554b8ea,
        0x8f39ebe0410fe99d,
        0x25eb288664b3ed3c,
        0xdae565f622cec89c,
        0xaa15c794f1725d36,
        0x7755e6813e9ca0ee,
        0xb978af063053cdca,
        0xa026f3a54adeb587,
    ],
    [
        0x6d313fd18f1b26d2,
        0xd63c6b7873446d1f,
        0xfe45f3409e972d8e,
        0x52671ee437018f6e,
        0x6dfc9fc874807b83,
        0xf64b05a07c053982,
        0x11e01a3d3fb9d9e7,
        0x4093a72f6353a52a,
        0x199e95eb9fc640c7,
        0xddafea693bea9871,
        0x9367c269fead3f62,
        0x01bdb95828ecd563,
        0xa822d201b6d4ea4c,
        0x9f1c19d80face2fe,
        0xd104a2c421ba741f,
        0xb7f3df7d928c4f2d,
    ],
    [
        0xa02c1f6fe93cd8e4,
        0xa465ed2b77a0c3a7,
        0x598cefeccf378c75,
        0xf3e1c8067e489aeb,
        0x8209cc40a47a35d7,
        0x343215c9daf0c55f,
        0xed349290f562bd80,
        0x3b33d7c925b10dbe,
        0x0e4c710850b2f707,
        0x8098f15ef51abd5b,
        0x08badc5809e4d54f,
        0x1167a8ca4dce8b06,
        0x978975345a649948,
        0xba1951830aa6dea6,
        0x1da3e8fd0dbae5a2,
        0x86e9259e17b3e629,
    ],
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn statement_mapping_is_external_and_exact() -> Result<()> {
        let statement = core::array::from_fn::<_, STATEMENT_BYTES, _>(|i| i as u8);
        let expected = expected_publics(&statement)?;
        assert_eq!(expected[..4], SYNTHETIC_PROGRAM.map(F::from_canonical_u64));
        assert_eq!(expected[4].to_canonical_u64(), 0x0302_0100);
        assert_eq!(expected[56].to_canonical_u64(), 208);
        assert!(expected[57..].iter().all(|&v| v == F::ZERO));
        assert!(expected_publics(&statement[..208]).is_err());
        assert!(expected_publics(&[0; 210]).is_err());
        Ok(())
    }

    #[test]
    fn all_families_validate_and_statement_does_not_change_source() -> Result<()> {
        let a = source_fixture(4, 0)?;
        let b = source_fixture(4, 1)?;
        assert_eq!(a.source, b.source);
        assert_eq!(
            a.stats.source_structure_sha256,
            b.stats.source_structure_sha256
        );
        assert_ne!(a.statement, b.statement);
        assert_ne!(a.raw, b.raw);
        assert_eq!(a.stats.custom_gate_applications, 32);
        assert_eq!(a.stats.custom_applications_by_family.len(), 7);
        assert_eq!(a.stats.custom_applications_by_family["FFT4"], 8);
        assert_eq!(a.source.constraints.len(), 65 + 4 * 19);
        let mut bad = a.raw.clone();
        bad[5] ^= 1;
        assert!(check_source_equations(&a.source, &bad).is_err());
        for app in &a.source.gate_applications {
            let wires = a.source.application_wires(app);
            let output = *wires.last().unwrap() as usize;
            bad.clone_from(&a.raw);
            bad[output] = (F::from_canonical_u64(bad[output]) + F::ONE).to_canonical_u64();
            assert!(check_source_equations(&a.source, &bad).is_err());
        }
        Ok(())
    }

    #[test]
    fn public_statement_targets_stay_virtual_and_bounds_are_checked() -> Result<()> {
        assert!(source_fixture(0, 0).is_err());
        assert!(source_fixture(65, 0).is_err());
        let mut fixture = build(1, 17)?;
        for i in 0..4 {
            assert_eq!(
                fixture.pending.raw_targets[i + 1],
                fixture.pending.builder.constant(fixture.expected[i])
            );
        }
        for i in 4..PUBLIC_WORDS {
            assert_ne!(
                fixture.pending.raw_targets[i + 1],
                fixture.pending.builder.constant(fixture.expected[i])
            );
        }
        assert_eq!(fixture.pending.stats.public_inputs, 68);
        assert!(fixture.pending.stats.leaf_zero_knowledge);
        Ok(())
    }
}
