//! Differential checks against the independent source relations in gates.rs.

use hypercat::{Field, Goldilocks as F};

use crate::{
    gates::{GateError, GateKind, reference_poseidon2, tests::POSEIDON_BY_KEY},
    hypercat_bridge::{Bridge, BridgeError, BridgeLimits, PUBLIC_VALUE_COUNT},
    ir::{Builder, Relation, UNUSED},
    lower::{compile, lower_gate},
    r1cs::{Constraint, Header, R1cs, Term},
};

const MODULUS: u64 = 0xffff_ffff_0000_0001;

struct Fixture {
    relation: Relation,
    bridge: Bridge,
    publics: [F; PUBLIC_VALUE_COUNT],
}

impl Fixture {
    fn new(kind: GateKind) -> Self {
        let raw_wire_count = (PUBLIC_VALUE_COUNT + kind.arity()) as u32;
        let mut builder = Builder::new(raw_wire_count, 4096).unwrap();
        for slot in 0..PUBLIC_VALUE_COUNT {
            builder.public(slot as u32, slot).unwrap();
        }
        let wires: Vec<_> = (PUBLIC_VALUE_COUNT as u32..raw_wire_count).collect();
        lower_gate(&mut builder, &kind, &wires).unwrap();
        let relation = builder.relation;
        let bridge = Bridge::compile(&relation, BridgeLimits::default()).unwrap();
        let publics = core::array::from_fn(|i| F::from(i as u64 + 1));
        Self {
            relation,
            bridge,
            publics,
        }
    }

    fn assign(&self, signals: &[u64]) -> Vec<F> {
        let mut raw = self.publics.to_vec();
        raw.extend(signals.iter().copied().map(F::from));
        self.relation.assign(&raw).unwrap()
    }

    fn check(&self, values: &[F]) -> Result<(), BridgeError> {
        let columns = self.bridge.materialize_witness(&self.relation, values)?;
        self.bridge
            .check(&columns.each_ref().map(Vec::as_slice), &self.publics)
    }
}

fn assert_output_constraints(kind: GateKind, signals: &mut [u64], first_output: usize) {
    let fixture = Fixture::new(kind);
    kind.check(signals).unwrap();
    fixture.check(&fixture.assign(signals)).unwrap();
    for index in first_output..signals.len() {
        signals[index] ^= 1;
        assert_eq!(kind.check(signals), Err(GateError::OutputMismatch));
        assert!(
            matches!(
                fixture.check(&fixture.assign(signals)),
                Err(BridgeError::Gate { .. })
            ),
            "{kind:?} accepted mutated output coordinate {index}"
        );
        signals[index] ^= 1;
    }

    // Materializing the mutated logical wire updates all its copy positions.
    // Its defining arithmetic constraint must still reject the assignment.
    let mut values = fixture.assign(signals);
    let first_internal = fixture.relation.raw_wire_count as usize;
    assert!(first_internal < values.len());
    values[first_internal] += F::ONE;
    assert!(
        matches!(fixture.check(&values), Err(BridgeError::Gate { .. })),
        "{kind:?} accepted an incorrect internal wire"
    );
}

#[test]
fn compiled_poseidon_variants_match_pinned_native_vectors() {
    let mut plain = [0; 32];
    for (index, word) in plain[..16].iter_mut().enumerate() {
        *word = index as u64;
    }
    plain[16..].copy_from_slice(&POSEIDON_BY_KEY[0]);
    assert_output_constraints(GateKind::Poseidon2, &mut plain, 16);

    let mut conditional = [0; 34];
    conditional[..16].copy_from_slice(&plain[..16]);
    for (key, output) in POSEIDON_BY_KEY.iter().enumerate() {
        conditional[16] = (key & 1) as u64;
        conditional[17] = (key >> 1) as u64;
        conditional[18..].copy_from_slice(output);
        assert_output_constraints(GateKind::CustPoseidon2, &mut conditional, 18);
    }
}

#[test]
fn compiled_cubic_gates_constrain_all_outputs_and_intermediates() {
    let mut cmul = [2, 3, 5, 7, 11, 13, 108, 202, 159];
    assert_output_constraints(GateKind::Cmul, &mut cmul, 6);
    let mut evpol = [
        1, 0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 0, // coefficients
        0, 1, 0, // x
        5, 11, 8, // out
        0, 0, 1, // s
        3, 4, 5, // acc
    ];
    assert_output_constraints(GateKind::EvPol4, &mut evpol, 18);
}

#[test]
fn compiled_fft_constraints_match_both_serialized_types() {
    let mut words = [0; 24];
    for (index, word) in words[..12].iter_mut().enumerate() {
        *word = index as u64 + 1;
    }
    let expected = [
        [
            45,
            60,
            75,
            MODULUS - 35,
            MODULUS - 40,
            MODULUS - 45,
            335,
            370,
            405,
            MODULUS - 265,
            MODULUS - 290,
            MODULUS - 315,
        ],
        [
            555,
            630,
            705,
            MODULUS - 1065,
            MODULUS - 1170,
            MODULUS - 1275,
            MODULUS - 385,
            MODULUS - 410,
            MODULUS - 435,
            915,
            990,
            1065,
        ],
    ];
    for (kind, output) in [2, 4].into_iter().zip(expected) {
        let gate = GateKind::from_definition("FFT4", &[2, 3, 5, kind]).unwrap();
        words[12..].copy_from_slice(&output);
        assert_output_constraints(gate, &mut words, 12);
    }
}

#[test]
fn compiled_selectors_match_all_four_keys() {
    for (gate, width) in [
        (GateKind::TreeSelector4, 3),
        (GateKind::SelectValueArity4, 4),
    ] {
        let keys = 4 * width;
        let mut words: Vec<_> = (1..=gate.arity() as u64).collect();
        for key in 0..4 {
            words[keys] = (key & 1) as u64;
            words[keys + 1] = (key >> 1) as u64;
            for coordinate in 0..width {
                words[keys + 2 + coordinate] = words[key * width + coordinate];
            }
            assert_output_constraints(gate, &mut words, keys + 2);
        }
    }
}

#[test]
fn compiled_key_constraints_reject_nonboolean_keys_even_with_equal_candidates() {
    for (gate, keys) in [
        (GateKind::TreeSelector4, 12),
        (GateKind::SelectValueArity4, 16),
        (GateKind::CustPoseidon2, 16),
    ] {
        let fixture = Fixture::new(gate);
        // With equal candidates the interpolated output alone cannot tell a
        // Boolean key apart from an arbitrary field value.
        let mut words = vec![0; gate.arity()];
        if gate == GateKind::CustPoseidon2 {
            words[18..].copy_from_slice(&reference_poseidon2([0; 16]));
        }
        gate.check(&words).unwrap();
        fixture.check(&fixture.assign(&words)).unwrap();
        for index in keys..keys + 2 {
            words[index] = 2;
            assert_eq!(gate.check(&words), Err(GateError::NonBooleanKey));
            assert!(
                matches!(
                    fixture.check(&fixture.assign(&words)),
                    Err(BridgeError::Gate { .. })
                ),
                "{gate:?} accepted a non-Boolean key at coordinate {index}"
            );
            words[index] = 0;
        }
    }
}

fn ordinary_fixture() -> R1cs {
    let mut terms = Vec::new();
    let mut lc = |entries: &[(u32, i64)]| {
        let start = terms.len() as u32;
        terms.extend(entries.iter().map(|&(wire, coefficient)| Term {
            wire,
            coefficient: if coefficient < 0 {
                -F::from(coefficient.unsigned_abs())
            } else {
                F::from(coefficient as u64)
            },
        }));
        start..terms.len() as u32
    };
    let constraints = vec![
        // (3 + 2x + x - x) * (y - 2) = z.
        Constraint {
            a: lc(&[(0, 3), (69, 2), (69, 1), (69, -1)]),
            b: lc(&[(70, 1), (0, -2)]),
            c: lc(&[(71, 1)]),
        },
        // Empty A and cancelling C, plus the degenerate all-empty case.
        Constraint {
            a: lc(&[]),
            b: lc(&[(69, 1)]),
            c: lc(&[(70, 1), (70, -1)]),
        },
        Constraint {
            a: lc(&[]),
            b: lc(&[]),
            c: lc(&[]),
        },
        // Pure constant combinations and an explicitly zero stored term.
        Constraint {
            a: lc(&[(0, 1)]),
            b: lc(&[(0, 9)]),
            c: lc(&[(72, 1), (73, 0)]),
        },
    ];
    R1cs {
        header: Header {
            wire_count: 75,
            public_output_count: 68,
            public_input_count: 0,
            private_input_count: 6,
            label_count: 75,
            ordinary_constraint_count: constraints.len() as u32,
        },
        constraints,
        terms,
        wire_to_label: (0..75).collect(),
        gate_definitions: Vec::new(),
        gate_applications: Vec::new(),
        gate_wires: Vec::new(),
    }
}

#[test]
fn ordinary_constraint_lowering_matches_independent_assignments_and_identity() {
    let source = ordinary_fixture();
    let relation = compile(&source, 74, 128).unwrap();
    let other = compile(&source, 74, 128).unwrap();
    let digest = relation.digest();
    assert_eq!(digest, other.digest());
    let bridge = Bridge::compile(&relation, BridgeLimits::default()).unwrap();
    let publics = core::array::from_fn(|i| F::from(i as u64 + 1));
    let fixture = Fixture {
        relation,
        bridge,
        publics,
    };
    let mut raw = [F::ZERO; 75];
    raw[0] = F::ONE;
    raw[1..69].copy_from_slice(&fixture.publics);
    raw[74] = F::ONE;
    for (x, y, z, unused) in [(7_u64, 5, 51, 17), (2, 4, 14, 42)] {
        raw[69..74].copy_from_slice(&[x, y, z, 9, unused].map(F::from));
        let values = fixture.relation.assign(&raw).unwrap();
        fixture.check(&values).unwrap();
        assert_eq!(values, other.assign(&raw).unwrap());
        assert_eq!(fixture.relation.digest(), digest);
    }
    for wire in [0, 1, 69, 70, 71, 72, 74] {
        raw[wire] += F::ONE;
        assert!(
            matches!(
                fixture.check(&fixture.relation.assign(&raw).unwrap()),
                Err(BridgeError::Gate { .. })
            ),
            "changed raw wire {wire} passed the compiled relation"
        );
        raw[wire] -= F::ONE;
    }
    let mut changed = ordinary_fixture();
    changed.terms[0].coefficient += F::ONE;
    assert_ne!(compile(&changed, 74, 128).unwrap().digest(), digest);
}

#[test]
fn builder_and_bridge_reject_limits_and_invalid_operation_inputs() {
    assert!(compile(&ordinary_fixture(), 74, 69).is_err());
    let relation = compile(&ordinary_fixture(), 74, 128).unwrap();
    for limits in [
        BridgeLimits {
            max_domain_rows: 1,
            ..BridgeLimits::default()
        },
        BridgeLimits {
            max_wires: 74,
            ..BridgeLimits::default()
        },
    ] {
        assert!(matches!(
            Bridge::compile(&relation, limits),
            Err(BridgeError::Limits)
        ));
    }

    let mut builder = Builder::new(2, 1).unwrap();
    for (a, b) in [(2, 0), (0, 2), (3, 0), (0, 3)] {
        assert!(builder.mul(a, b).is_err());
        assert_eq!(builder.relation.wire_count, 2);
        assert!(builder.relation.rows.is_empty());
    }
    assert_eq!(builder.mul(0, 1).unwrap(), 2);
    assert!(builder.mul(0, 1).is_err());
    assert_eq!(builder.relation.wire_count, 3);
    assert_eq!(builder.relation.rows.len(), 1);

    let mut wire_limited = Builder::new(UNUSED - 1, 1).unwrap();
    assert!(wire_limited.mul(0, 1).is_err());
    assert_eq!(wire_limited.relation.wire_count, UNUSED - 1);
    assert!(wire_limited.relation.rows.is_empty());
}
