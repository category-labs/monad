//! Direct compilation of the registered extended R1CS into native Goldilocks.
//!
//! One target is shared by every occurrence of a source wire. The source's
//! cubic arithmetic is expanded by `gadgets`; Plonky2's proof extension is D=2.

use std::collections::BTreeMap;
use std::ops::Range;

use anyhow::{Context, Result, anyhow, ensure};
use hypercat::Goldilocks;
use monad_zisk_relation::{
    gates::GateKind,
    profile::FLAG_WIRE,
    r1cs::{R1cs, Term},
};
use plonky2::{
    field::types::Field,
    iop::target::Target,
    plonk::circuit_builder::CircuitBuilder,
};
use serde::Serialize;

use crate::{
    D, F, gadgets,
    input::{PUBLIC_WORDS, STATEMENT_BYTES, Source},
    profiles::{InnerRepetitions, bind_inner_stage_domain},
};

const MAX_GATE_SIGNALS: usize = 34;
const PROGRAM_WORDS: usize = 4;

/// Exact row prediction for this pinned native compiler's leaf construction.
/// No witness, preprocessing polynomial, or Merkle allocation is performed.
#[derive(Debug, Serialize)]
pub struct LeafRowPrediction {
    pub distinct_constant_targets: usize,
    pub constant_rows: usize,
    pub public_input_hash_rows: usize,
    pub public_input_gate_rows: usize,
    pub rows_before_blinding: usize,
    pub zero_knowledge_blinding_rows: usize,
    pub padded_rows: usize,
    pub degree_bits: usize,
}

#[derive(Debug, Serialize)]
pub struct CompilerStats {
    pub source_wires: usize,
    pub public_inputs: usize,
    pub fixed_program_words: usize,
    pub ordinary_constraints: usize,
    pub linear_combination_terms: usize,
    pub custom_gate_definitions: usize,
    pub custom_gate_applications: usize,
    pub custom_applications_by_family: BTreeMap<String, usize>,
    /// Arithmetic rows emitted so far; excludes build-time padding and blinding.
    pub builder_gates_before_build: usize,
    pub leaf_row_prediction: LeafRowPrediction,
    pub leaf_zero_knowledge: bool,
}

pub struct PendingBridge {
    pub builder: CircuitBuilder<F, D>,
    /// Indexed by the original R1CS wire number, including its constant wire.
    pub raw_targets: Vec<Target>,
    pub stats: CompilerStats,
}

/// Compile a source loaded and registered by `input::load_source`.
/// No witness values enter circuit construction.
pub fn compile(source: &Source) -> Result<PendingBridge> {
    compile_r1cs(&source.r1cs, registered_program(source)?)
}

/// Compile a registered source with the selected inner PLONK repetitions.
pub fn compile_with_inner_repetitions(
    source: &Source,
    inner_repetitions: InnerRepetitions,
) -> Result<PendingBridge> {
    compile_r1cs_with_inner_repetitions(&source.r1cs, registered_program(source)?, inner_repetitions)
}

fn registered_program(source: &Source) -> Result<[F; PROGRAM_WORDS]> {
    source
        .profile
        .check_source(&source.r1cs)
        .map_err(|e| anyhow!(e.to_string()))?;
    let publics = source
        .profile
        .expected_publics(&[0; STATEMENT_BYTES])
        .map_err(|e| anyhow!(e.to_string()))?;
    Ok(core::array::from_fn(|i| convert(publics[i])))
}

pub(crate) fn compile_r1cs(source: &R1cs, program: [F; PROGRAM_WORDS]) -> Result<PendingBridge> {
    compile_r1cs_with_inner_repetitions(source, program, InnerRepetitions::default())
}

pub(crate) fn compile_r1cs_with_inner_repetitions(
    source: &R1cs,
    program: [F; PROGRAM_WORDS],
    inner_repetitions: InnerRepetitions,
) -> Result<PendingBridge> {
    ensure!(
        source.header.public_output_count as usize == PUBLIC_WORDS
            && source.header.public_input_count == 0
            && source.header.wire_count > FLAG_WIRE,
        "unsupported source public/flag interface"
    );
    ensure!(
        source.header.ordinary_constraint_count as usize == source.constraints.len(),
        "ordinary constraint count differs from the source header"
    );
    let mut builder = CircuitBuilder::new(inner_repetitions.leaf_config());
    bind_inner_stage_domain(&mut builder, "leaf");
    let wire_count = source.header.wire_count as usize;
    let mut raw_targets = Vec::with_capacity(wire_count);
    for wire in 0..source.header.wire_count {
        raw_targets.push(match fixed_value(wire, &program) {
            Some(value) => builder.constant(value),
            None => builder.add_virtual_target(),
        });
    }
    builder.register_public_inputs(&raw_targets[1..=PUBLIC_WORDS]);

    for (index, constraint) in source.constraints.iter().enumerate() {
        let a = combination(source, &constraint.a)?;
        let b = combination(source, &constraint.b)?;
        let c = combination(source, &constraint.c)?;
        let a = linear_combination(&mut builder, a, &raw_targets, &program)
            .with_context(|| format!("ordinary constraint {index}, A"))?;
        let b = linear_combination(&mut builder, b, &raw_targets, &program)
            .with_context(|| format!("ordinary constraint {index}, B"))?;
        let c = linear_combination(&mut builder, c, &raw_targets, &program)
            .with_context(|| format!("ordinary constraint {index}, C"))?;
        let product = builder.mul(a, b);
        builder.connect(product, c);
    }

    let kinds = source
        .gate_definitions
        .iter()
        .map(|definition| GateKind::from_definition(&definition.name, &definition.parameters))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let mut application_counts = vec![0usize; kinds.len()];
    let mut gate_targets = [builder.zero(); MAX_GATE_SIGNALS];
    for (index, application) in source.gate_applications.iter().enumerate() {
        let definition_index = application.definition as usize;
        let kind = kinds
            .get(definition_index)
            .ok_or_else(|| anyhow!("custom application {index} uses an undefined gate"))?;
        let wires = source
            .gate_wires
            .get(application.wires.start as usize..application.wires.end as usize)
            .ok_or_else(|| anyhow!("custom application {index} has an invalid wire range"))?;
        ensure!(
            wires.len() == kind.arity() && wires.len() <= MAX_GATE_SIGNALS,
            "custom application {index} has an invalid arity"
        );
        for (target, &wire) in gate_targets[..wires.len()].iter_mut().zip(wires) {
            *target = *raw_targets
                .get(wire as usize)
                .ok_or_else(|| anyhow!("custom application {index} wire {wire} is out of range"))?;
        }
        let definition = &source.gate_definitions[definition_index];
        gadgets::constrain_gate(
            &mut builder,
            &definition.name,
            &definition.parameters,
            &gate_targets[..wires.len()],
        )
        .with_context(|| format!("compiling custom application {index}"))?;
        application_counts[definition_index] += 1;
    }
    // Aggregate the small definition table, rather than allocate names per call.
    let mut custom_applications_by_family = BTreeMap::new();
    for (definition, count) in source.gate_definitions.iter().zip(application_counts) {
        *custom_applications_by_family
            .entry(definition.name.clone())
            .or_default() += count;
    }
    let leaf_row_prediction = predict_leaf_rows(&builder)?;
    let stats = CompilerStats {
        source_wires: wire_count,
        public_inputs: PUBLIC_WORDS,
        fixed_program_words: PROGRAM_WORDS,
        ordinary_constraints: source.constraints.len(),
        linear_combination_terms: source.terms.len(),
        custom_gate_definitions: source.gate_definitions.len(),
        custom_gate_applications: source.gate_applications.len(),
        custom_applications_by_family,
        builder_gates_before_build: builder.num_gates(),
        leaf_row_prediction,
        leaf_zero_knowledge: true,
    };
    Ok(PendingBridge {
        builder,
        raw_targets,
        stats,
    })
}

fn predict_leaf_rows(builder: &CircuitBuilder<F, D>) -> Result<LeafRowPrediction> {
    ensure!(
        InnerRepetitions::try_from(builder.config.num_challenges)
            .is_ok_and(|repetitions| builder.config == repetitions.leaf_config())
            && builder.num_public_inputs() == PUBLIC_WORDS
            && builder.num_luts() == 0,
        "row prediction requires the pinned native leaf configuration"
    );
    let (distinct_constant_targets, existing_constant_slots) = builder.constant_target_counts();
    // This compiler emits arithmetic gates. Its zero target already exists;
    // PI hashing adds nine Poseidon gates and no new distinct constants.
    ensure!(existing_constant_slots == 0, "unexpected preallocated constant slots");
    let public_input_hash_rows = PUBLIC_WORDS.div_ceil(8);
    let public_input_gate_rows = 1;
    let constant_rows = distinct_constant_targets.div_ceil(builder.config.num_constants);
    let rows_before_blinding = builder.num_gates()
        .checked_add(public_input_hash_rows + public_input_gate_rows)
        .and_then(|n| n.checked_add(constant_rows))
        .ok_or_else(|| anyhow!("row prediction overflow"))?;
    let mut padded_rows = rows_before_blinding.checked_next_power_of_two()
        .ok_or_else(|| anyhow!("row prediction overflow"))?;
    loop {
        let degree_bits = padded_rows.ilog2() as usize;
        let fri = builder.config.fri_config.fri_params(degree_bits, true);
        let fold_bits: usize = fri.reduction_arity_bits.iter().sum();
        let folding_points: usize = fri.reduction_arity_bits.iter()
            .map(|&bits| (1usize << bits) - 1).sum();
        let final_coefficients = padded_rows >> fold_bits;
        let fri_openings = builder.config.fri_config.num_query_rounds
            * (1 + D * folding_points + D * final_coefficients);
        // circuit_builder.rs::num_blinding_gates and ::blinding_counts:
        // regular = D + openings; Z = 2D + openings, with two rows per Z.
        let zero_knowledge_blinding_rows = 5 * D + 3 * fri_openings;
        let required = rows_before_blinding.checked_add(zero_knowledge_blinding_rows)
            .ok_or_else(|| anyhow!("row prediction overflow"))?;
        if required <= padded_rows {
            return Ok(LeafRowPrediction {
                distinct_constant_targets, constant_rows, public_input_hash_rows,
                public_input_gate_rows, rows_before_blinding,
                zero_knowledge_blinding_rows, padded_rows, degree_bits,
            });
        }
        padded_rows = padded_rows.checked_mul(2)
            .ok_or_else(|| anyhow!("row prediction overflow"))?;
    }
}

#[inline]
fn convert(value: Goldilocks) -> F {
    F::from_canonical_u64(value.as_canonical_u64())
}

#[inline]
fn fixed_value(wire: u32, program: &[F; PROGRAM_WORDS]) -> Option<F> {
    match wire {
        0 | FLAG_WIRE => Some(F::ONE),
        1..=4 => Some(program[wire as usize - 1]),
        _ => None,
    }
}

fn combination<'a>(source: &'a R1cs, range: &Range<u32>) -> Result<&'a [Term]> {
    source
        .terms
        .get(range.start as usize..range.end as usize)
        .ok_or_else(|| anyhow!("linear combination range is outside the source term table"))
}

fn linear_combination(
    builder: &mut CircuitBuilder<F, D>,
    terms: &[Term],
    raw_targets: &[Target],
    program: &[F; PROGRAM_WORDS],
) -> Result<Target> {
    let mut constant = F::ZERO;
    let mut accumulator = None;
    for term in terms {
        let target = *raw_targets
            .get(term.wire as usize)
            .ok_or_else(|| anyhow!("linear combination wire {} is out of range", term.wire))?;
        let coefficient = convert(term.coefficient);
        if coefficient == F::ZERO {
            continue;
        }
        if let Some(value) = fixed_value(term.wire, program) {
            constant += coefficient * value;
            continue;
        }
        accumulator = Some(match accumulator {
            Some(sum) => builder.mul_const_add(coefficient, target, sum),
            None if coefficient == F::ONE => target,
            None => builder.mul_const(coefficient, target),
        });
    }
    Ok(match accumulator {
        Some(sum) if constant == F::ZERO => sum,
        Some(sum) => builder.add_const(sum, constant),
        None => builder.constant(constant),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use hypercat::Field as _;
    use monad_zisk_relation::{
        profile::Profile,
        r1cs::{Constraint, GateApplication, GateDefinition, Header},
    };
    use plonky2::{
        field::types::PrimeField64,
        iop::{
            generator::generate_partial_witness,
            witness::{PartialWitness, WitnessWrite},
        },
        plonk::{circuit_data::CircuitConfig, config::PoseidonGoldilocksConfig as C},
    };

    fn registered_program() -> [F; PROGRAM_WORDS] {
        let profile =
            Profile::from_json(include_bytes!("../../results/phase1/profile.json")).unwrap();
        let publics = profile.expected_publics(&[0; STATEMENT_BYTES]).unwrap();
        core::array::from_fn(|i| convert(publics[i]))
    }

    fn synthetic() -> (R1cs, Vec<F>) {
        let program = registered_program();
        let mut raw = vec![F::ZERO; 90];
        raw[0] = F::ONE;
        raw[FLAG_WIRE as usize] = F::ONE;
        raw[1..=PROGRAM_WORDS].copy_from_slice(&program);
        raw[5] = F::from_canonical_u64(3);
        for (wire, value) in [
            (69, 3),
            (70, 5),
            (71, 15),
            (72, 28),
            (73, 3),
            (74, 2),
            (75, 10),
            (77, 7),
            (78, 11),
            (79, 13),
            (80, 17),
            (81, 209),
            (82, 389),
            (83, 312),
        ] {
            raw[wire] = F::from_canonical_u64(value);
        }
        raw[76] = program[0] + F::from_canonical_u64(11);
        let mut source = R1cs {
            header: Header {
                wire_count: raw.len() as u32,
                public_output_count: PUBLIC_WORDS as u32,
                public_input_count: 0,
                private_input_count: 2,
                label_count: raw.len() as u64,
                ordinary_constraint_count: 0,
            },
            constraints: Vec::new(),
            terms: Vec::new(),
            wire_to_label: (0..raw.len() as u64).collect(),
            gate_definitions: vec![GateDefinition {
                name: "CMul".into(),
                parameters: vec![],
            }],
            gate_applications: vec![GateApplication {
                definition: 0,
                wires: 0..9,
            }],
            gate_wires: vec![69, 70, 77, 78, 79, 80, 81, 82, 83],
        };
        let minus_one = Goldilocks::MODULUS - 1;
        push_constraint(&mut source, &[(69, 1)], &[(70, 1)], &[(71, 1)]);
        push_constraint(
            &mut source,
            &[(69, 2), (70, 3), (0, 7)],
            &[(0, 1)],
            &[(72, 1)],
        );
        push_constraint(&mut source, &[], &[(69, 1)], &[]);
        push_constraint(
            &mut source,
            &[(69, 2), (69, minus_one), (89, 0)],
            &[(0, 1)],
            &[(73, 1)],
        );
        push_constraint(
            &mut source,
            &[(70, minus_one), (0, 7)],
            &[(0, 1)],
            &[(74, 1)],
        );
        push_constraint(
            &mut source,
            &[(0, 2), (FLAG_WIRE, 3)],
            &[(0, 2)],
            &[(75, 1)],
        );
        push_constraint(&mut source, &[(1, 1), (0, 11)], &[(0, 1)], &[(76, 1)]);
        push_constraint(&mut source, &[(5, 1)], &[(FLAG_WIRE, 1)], &[(69, 1)]);
        push_constraint(&mut source, &[(69, 1)], &[(0, 1)], &[(0, 3)]);
        (source, raw)
    }

    fn push_constraint(source: &mut R1cs, a: &[(u32, u64)], b: &[(u32, u64)], c: &[(u32, u64)]) {
        let ranges = [a, b, c].map(|terms| {
            let start = source.terms.len() as u32;
            source
                .terms
                .extend(terms.iter().map(|&(wire, coefficient)| Term {
                    wire,
                    coefficient: Goldilocks::from(coefficient),
                }));
            start..source.terms.len() as u32
        });
        let [a, b, c] = ranges;
        source.constraints.push(Constraint { a, b, c });
        source.header.ordinary_constraint_count += 1;
    }

    fn witness(targets: &[Target], raw: &[F]) -> Result<PartialWitness<F>> {
        let mut witness = PartialWitness::new();
        for (&target, &value) in targets.iter().zip(raw) {
            witness.set_target(target, value)?;
        }
        Ok(witness)
    }

    #[test]
    fn native_compiler_proves_and_binds_source_wires_and_publics() -> Result<()> {
        let (source, raw) = synthetic();
        let PendingBridge {
            builder,
            raw_targets,
            stats,
        } = compile_r1cs(&source, registered_program())?;
        assert_eq!(stats.source_wires, raw.len());
        assert_eq!(stats.ordinary_constraints, 9);
        assert_eq!(stats.custom_applications_by_family["CMul"], 1);
        assert_eq!(stats.builder_gates_before_build, builder.num_gates());
        assert!(stats.leaf_zero_knowledge);
        let data = builder.build::<C>();
        assert_eq!(
            data.common.config,
            CircuitConfig::standard_recursion_zk_config()
        );
        assert_eq!(stats.leaf_row_prediction.padded_rows, data.common.degree());
        assert_eq!(stats.leaf_row_prediction.degree_bits, data.common.degree_bits());
        let proof = data.prove(witness(&raw_targets, &raw)?)?;
        assert_eq!(proof.public_inputs, raw[1..=PUBLIC_WORDS]);
        let verifier = data.verifier_data();
        verifier.verify(proof.clone())?;
        for slot in 0..PUBLIC_WORDS {
            let mut changed = proof.clone();
            changed.public_inputs[slot] += F::ONE;
            assert!(
                verifier.verify(changed).is_err(),
                "public slot {slot} was not bound"
            );
        }
        for wire in [
            0,
            1,
            2,
            3,
            4,
            FLAG_WIRE as usize,
            5,
            69,
            70,
            71,
            72,
            73,
            74,
            75,
            76,
            81,
            82,
            83,
        ] {
            let mut changed = raw.clone();
            changed[wire] += F::ONE;
            let result = witness(&raw_targets, &changed).and_then(|w| {
                generate_partial_witness::<F, C, D>(w, &data.prover_only, &data.common).map(|_| ())
            });
            assert!(result.is_err(), "changed source wire {wire} was accepted");
        }
        Ok(())
    }

    #[test]
    fn row_prediction_matches_the_three_repetition_leaf_build() -> Result<()> {
        let (source, _) = synthetic();
        let pending = compile_r1cs_with_inner_repetitions(
            &source,
            registered_program(),
            InnerRepetitions::Three,
        )?;
        let data = pending.builder.build::<C>();
        assert_eq!(data.common.config.num_challenges, 3);
        assert!(data.common.config.zero_knowledge);
        assert_eq!(pending.stats.leaf_row_prediction.padded_rows, data.common.degree());
        assert_eq!(
            pending.stats.leaf_row_prediction.degree_bits,
            data.common.degree_bits()
        );
        Ok(())
    }

    #[test]
    fn row_prediction_rejects_unpinned_leaf_configs() -> Result<()> {
        let (source, _) = synthetic();
        let mut builder = compile_r1cs(&source, registered_program())?.builder;
        builder.config.num_challenges = 4;
        assert!(predict_leaf_rows(&builder).is_err());
        builder.config.num_challenges = 3;
        builder.config.fri_config.num_query_rounds += 1;
        assert!(predict_leaf_rows(&builder).is_err());
        Ok(())
    }

    #[test]
    fn constant_and_identity_linear_combinations_emit_no_rows() -> Result<()> {
        let program = registered_program();
        let mut builder =
            CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_zk_config());
        let mut targets = builder.add_virtual_targets(90);
        targets[0] = builder.one();
        targets[FLAG_WIRE as usize] = builder.one();
        for (wire, &value) in program.iter().enumerate() {
            targets[wire + 1] = builder.constant(value);
        }
        let before = builder.num_gates();
        let empty = linear_combination(&mut builder, &[], &targets, &program)?;
        assert_eq!(empty, builder.zero());
        let identity = [Term {
            wire: 69,
            coefficient: Goldilocks::ONE,
        }];
        assert_eq!(
            linear_combination(&mut builder, &identity, &targets, &program)?,
            targets[69]
        );
        let constants = [
            Term {
                wire: 0,
                coefficient: Goldilocks::from(5u64),
            },
            Term {
                wire: FLAG_WIRE,
                coefficient: Goldilocks::from(7u64),
            },
            Term {
                wire: 2,
                coefficient: Goldilocks::from(3u64),
            },
            Term {
                wire: 89,
                coefficient: Goldilocks::ZERO,
            },
        ];
        let expected = F::from_canonical_u64(12) + F::from_canonical_u64(3) * program[1];
        let actual = linear_combination(&mut builder, &constants, &targets, &program)?;
        assert_eq!(actual, builder.constant(expected));
        assert_eq!(builder.num_gates(), before);
        assert!(expected.to_canonical_u64() < Goldilocks::MODULUS);
        Ok(())
    }

    #[test]
    fn malformed_source_indices_and_interfaces_are_rejected() {
        let program = registered_program();
        let (mut source, _) = synthetic();
        source.terms[0].wire = source.header.wire_count;
        assert!(compile_r1cs(&source, program).is_err());
        let (mut source, _) = synthetic();
        source.constraints[0].a.end = u32::MAX;
        assert!(compile_r1cs(&source, program).is_err());
        let (mut source, _) = synthetic();
        source.gate_wires[0] = source.header.wire_count;
        assert!(compile_r1cs(&source, program).is_err());
        let (mut source, _) = synthetic();
        source.gate_applications[0].definition = 1;
        assert!(compile_r1cs(&source, program).is_err());
        let (mut source, _) = synthetic();
        source.header.public_input_count = 1;
        assert!(compile_r1cs(&source, program).is_err());
        let (mut source, _) = synthetic();
        source.header.wire_count = FLAG_WIRE;
        assert!(compile_r1cs(&source, program).is_err());
    }
}
