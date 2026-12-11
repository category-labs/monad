//! Shape-only communication sweep for the accepted Goldilocks wrapper.

use hypercat::{
    Blake3MerkleCompression, Error, ExtensionField, Field, Goldilocks,
    GoldilocksBlake3LeafCompression, GoldilocksQuadratic, GoldilocksQuadraticBlake3LeafCompression,
    ReedSolomonKernel, SoundnessError, SoundnessField, StirDomainSchedule, StirGeometry,
    UnivariateCoefficients, WhirHidingParameters, WhirHidingSoundnessRequest, WhirParameters,
    WhirSoundnessParameters, WhirSoundnessRequest,
};
use monad_zisk_relation::prover_parameters::{LOG_ROWS, PROFILE_DOMAIN};
use serde::Serialize;
use serde_json::{Value, json};
use std::io::{self, BufWriter, Write};

const DIGEST_BYTES: usize = 32;
const SOURCE_GROUPS: [usize; 1] = [3];
const PRIVATE_MASK_ELEMENTS: usize = 659;
const FOLD_MASK_WIDTH: usize = 4;
const TRANSPARENT_BITS: u32 = 101;
const TARGET_PCS_BITS: u32 = 100;
const MAX_TWO_ADIC_LOG: u32 = 32;
const AUTHENTICATION_BITS: f64 = 128.0;
// Direct-selector outer prefix (9,944), submission header (60), and statement (209).
const OUTER_AND_SUBMISSION_BYTES: usize = 10_213;

// The transparent constructor asks its backend to prepare RS encoders.
// Supply only coset geometry, since the sweep never runs an encoder.
struct RsShape;

struct CosetShape {
    dimension: usize,
    length: usize,
    shift: Goldilocks,
    generator: Goldilocks,
}

impl<F: ExtensionField<Goldilocks>> ReedSolomonKernel<Goldilocks, F> for RsShape {
    type Prepared = CosetShape;

    fn prepare(
        log_dimension: u32,
        log_blowup: u32,
        shift: Goldilocks,
    ) -> Result<Self::Prepared, Error> {
        let log_length = log_dimension
            .checked_add(log_blowup)
            .ok_or(Error::InvalidParameter)?;
        if shift.is_zero() || log_length > MAX_TWO_ADIC_LOG {
            return Err(Error::InvalidParameter);
        }
        let dimension = 1_usize
            .checked_shl(log_dimension)
            .ok_or(Error::InvalidParameter)?;
        let length = 1_usize
            .checked_shl(log_length)
            .ok_or(Error::InvalidParameter)?;
        let generator =
            Goldilocks::primitive_root_of_unity(log_length).ok_or(Error::InvalidParameter)?;
        Ok(CosetShape {
            dimension,
            length,
            shift,
            generator,
        })
    }

    fn dimension(prepared: &Self::Prepared) -> usize {
        prepared.dimension
    }

    fn block_length(prepared: &Self::Prepared) -> usize {
        prepared.length
    }

    fn evaluation_point(prepared: &Self::Prepared, index: usize) -> Option<Goldilocks> {
        (index < prepared.length).then(|| prepared.shift * prepared.generator.pow(&[index as u64]))
    }

    fn encode(
        _: &Self::Prepared,
        _: UnivariateCoefficients<'_, F>,
        _: &mut [F],
    ) -> Result<(), Error> {
        Err(Error::InvalidParameter)
    }

    fn encode_bit_reversed(
        _: &Self::Prepared,
        _: UnivariateCoefficients<'_, F>,
        _: &mut [F],
    ) -> Result<(), Error> {
        Err(Error::InvalidParameter)
    }
}

type TransparentParameters<const ARITY: usize> = WhirParameters<
    Goldilocks,
    GoldilocksQuadratic,
    RsShape,
    RsShape,
    GoldilocksBlake3LeafCompression,
    GoldilocksQuadraticBlake3LeafCompression,
    Blake3MerkleCompression,
    ARITY,
    ARITY,
    64,
>;

#[derive(Clone, Copy, Serialize)]
struct Schedule {
    maximum_claims: usize,
    fold_arity: usize,
    final_log_dimension: u32,
    log_blowup: u32,
    mask_log_blowup: u32,
    fresh_main_leaf_group_size: usize,
    fold_grinding_bits: u32,
    query_grinding_bits: u32,
    joint_final_round_commitment: bool,
}

fn main() -> io::Result<()> {
    let mut output = BufWriter::new(io::stdout().lock());
    let mode = std::env::args().nth(1);
    if matches!(mode.as_deref(), Some("--refine" | "--grinding-refine")) {
        refine(&mut output, mode.as_deref() == Some("--grinding-refine"))?;
        return output.flush();
    }
    for claims in [5, 10] {
        sweep::<32>(&[4, 9, 14], claims, &mut output)?;
        sweep::<16>(&[4, 8, 12], claims, &mut output)?;
        sweep::<8>(&[3, 6, 9, 12], claims, &mut output)?;
        sweep::<4>(&[2, 4, 6, 8, 10, 12], claims, &mut output)?;
    }
    output.flush()
}

// Refine the promising fold-16, terminal-256 family at single-bit grinding
// increments. Keep leaf width four: widths two/four tie in expected bytes,
// while four retains the smaller fresh-main tree and the accepted codec type.
fn refine(output: &mut impl Write, grinding_only: bool) -> io::Result<()> {
    let fold_range = if grinding_only { 20..=28 } else { 16..=24 };
    let query_range = if grinding_only { 21..=28 } else { 20..=24 };
    let source_logs: &[u32] = if grinding_only { &[3] } else { &[3, 4] };
    let mask_range = if grinding_only { 12..=12 } else { 10..=13 };
    for fold_grinding_bits in fold_range {
        for query_grinding_bits in query_range.clone() {
            for &log_blowup in source_logs {
                let transparent =
                    transparent::<16>(5, 8, log_blowup, fold_grinding_bits, query_grinding_bits);
                for mask_log_blowup in mask_range.clone() {
                    let schedule = Schedule {
                        maximum_claims: 5,
                        fold_arity: 16,
                        final_log_dimension: 8,
                        log_blowup,
                        mask_log_blowup,
                        fresh_main_leaf_group_size: 4,
                        fold_grinding_bits,
                        query_grinding_bits,
                        joint_final_round_commitment: false,
                    };
                    let result = match &transparent {
                        Ok((parameters, security, shifts)) => {
                            project(schedule, parameters, security, shifts)
                        }
                        Err(error) => Err(error.clone()),
                    };
                    let record = match result {
                        Ok(projection) => {
                            json!({"schedule":schedule, "status":"projected", "projection":projection})
                        }
                        Err(error) => {
                            json!({"schedule":schedule, "status":"rejected", "error":error})
                        }
                    };
                    serde_json::to_writer(&mut *output, &record)?;
                    output.write_all(b"\n")?;
                }
            }
        }
    }
    Ok(())
}

fn sweep<const ARITY: usize>(
    final_logs: &[u32],
    maximum_claims: usize,
    output: &mut impl Write,
) -> io::Result<()> {
    for (fold_grinding_bits, query_grinding_bits) in
        [(12, 16), (16, 16), (16, 20), (20, 20), (20, 24), (24, 24)]
    {
        for &final_log_dimension in final_logs {
            for log_blowup in [1, 2, 3, 4, 5] {
                let transparent = transparent::<ARITY>(
                    maximum_claims,
                    final_log_dimension,
                    log_blowup,
                    fold_grinding_bits,
                    query_grinding_bits,
                );
                for mask_log_blowup in [9, 10, 11, 12] {
                    for fresh_main_leaf_group_size in [1, 2, 4, 8, 16] {
                        for joint_final_round_commitment in [false, true] {
                            let schedule = Schedule {
                                maximum_claims,
                                fold_arity: ARITY,
                                final_log_dimension,
                                log_blowup,
                                mask_log_blowup,
                                fresh_main_leaf_group_size,
                                fold_grinding_bits,
                                query_grinding_bits,
                                joint_final_round_commitment,
                            };
                            let result = match &transparent {
                                Ok((parameters, security, shifts)) => {
                                    project(schedule, parameters, security, shifts)
                                }
                                Err(error) => Err(error.clone()),
                            };
                            let record = match result {
                                Ok(projection) => json!({
                                    "schedule": schedule,
                                    "status": "projected",
                                    "projection": projection,
                                }),
                                Err(error) => json!({
                                    "schedule": schedule,
                                    "status": "rejected",
                                    "error": error,
                                }),
                            };
                            serde_json::to_writer(&mut *output, &record)?;
                            output.write_all(b"\n")?;
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

fn transparent<const ARITY: usize>(
    maximum_claims: usize,
    final_log_dimension: u32,
    log_blowup: u32,
    fold_grinding_bits: u32,
    query_grinding_bits: u32,
) -> Result<
    (
        TransparentParameters<ARITY>,
        hypercat::WhirSoundnessParameters,
        Vec<u64>,
    ),
    String,
> {
    transparent_for_model::<ARITY>(
        maximum_claims,
        final_log_dimension,
        log_blowup,
        fold_grinding_bits,
        query_grinding_bits,
        false,
    )
}

fn transparent_for_model<const ARITY: usize>(
    maximum_claims: usize,
    final_log_dimension: u32,
    log_blowup: u32,
    fold_grinding_bits: u32,
    query_grinding_bits: u32,
    johnson: bool,
) -> Result<
    (
        TransparentParameters<ARITY>,
        hypercat::WhirSoundnessParameters,
        Vec<u64>,
    ),
    String,
> {
    let geometry =
        StirGeometry::new::<Goldilocks, ARITY>(LOG_ROWS, log_blowup, final_log_dimension)
            .map_err(|error| format!("transparent geometry: {error}"))?;
    let start = Goldilocks::from(7);
    let rounds = geometry.rounds().len();
    // Prefer the Phase 3 shift sequence and extend it for extra code switches.
    let shifts = (0..10_000).find_map(|attempt| {
        let labels: Vec<_> = (0..rounds as u64).map(|i| 2 + attempt + i).collect();
        let values: Vec<_> = labels.iter().copied().map(Goldilocks::from).collect();
        StirDomainSchedule::new(&geometry, start, &values)
            .is_ok()
            .then_some((labels, values))
    });
    let (labels, values) = shifts.ok_or("no valid two-adic coset shift sequence")?;
    let request = if johnson {
        WhirSoundnessRequest::proven_johnson(TRANSPARENT_BITS, maximum_claims)
    } else {
        WhirSoundnessRequest::conditional_full_rate(TRANSPARENT_BITS, maximum_claims)
    }
    .with_grinding(fold_grinding_bits, query_grinding_bits);
    let (parameters, report) = TransparentParameters::<ARITY>::new_scheduled_with_soundness(
        PROFILE_DOMAIN,
        LOG_ROWS,
        log_blowup,
        final_log_dimension,
        request,
        start,
        &values,
        GoldilocksBlake3LeafCompression::default(),
        GoldilocksQuadraticBlake3LeafCompression::default(),
        Blake3MerkleCompression::default(),
        Blake3MerkleCompression::default(),
    )
    .map_err(|error| {
        let stage = if WhirSoundnessParameters::derive_scheduled::<
            Goldilocks,
            GoldilocksQuadratic,
            ARITY,
        >(LOG_ROWS, log_blowup, final_log_dimension, request)
        .is_err()
        {
            "transparent soundness"
        } else {
            "transparent shape construction"
        };
        format!("{stage}: {error}")
    })?;
    Ok((parameters, report, labels))
}

fn project<const ARITY: usize>(
    schedule: Schedule,
    transparent: &TransparentParameters<ARITY>,
    security: &hypercat::WhirSoundnessParameters,
    shifts: &[u64],
) -> Result<Value, String> {
    project_with_scalar_audit(schedule, transparent, security, shifts, false)
}

fn project_with_scalar_audit<const ARITY: usize>(
    schedule: Schedule,
    transparent: &TransparentParameters<ARITY>,
    security: &hypercat::WhirSoundnessParameters,
    shifts: &[u64],
    scalar_audit: bool,
) -> Result<Value, String> {
    let request = WhirHidingSoundnessRequest::new(
        TARGET_PCS_BITS,
        FOLD_MASK_WIDTH,
        schedule.mask_log_blowup,
        1,
    )
    .and_then(|request| {
        request.with_private_linear_mask_capacity(PRIVATE_MASK_ELEMENTS, LOG_ROWS as usize)
    })
    .and_then(|request| {
        request.with_fresh_main_leaf_group_size(schedule.fresh_main_leaf_group_size)
    })
    .map_err(|error| format!("hiding request: {error}"))?;
    let request = if schedule.joint_final_round_commitment {
        request.with_joint_final_round_commitment()
    } else {
        request
    };
    let (hiding, hiding_security) =
        WhirHidingParameters::derive_with_soundness(transparent, security, request)
            .map_err(|error| format!("hiding soundness: {error}"))?;
    let mut domain_max = 0;
    let main_geometry: Vec<_> = hiding
        .oracles()
        .iter()
        .enumerate()
        .map(|(index, oracle)| {
            let codeword_log = oracle.codeword_rows().trailing_zeros();
            let scalar_log = codeword_log + oracle.folding_width().trailing_zeros();
            domain_max = domain_max.max(scalar_log);
            let field_bytes = if index == 0 {
                Goldilocks::BYTE_SIZE
            } else {
                GoldilocksQuadratic::BYTE_SIZE
            };
            json!({
                "codeword_row_log": codeword_log,
                "interleaved_element_log": scalar_log,
                "folding_width": oracle.folding_width(),
                "codeword_bytes_per_polynomial": (1_u64 << scalar_log) * field_bytes as u64,
            })
        })
        .collect();
    let mask_geometry: Vec<_> = hiding
        .mask_groups()
        .iter()
        .map(|group| {
            let codeword_length = group.code().codeword_length();
            let codeword_log = codeword_length.trailing_zeros();
            domain_max = domain_max.max(codeword_log);
            json!({
                "codeword_row_log": codeword_log,
                "width": group.width(),
                "storage_width": group.storage_width(),
                "message_coefficients": group.code().message_coefficients(),
                "randomness_coefficients": group.code().randomness_coefficients(),
                "capacity": group.code().capacity(),
                "occupied_coefficients": group.code().occupied_coefficients(),
                "codeword_bytes": codeword_length as u64
                    * group.storage_width() as u64
                    * GoldilocksQuadratic::BYTE_SIZE as u64,
            })
        })
        .collect();
    if domain_max > MAX_TWO_ADIC_LOG {
        return Err(format!(
            "maximum projected domain log {domain_max} exceeds Goldilocks two-adicity {MAX_TWO_ADIC_LOG}"
        ));
    }

    let report = hiding_security.report();
    if !report.meets_requested_bits() {
        return Err(format!(
            "PCS achieves {:.6} bits below {TARGET_PCS_BITS}",
            report.achieved_bits()
        ));
    }
    // Terms for the pinned width-three, degree-three relation. The PCS
    // schedule changes none of the MulPerm group shapes or outer masks.
    let variables = LOG_ROWS as usize + 2;
    let groups = 4_usize;
    let group_variables = groups.trailing_zeros() as usize;
    let maximum_group_bits = variables.div_ceil(groups);
    let first = variables * 7;
    let second =
        variables * (maximum_group_bits + 1) + group_variables * (2 * maximum_group_bits + 1);
    let permutation_identity = variables;
    let group_and_gate_batching = group_variables + 1;
    let outer_sumcheck_masks = PRIVATE_MASK_ELEMENTS - 3;
    let field_error = |numerator: usize| {
        SoundnessError::from_log2_probability(
            (numerator as f64).log2() - GoldilocksQuadratic::LOG2_ORDER_LOWER_BOUND,
        )
    };
    let outer = field_error(
        first + second + permutation_identity + group_and_gate_batching + outer_sumcheck_masks,
    )
    .map_err(|error| format!("outer error: {error}"))?;
    let authentication = SoundnessError::from_bits(AUTHENTICATION_BITS)
        .map_err(|error| format!("authentication error: {error}"))?;
    let outer_privacy = field_error(2).map_err(|error| format!("outer privacy: {error}"))?;
    let batching = security.report().claim_batching_error();
    if batching > report.knowledge_error() {
        return Err("private-linear batching exceeds the PCS bound".into());
    }
    let complete_knowledge_bits = report
        .knowledge_error()
        .union(outer)
        .union(authentication)
        .bits();
    let complete_privacy_bits = report.privacy_error().union(outer_privacy).bits();
    if complete_knowledge_bits < f64::from(TARGET_PCS_BITS)
        || complete_privacy_bits < f64::from(TARGET_PCS_BITS)
    {
        return Err(format!(
            "complete shape bound below 100 bits: knowledge {complete_knowledge_bits:.6}, privacy {complete_privacy_bits:.6}"
        ));
    }
    let projected = hiding
        .project_row_batched_source_proof_size::<Goldilocks, GoldilocksQuadratic>(
            ARITY,
            DIGEST_BYTES,
            &SOURCE_GROUPS,
        )
        .map_err(|error| format!("proof-size projection: {error}"))?;
    let fixed = hiding
        .fixed_proof_size::<GoldilocksQuadratic>(DIGEST_BYTES)
        .map_err(|error| format!("fixed proof ledger: {error}"))?;
    let main_reveal = hiding.final_message_coefficients() * GoldilocksQuadratic::BYTE_SIZE;
    let main_randomness_reveal =
        hiding.final_randomness_coefficients() * GoldilocksQuadratic::BYTE_SIZE;
    let mask_reveal = fixed.base_case_reveals - main_reveal - main_randomness_reveal;
    let rounds: Vec<_> = security.rounds().iter().map(|r| r.query_count()).collect();

    let final_rows = hiding
        .oracles()
        .last()
        .ok_or("missing final oracle")?
        .codeword_rows();
    let omitted_main = expected_distinct_rows(final_rows, security.query_count())
        * GoldilocksQuadratic::BYTE_SIZE as f64;
    let omitted_masks = projected.mask_value_bytes() / 2.0;
    let framing_bits = codec_framing_bits(hiding.rounds().len(), hiding.mask_groups().len(), 3);
    let framing_bytes = framing_bits.div_ceil(8);
    let compact_payload = projected.total_bytes() - omitted_main - omitted_masks;
    let compact_total = compact_payload + OUTER_AND_SUBMISSION_BYTES as f64 + framing_bytes as f64;
    let switch_count = hiding.rounds().len();
    // Opening reduction has no grinding nonce; initial fold and each switch do.
    let fold_events = switch_count + 1;
    let main_query_events = switch_count + 1;
    // The base query nonce precedes both main and mask query derivation;
    // it is one grinding event, not an extra event per mask group.
    if fixed.grinding_nonces != 8 * (fold_events + main_query_events) {
        return Err("nonce-event model differs from fixed wire accounting".into());
    }
    let fold_trials = fold_events as u64 * (1u64 << schedule.fold_grinding_bits);
    let main_query_trials = main_query_events as u64 * (1u64 << schedule.query_grinding_bits);

    let mut output = json!({
        "row_log": LOG_ROWS,
        "fold_arity": ARITY,
        "source_leaf_group_size": ARITY,
        "source_commitment_groups": SOURCE_GROUPS,
        "digest_bytes": DIGEST_BYTES,
        "private_mask_elements": PRIVATE_MASK_ELEMENTS,
        "maximum_claims": schedule.maximum_claims,
        "initial_coset_shift": 7,
        "destination_coset_shifts": shifts,
        "queries": {
            "rounds": rounds,
            "final": security.query_count(),
            "mask": report.mask_query_count(),
            "fold_grinding_bits": security.fold_grinding_bits(),
            "query_grinding_bits": security.query_grinding_bits(),
            "mask_query_grinding_bits": report.mask_query_grinding_bits(),
        },
        "security": {
            "agreement_id": security.report().agreement_id(),
            "stir_transitions": security.report().stir_report().map(|r| r.transitions().iter().map(|t| json!({
                "stage":t.stage(), "rate":t.rate(), "eta":t.eta(), "list_size":t.list_size(),
                "shift_error_bits":t.shift_error().bits()
            })).collect::<Vec<_>>()),
            "transparent_target_bits": TRANSPARENT_BITS,
            "target_pcs_bits": TARGET_PCS_BITS,
            "pcs_knowledge_bits": report.achieved_bits(),
            "pcs_privacy_bits": if report.privacy_error().bits().is_finite() {
                json!(report.privacy_error().bits())
            } else {
                json!("zero probability")
            },
            "outer_knowledge_bits": outer.bits(),
            "private_linear_batching_bits_included_in_pcs": batching.bits(),
            "authentication_assumption_bits": AUTHENTICATION_BITS,
            "projected_complete_interactive_knowledge_bits": complete_knowledge_bits,
            "projected_complete_honest_verifier_privacy_bits": complete_privacy_bits,
            "scope": "Selected PCS model and shape-level outer union bound for the pinned circuit. No proof or verifier calibration was run.",
        },
        "compute": {
            "fold_nonce_events": fold_events,
            "main_query_nonce_events": main_query_events,
            "expected_fold_nonce_trials": fold_trials,
            "expected_main_query_nonce_trials": main_query_trials,
            "fold_event_trial_ratio_to_baseline": 2f64.powi(schedule.fold_grinding_bits as i32 - 16),
            "query_event_trial_ratio_to_baseline": 2f64.powi(schedule.query_grinding_bits as i32 - 20),
            "expected_total_nonce_trials": fold_trials + main_query_trials,
            "total_nonce_trial_ratio_to_baseline": (fold_trials + main_query_trials) as f64 / 4_456_448.0,
            "scope": "Expected random-oracle nonce trials, including the base nonce shared by main/mask challenges. Excludes arithmetic/hash-tree work; not time estimates.",
        },
        "bytes": {
            "expected_compact_submission": compact_total,
            "expected_compact_pcs_payload": compact_payload,
            "compact_omitted_main_values": omitted_main,
            "compact_omitted_mask_values": omitted_masks,
            "codec_framing_bits": framing_bits,
            "codec_framing_and_padding_bytes": framing_bytes,
            "expected_full_submission": projected.total_bytes() + OUTER_AND_SUBMISSION_BYTES as f64 + framing_bytes as f64,
            "fixed_protocol": projected.fixed_bytes(),
            "fixed_breakdown": {
                "main_message_reveal": main_reveal,
                "main_randomness_reveal": main_randomness_reveal,
                "mask_reveals": mask_reveal,
                "masked_sumcheck_roots": fixed.masked_sumcheck_roots,
                "masked_sumcheck_auxiliaries": fixed.masked_sumcheck_auxiliary,
                "masked_sumcheck_wires": fixed.masked_sumcheck_wires,
                "code_switch_roots": fixed.code_switch_roots,
                "code_switch_ood_answers": fixed.code_switch_ood_answers,
                "base_case_roots": fixed.base_case_roots,
                "base_case_claim": fixed.base_case_claim,
                "grinding_nonces": fixed.grinding_nonces,
            },
            "expected_authentication_values": projected.authentication_value_bytes(),
            "expected_authentication_siblings": projected.authentication_sibling_bytes(),
            "expected_authentication_by_role": {
                "code_switch_source_values": projected.code_switch_source_value_bytes(),
                "code_switch_source_siblings": projected.code_switch_source_sibling_bytes(),
                "base_case_source_values": projected.base_case_source_value_bytes(),
                "base_case_source_siblings": projected.base_case_source_sibling_bytes(),
                "fresh_main_values": projected.fresh_main_value_bytes(),
                "fresh_main_siblings": projected.fresh_main_sibling_bytes(),
                "mask_values": projected.mask_value_bytes(),
                "mask_siblings": projected.mask_sibling_bytes(),
            },
            "expected_pcs_before_codec_framing": projected.total_bytes(),
            "fixed_non_pcs": OUTER_AND_SUBMISSION_BYTES,
            "expected_submission_before_pcs_codec_framing": projected.total_bytes()
                + OUTER_AND_SUBMISSION_BYTES as f64,
        },
        "geometry": {
            "main": main_geometry,
            "masks": mask_geometry,
            "maximum_checked_log": domain_max,
            "goldilocks_maximum_log": MAX_TWO_ADIC_LOG,
            "mask_retained_state_bytes": projected.mask_retained_state_bytes(),
            "initial_source_codeword_total_bytes": hiding.oracles()[0].codeword_rows() as u64 * hiding.oracles()[0].folding_width() as u64 * 8 * 3,
            "initial_source_tree_bytes": (2 * (hiding.oracles()[0].codeword_rows() as u64 * hiding.oracles()[0].folding_width() as u64 / ARITY as u64) - 1) * DIGEST_BYTES as u64,
            "fresh_main_tree_bytes": projected.fresh_main_retained_tree_bytes(),
            "scope": "Shape only. Codeword and tree byte counts are not total workspace or peak RSS.",
        },
    });
    if scalar_audit {
        let stir = security
            .report()
            .stir_report()
            .ok_or("missing STIR provenance")?;
        let johnson = matches!(
            security.report().model(),
            hypercat::WhirSoundnessModel::ProvenJohnsonBound
        );
        let stages: Vec<_> = hiding
            .oracles()
            .iter()
            .enumerate()
            .map(|(index, oracle)| {
                let (rate, eta) = if index == 0 {
                    (
                        2_f64.powi(-(schedule.log_blowup as i32)),
                        stir.initial_eta(),
                    )
                } else {
                    let stage = &stir.transitions()[index - 1];
                    (stage.rate(), stage.eta())
                };
                let group = hiding.mask_groups()[2 * index + 1];
                json!({"stage":index, "arity":oracle.folding_width(),
                "occupied_column_degree":oracle.occupied_rows(),
                "capacity_column_degree":oracle.capacity_rows(),
                "column_length":oracle.codeword_rows(),
                "nominal_rate":rate, "eta":eta,
                "agreement":if johnson { rate.sqrt()+eta } else { rate+eta },
                "mask_coefficients":group.code().message_coefficients(),
                "wire_degree":group.code().message_coefficients()-1})
            })
            .collect();
        let nonfold =
            stir.transitions()
                .iter()
                .fold(stir.final_query_error().grounded(), |bound, t| {
                    bound.maximum(t.out_of_domain_error()).maximum(
                        t.query_error()
                            .grounded()
                            .union(t.combination_error().grounded()),
                    )
                });
        output["scalar_fold_audit"] = json!({
            "scope":"inputs for offline scalar-fold analysis; does not alter the executable profile",
            "field_bits":GoldilocksQuadratic::LOG2_ORDER_LOWER_BOUND,
            "legacy_proximity_bits":security.report().proximity_error().bits(),
            "legacy_nonfold_proximity_bits":nonfold.bits(),
            "stages":stages});
    }
    Ok(output)
}

// Queries are sampled independently with replacement, then deduplicated.
fn expected_distinct_rows(rows: usize, queries: usize) -> f64 {
    if rows == 1 {
        return 1.0;
    }
    -(rows as f64) * ((queries as f64) * (-1.0 / rows as f64).ln_1p()).exp_m1()
}

/// Outer profiles for the Canopy join screen. Source storage never exceeds
/// the accepted log-blowup-three profile; grinding stays fixed at 24/26.
pub(crate) fn canopy_joint_candidates() -> Vec<Value> {
    canopy_joint_candidates_for_model(false).0
}

/// Keep the same source-storage and grinding limits in the Johnson comparison.
pub(crate) fn canopy_joint_candidates_for_model(johnson: bool) -> (Vec<Value>, Vec<Value>) {
    candidates_for_model(johnson, false)
}

pub(crate) fn scalar_fold_candidates(johnson: bool) -> (Vec<Value>, Vec<Value>) {
    candidates_for_model(johnson, true)
}

fn candidates_for_model(johnson: bool, scalar_audit: bool) -> (Vec<Value>, Vec<Value>) {
    fn append<const A: usize>(
        rows: &mut Vec<Value>,
        rejected: &mut Vec<Value>,
        johnson: bool,
        scalar_audit: bool,
    ) {
        for log_blowup in 1..=3 {
            for final_log_dimension in 1..=12 {
                let (parameters, security, shifts) = match transparent_for_model::<A>(
                    5,
                    final_log_dimension,
                    log_blowup,
                    24,
                    26,
                    johnson,
                ) {
                    Ok(value) => value,
                    Err(error) => {
                        rejected.push(json!({"fold_arity":A,"log_blowup":log_blowup,
                            "final_log_dimension":final_log_dimension,"stage":"transparent","error":error}));
                        continue;
                    }
                };
                for mask_log_blowup in 11..=14 {
                    let schedule = Schedule {
                        maximum_claims: 5,
                        fold_arity: A,
                        final_log_dimension,
                        log_blowup,
                        mask_log_blowup,
                        fresh_main_leaf_group_size: 4,
                        fold_grinding_bits: 24,
                        query_grinding_bits: 26,
                        joint_final_round_commitment: false,
                    };
                    match project_with_scalar_audit(
                        schedule,
                        &parameters,
                        &security,
                        &shifts,
                        scalar_audit,
                    ) {
                        Ok(projection) => {
                            rows.push(json!({"schedule":schedule,"projection":projection}))
                        }
                        Err(error) => rejected
                            .push(json!({"schedule":schedule,"stage":"hiding","error":error})),
                    }
                }
            }
        }
    }
    let mut rows = Vec::new();
    let mut rejected = Vec::new();
    append::<4>(&mut rows, &mut rejected, johnson, scalar_audit);
    append::<8>(&mut rows, &mut rejected, johnson, scalar_audit);
    append::<16>(&mut rows, &mut rejected, johnson, scalar_audit);
    (rows, rejected)
}

// Counts and flags of write_opening in the Goldilocks HZW2 codec. Field and
// digest payloads are byte-aligned in width; only this framing needs padding.
fn codec_framing_bits(rounds: usize, mask_groups: usize, sources: usize) -> usize {
    let sumchecks = rounds + 2;
    let round_sources = if rounds == 0 { 0 } else { sources + rounds - 1 };
    let base_sources = if rounds == 0 { sources } else { 1 };
    353 + 33 * sumchecks + 66 * rounds + 65 * (round_sources + base_sources) + 192 * mask_groups
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_framing_matches_accepted_direct_selector_wire() {
        assert_eq!(codec_framing_bits(3, 8, 3), 2642);
        assert_eq!(codec_framing_bits(3, 8, 3).div_ceil(8), 331);
        assert_eq!(expected_distinct_rows(2, 2), 1.5);
        assert_eq!(expected_distinct_rows(1, 10), 1.0);
    }
}
