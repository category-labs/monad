//! Same-geometry projection for the experimental rate-11 terminal profile.
//!
//! This module does not build a circuit or generate a cryptographic proof. The
//! synthetic serializer fixture has placeholder values and hashes. Its purpose
//! is to check the wire bound through the stock codec without allocating LDEs.

use std::{collections::BTreeSet, mem::size_of};

use anyhow::{Result, anyhow, ensure};
use plonky2::{
    field::{extension::Extendable, polynomial::PolynomialCoeffs, types::Field},
    fri::{
        proof::{CompressedFriProof, CompressedFriQueryRounds, FriInitialTreeProof, FriQueryStep},
        reduction_strategies::FriReductionStrategy,
    },
    hash::{merkle_proofs::MerkleProof, merkle_tree::MerkleCap},
    plonk::{
        circuit_data::{CircuitConfig, CommonCircuitData, VerifierCircuitData},
        config::{GenericConfig, Hasher, KeccakGoldilocksConfig},
        proof::{CompressedProof, CompressedProofWithPublicInputs, OpeningSet},
    },
    util::serialization::DefaultGateSerializer,
};
use serde::Serialize;
use sha2::{Digest as _, Sha256};

use crate::{
    D, F,
    accounting::{self, ByteBreakdown, CompactBound},
};

type KC = KeccakGoldilocksConfig;
type H = <KC as GenericConfig<D>>::Hasher;
type Hash = <H as Hasher<F>>::Hash;
type E = <F as Extendable<D>>::Extension;

pub const PROFILE_ID: &str = "experimental-keccak-r11-q7-g24-v1";
const STATEMENT_AND_ENVELOPE: usize = 209 + 60;
const TARGET_BYTES: usize = 40_000;

#[derive(Debug, Serialize)]
pub struct SyntheticCodecCheck {
    pub scope: &'static str,
    pub cryptographic_proof: bool,
    pub encoded_bytes: usize,
    pub exact_roundtrip: bool,
    pub reaches_common_data_bound: bool,
    pub queried_indices: Vec<usize>,
    pub initial_path_siblings: Vec<usize>,
    pub fold_path_siblings: Vec<Vec<usize>>,
    pub breakdown: ByteBreakdown,
}

#[derive(Debug, Serialize)]
pub struct MemoryProjection {
    pub lde_rows: usize,
    pub initial_oracle_columns: [usize; 4],
    pub field_storage_bytes: usize,
    pub digest_storage_bytes: usize,
    pub leaf_vector_header_bytes: usize,
    pub retained_initial_leaf_payload_bytes: usize,
    pub retained_initial_leaf_headers_bytes: usize,
    pub retained_initial_digest_and_cap_bytes: usize,
    pub retained_initial_trees_lower_bound_bytes: usize,
    pub wire_transpose_payload_lower_bound_bytes: usize,
    pub wire_transpose_headers_bytes: usize,
    pub wire_transpose_preprocessed_digests_bytes: usize,
    pub wire_transpose_known_allocations_lower_bound_bytes: usize,
    pub lower_bound_only: bool,
    pub rss_upper_bound_established: bool,
    pub source_basis: &'static str,
    pub exclusions: &'static str,
}

#[derive(Debug, Serialize)]
pub struct PreflightReport {
    pub format: &'static str,
    pub profile_id: &'static str,
    pub trusted_source_verifier_sha256: Option<String>,
    pub source_config: CircuitConfig,
    pub proposed_config: CircuitConfig,
    pub projected_degree_bits: usize,
    pub fixed_geometry_assumed: bool,
    pub circuit_built: bool,
    pub cryptographic_proof_generated: bool,
    pub security_certified: bool,
    pub upstream_heuristic_score: usize,
    pub size_bound: CompactBound,
    pub stock_compact_bytes: usize,
    pub serialized_public_input_bytes: usize,
    pub reconstructed_statement_and_envelope_budget_bytes: usize,
    pub projected_complete_submission_bytes: usize,
    pub target_bytes: usize,
    pub projected_margin_bytes: usize,
    pub submission_codec_exercised: bool,
    pub synthetic_stock_codec: SyntheticCodecCheck,
    pub memory: MemoryProjection,
    pub limitations: &'static str,
}

/// Authenticate and canonically decode a saved Keccak verifier before projecting.
/// The expected digest must come from an independently trusted registration.
pub fn from_trusted_verifier_bytes(
    bytes: &[u8],
    expected_sha256: &str,
    proposed: &CircuitConfig,
) -> Result<PreflightReport> {
    ensure!(
        bytes.len() <= 16 * 1024 * 1024,
        "verifier metadata exceeds size limit"
    );
    let digest = format!("{:x}", Sha256::digest(bytes));
    ensure!(
        expected_sha256.len() == 64
            && expected_sha256.bytes().all(|byte| byte.is_ascii_hexdigit())
            && digest == expected_sha256.to_ascii_lowercase(),
        "trusted source verifier digest mismatch"
    );
    let verifier =
        VerifierCircuitData::<F, KC, D>::from_bytes(bytes.to_vec(), &DefaultGateSerializer)
            .map_err(|error| anyhow!("decoding trusted source verifier: {error:?}"))?;
    ensure!(
        verifier
            .to_bytes(&DefaultGateSerializer)
            .map_err(|error| anyhow!("encoding source verifier: {error:?}"))?
            == bytes,
        "source verifier encoding is not canonical"
    );
    let mut report = project(&verifier.common, proposed)?;
    report.trusted_source_verifier_sha256 = Some(digest);
    Ok(report)
}

/// Project only the selected rate/query/grinding changes. This common-data clone
/// is accounting metadata, not a new verifier key or a constructed circuit.
pub fn project(
    source: &CommonCircuitData<F, D>,
    proposed: &CircuitConfig,
) -> Result<PreflightReport> {
    ensure!(
        source.degree_bits() == 12
            && source.config.num_wires == 135
            && source.config.num_routed_wires == 37
            && source.num_constants == 6
            && source.num_partial_products == 4
            && source.quotient_degree_factor == 8
            && source.config.num_challenges == 2
            && source.num_lookup_polys == 0
            && source.num_lookup_selectors == 0
            && source.luts.is_empty()
            && source.num_public_inputs == 68
            && !source.config.zero_knowledge
            && !source.fri_params.hiding
            && source.fri_params.reduction_arity_bits == [3, 3]
            && source.fri_params.config == source.config.fri_config,
        "source differs from the measured 68-public-word terminal geometry"
    );
    ensure!(
        proposed.fri_config.rate_bits == 11
            && proposed.fri_config.num_query_rounds == 7
            && proposed.fri_config.proof_of_work_bits == 24
            && proposed.fri_config.cap_height == 0
            && matches!(&proposed.fri_config.reduction_strategy,
                FriReductionStrategy::Fixed(folds) if folds.as_slice() == [3, 3]),
        "proposed config is not the named rate11/query7/grinding24 profile"
    );
    let mut allowed = source.config.clone();
    allowed.fri_config = proposed.fri_config.clone();
    ensure!(
        allowed == *proposed,
        "preflight cannot change PLONK circuit configuration"
    );
    let mut projected = source.clone();
    projected.config = proposed.clone();
    projected.fri_params = proposed.fri_config.fri_params(source.degree_bits(), false);
    let size_bound = accounting::compact_upper_bound::<KC>(&projected)?;
    ensure!(
        size_bound.breakdown.total == 37_634,
        "named compact bound changed"
    );
    ensure!(
        size_bound.breakdown.public_inputs == 544,
        "public-input encoding changed"
    );
    let synthetic_stock_codec = synthetic_maximum_shape(&projected, &size_bound)?;
    let stock_compact_bytes = size_bound.breakdown.total;
    let serialized_public_input_bytes = size_bound.breakdown.public_inputs;
    let complete = stock_compact_bytes - serialized_public_input_bytes + STATEMENT_AND_ENVELOPE;
    ensure!(
        complete == 37_359,
        "named complete-submission projection changed"
    );
    let memory = memory_projection(&size_bound)?;
    Ok(PreflightReport {
        format: "plonky2-terminal-shape-preflight-v1",
        profile_id: PROFILE_ID,
        trusted_source_verifier_sha256: None,
        source_config: source.config.clone(),
        proposed_config: proposed.clone(),
        projected_degree_bits: source.degree_bits(),
        fixed_geometry_assumed: true,
        circuit_built: false,
        cryptographic_proof_generated: false,
        security_certified: false,
        upstream_heuristic_score: 7 * 11 + 24,
        stock_compact_bytes,
        serialized_public_input_bytes,
        reconstructed_statement_and_envelope_budget_bytes: STATEMENT_AND_ENVELOPE,
        projected_complete_submission_bytes: complete,
        target_bytes: TARGET_BYTES,
        projected_margin_bytes: TARGET_BYTES - complete,
        submission_codec_exercised: false,
        synthetic_stock_codec,
        memory,
        size_bound,
        limitations: "Projection assumes the rebuilt terminal retains the guarded common-data geometry. The stock codec fixture is not a valid proof. The 269-byte reconstructed-statement envelope is a separate codec budget, not exercised here. The score is upstream heuristic accounting; inner Poseidon and recursive composition assumptions remain. No application ZisK proof or peak-RSS bound is established.",
    })
}

/// Allocate only a small synthetic proof shape. No Merkle tree or codeword is
/// built. Balanced query indices attain the binary-frontier bound at all folds.
fn synthetic_maximum_shape(
    common: &CommonCircuitData<F, D>,
    bound: &CompactBound,
) -> Result<SyntheticCodecCheck> {
    let height = bound.initial_tree_height;
    let indices: Vec<_> = (0..bound.query_rounds)
        .map(|index| index.reverse_bits() >> (usize::BITS as usize - height))
        .collect();
    let initial_paths = compressed_path_lengths(height, &indices)?;
    let placeholder = <H as Hasher<F>>::hash_no_pad(&[]);
    let cap = MerkleCap::<F, H>(vec![placeholder]);
    let initial_trees_proofs = indices
        .iter()
        .zip(&initial_paths)
        .map(|(&index, &siblings)| {
            let initial = FriInitialTreeProof {
                evals_proofs: bound
                    .initial_leaf_field_elements
                    .iter()
                    .map(|&width| {
                        (
                            vec![F::ZERO; width],
                            MerkleProof {
                                siblings: vec![placeholder; siblings],
                            },
                        )
                    })
                    .collect(),
            };
            (index, initial)
        })
        .collect();
    let mut shifted_indices = indices.clone();
    let mut steps = Vec::with_capacity(common.fri_params.reduction_arity_bits.len());
    let mut fold_paths = Vec::with_capacity(steps.capacity());
    for (stage, &bits) in common.fri_params.reduction_arity_bits.iter().enumerate() {
        for index in &mut shifted_indices {
            *index >>= bits;
        }
        ensure!(
            shifted_indices
                .iter()
                .copied()
                .collect::<BTreeSet<_>>()
                .len()
                == indices.len(),
            "synthetic maximum query rows collided after folding"
        );
        let paths = compressed_path_lengths(bound.fold_tree_heights[stage], &shifted_indices)?;
        steps.push(
            shifted_indices
                .iter()
                .zip(&paths)
                .map(|(&index, &siblings)| {
                    (
                        index,
                        FriQueryStep {
                            evals: vec![E::ZERO; bound.fold_leaf_extension_elements[stage]],
                            merkle_proof: MerkleProof {
                                siblings: vec![placeholder; siblings],
                            },
                        },
                    )
                })
                .collect(),
        );
        fold_paths.push(paths);
    }
    let proof = CompressedProofWithPublicInputs::<F, KC, D> {
        public_inputs: vec![F::ZERO; common.num_public_inputs],
        proof: CompressedProof {
            wires_cap: cap.clone(),
            plonk_zs_partial_products_cap: cap.clone(),
            quotient_polys_cap: cap.clone(),
            openings: OpeningSet {
                constants: vec![E::ZERO; common.num_constants],
                plonk_sigmas: vec![E::ZERO; common.config.num_routed_wires],
                wires: vec![E::ZERO; common.config.num_wires],
                plonk_zs: vec![E::ZERO; common.config.num_challenges],
                plonk_zs_next: vec![E::ZERO; common.config.num_challenges],
                partial_products: vec![
                    E::ZERO;
                    common.num_partial_products * common.config.num_challenges
                ],
                quotient_polys: vec![
                    E::ZERO;
                    common.quotient_degree_factor * common.config.num_challenges
                ],
                lookup_zs: Vec::new(),
                lookup_zs_next: Vec::new(),
            },
            opening_proof: CompressedFriProof {
                commit_phase_merkle_caps: vec![cap; steps.len()],
                query_round_proofs: CompressedFriQueryRounds {
                    indices: indices.clone(),
                    initial_trees_proofs,
                    steps,
                },
                final_poly: PolynomialCoeffs::new(vec![
                    E::ZERO;
                    common.fri_params.final_poly_len()
                ]),
                pow_witness: F::ZERO,
            },
        },
    };
    let encoded = proof.to_bytes();
    let breakdown = accounting::compact_breakdown::<KC>(&proof, encoded.len())?;
    bound.check_measured(&breakdown)?;
    ensure!(
        encoded.len() == bound.breakdown.total,
        "synthetic shape did not attain maximum"
    );
    let decoded = CompressedProofWithPublicInputs::<F, KC, D>::from_bytes(encoded.clone(), common)?;
    ensure!(
        decoded.to_bytes() == encoded,
        "synthetic stock codec roundtrip changed bytes"
    );
    Ok(SyntheticCodecCheck {
        scope: "Synthetic maximum-frontier stock serialization; placeholder hashes and fields; not a cryptographic proof",
        cryptographic_proof: false,
        encoded_bytes: encoded.len(),
        exact_roundtrip: true,
        reaches_common_data_bound: true,
        queried_indices: indices,
        initial_path_siblings: initial_paths,
        fold_path_siblings: fold_paths,
        breakdown,
    })
}

/// Reproduce the pinned path compressor's known-node schedule using only O(qh)
/// indices. This counts witnesses; it does not compute or validate their hashes.
fn compressed_path_lengths(height: usize, indices: &[usize]) -> Result<Vec<usize>> {
    ensure!(
        height < usize::BITS as usize,
        "tree height exceeds machine indices"
    );
    let leaves = 1usize << height;
    let mut known = BTreeSet::new();
    for &index in indices {
        ensure!(index < leaves, "query index outside tree");
        let mut node = leaves + index;
        while node > 1 {
            known.insert(node);
            node >>= 1;
        }
    }
    let mut result = Vec::with_capacity(indices.len());
    for &index in indices {
        let mut node = leaves + index;
        let mut siblings = 0;
        while node > 1 {
            if known.insert(node ^ 1) {
                siblings += 1;
            }
            node >>= 1;
            known.insert(node);
        }
        result.push(siblings);
    }
    Ok(result)
}

fn memory_projection(bound: &CompactBound) -> Result<MemoryProjection> {
    ensure!(
        usize::BITS == 64,
        "memory projection is for the local 64-bit build"
    );
    let rows = 1usize << bound.initial_tree_height;
    let columns = bound.initial_leaf_field_elements;
    ensure!(
        columns == [43, 135, 10, 16],
        "unexpected terminal oracle widths"
    );
    let field_bytes = size_of::<F>();
    let hash_bytes = size_of::<Hash>();
    let vec_bytes = size_of::<Vec<F>>();
    let initial_values = rows * columns.iter().sum::<usize>() * field_bytes;
    let initial_headers = 4 * rows * vec_bytes;
    // Each tree owns 2(N-1) internal/leaf digests plus one cap digest.
    let one_tree_digests = (2 * rows - 1) * hash_bytes;
    let initial_digests = 4 * one_tree_digests;
    // from_coeffs keeps all column-major LDE vectors while transpose allocates
    // row-major leaves. During the wire commitment, preprocessing is retained.
    let transpose_values = rows * (columns[0] + 2 * columns[1]) * field_bytes;
    let transpose_headers = 2 * rows * vec_bytes;
    Ok(MemoryProjection {
        lde_rows: rows,
        initial_oracle_columns: columns,
        field_storage_bytes: field_bytes,
        digest_storage_bytes: hash_bytes,
        leaf_vector_header_bytes: vec_bytes,
        retained_initial_leaf_payload_bytes: initial_values,
        retained_initial_leaf_headers_bytes: initial_headers,
        retained_initial_digest_and_cap_bytes: initial_digests,
        retained_initial_trees_lower_bound_bytes: initial_values
            + initial_headers
            + initial_digests,
        wire_transpose_payload_lower_bound_bytes: transpose_values,
        wire_transpose_headers_bytes: transpose_headers,
        wire_transpose_preprocessed_digests_bytes: one_tree_digests,
        wire_transpose_known_allocations_lower_bound_bytes: transpose_values
            + transpose_headers
            + one_tree_digests,
        lower_bound_only: true,
        rss_upper_bound_established: false,
        source_basis: "Pinned fri/oracle.rs::from_coeffs/lde_values, util::transpose, hash/merkle_tree.rs::MerkleTree, and plonk/prover.rs retain the initial trees and duplicate the current oracle payload during transpose.",
        exclusions: "Allocator metadata/fragmentation, FFT roots and temporaries, polynomial coefficients, FRI arrays/trees, circuit and witness data, other processes, and page residency. These are live-allocation lower bounds, not a peak-RSS or available-memory guarantee.",
    })
}
