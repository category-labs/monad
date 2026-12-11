//! Fixed-child-key recursive compression following the pinned Plonky2 size probe.
//!
//! The private leaf uses upstream ZK. Subsequent circuits verify its proof with a
//! constant child key and carry every public input. Serialized verifier data must
//! be authenticated by the caller; the saved artifact format does not do that.

use crate::accounting::{self, ByteBreakdown, CompactBound};
use crate::profiles::{InnerRepetitions, bind_inner_stage_domain};
use crate::submission::{self, StatementKind};
use anyhow::{Context, Result, anyhow, ensure};
use plonky2::{
    field::goldilocks_field::GoldilocksField,
    fri::{FriConfig, reduction_strategies::FriReductionStrategy},
    iop::witness::{PartialWitness, WitnessWrite},
    plonk::{
        circuit_builder::CircuitBuilder,
        circuit_data::{CircuitConfig, CircuitData, VerifierCircuitData},
        config::{
            AlgebraicHasher, GenericConfig, KeccakGoldilocksConfig, PoseidonGoldilocksConfig,
        },
        proof::{
            CompressedProofWithPublicInputs, ProofWithPublicInputs, ProofWithPublicInputsTarget,
        },
    },
    util::serialization::DefaultGateSerializer,
};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::{
    fs::{File, OpenOptions},
    io::{Read, Write},
    path::Path,
    time::Instant,
};

pub const D: usize = 2;
pub type F = GoldilocksField;
pub type PC = PoseidonGoldilocksConfig;
pub type KC = KeccakGoldilocksConfig;

#[derive(Serialize)]
pub struct StageStats {
    pub stage: String,
    pub gates_before_build: usize,
    pub rows: usize,
    pub degree_bits: usize,
    pub public_inputs: usize,
    pub config: CircuitConfig,
    pub fri_folds: Vec<usize>,
    pub raw_bytes: usize,
    pub compact_bytes: usize,
    pub raw_breakdown: ByteBreakdown,
    pub compact_breakdown: ByteBreakdown,
    pub compact_upper_bound: CompactBound,
    pub build_seconds: f64,
    pub prove_seconds: f64,
    pub verify_seconds: f64,
}

pub struct Stage<C: GenericConfig<D, F = F>> {
    pub proof: ProofWithPublicInputs<F, C, D>,
    pub verifier: VerifierCircuitData<F, C, D>,
    pub stats: StageStats,
}

pub fn prove_stage<C: GenericConfig<D, F = F>>(
    name: &str,
    builder: CircuitBuilder<F, D>,
    witness: PartialWitness<F>,
    expected: &[F],
) -> Result<Stage<C>> {
    ensure!(
        builder.num_public_inputs() == expected.len(),
        "public input count changed"
    );
    let gates_before_build = builder.num_gates();
    let start = Instant::now();
    let data: CircuitData<F, C, D> = builder.build::<C>();
    let build_seconds = start.elapsed().as_secs_f64();
    let start = Instant::now();
    let proof = data
        .prove(witness)
        .with_context(|| format!("proving {name}"))?;
    let prove_seconds = start.elapsed().as_secs_f64();
    ensure!(
        proof.public_inputs == expected,
        "{name}: public statement changed"
    );
    let verifier = data.verifier_data();
    drop(data);
    let start = Instant::now();
    verifier
        .verify(proof.clone())
        .with_context(|| format!("verifying {name}"))?;
    let verify_seconds = start.elapsed().as_secs_f64();
    let raw_bytes = proof.to_bytes().len();
    let compact = proof
        .clone()
        .compress(&verifier.verifier_only.circuit_digest, &verifier.common)?;
    let compact_bytes = compact.to_bytes().len();
    let raw_breakdown = accounting::raw_breakdown::<C>(&proof, raw_bytes)?;
    let compact_breakdown = accounting::compact_breakdown::<C>(&compact, compact_bytes)?;
    let compact_upper_bound = accounting::compact_upper_bound::<C>(&verifier.common)?;
    compact_upper_bound.check_measured(&compact_breakdown)?;
    verifier.verify_compressed(compact)?;
    let stats = StageStats {
        stage: name.to_owned(),
        gates_before_build,
        rows: verifier.common.degree(),
        degree_bits: verifier.common.degree_bits(),
        public_inputs: proof.public_inputs.len(),
        config: verifier.common.config.clone(),
        fri_folds: verifier.common.fri_params.reduction_arity_bits.clone(),
        raw_bytes,
        compact_bytes,
        raw_breakdown,
        compact_breakdown,
        compact_upper_bound,
        build_seconds,
        prove_seconds,
        verify_seconds,
    };
    Ok(Stage {
        proof,
        verifier,
        stats,
    })
}

pub fn recursive_stage<C: GenericConfig<D, F = F>, InnerC: GenericConfig<D, F = F>>(
    name: &str,
    child: &Stage<InnerC>,
    config: CircuitConfig,
    expected: &[F],
) -> Result<Stage<C>>
where
    InnerC::Hasher: AlgebraicHasher<F>,
{
    ensure!(
        child.proof.public_inputs == expected,
        "child statement mismatch"
    );
    let (mut builder, target) = recursive_builder(&child.verifier, config);
    bind_inner_stage_domain(&mut builder, name);
    let mut witness = PartialWitness::new();
    witness.set_proof_with_pis_target(&target, &child.proof)?;
    prove_stage::<C>(name, builder, witness, expected)
}

fn recursive_builder<InnerC: GenericConfig<D, F = F>>(
    child: &VerifierCircuitData<F, InnerC, D>,
    config: CircuitConfig,
) -> (CircuitBuilder<F, D>, ProofWithPublicInputsTarget<D>)
where
    InnerC::Hasher: AlgebraicHasher<F>,
{
    let mut builder = CircuitBuilder::<F, D>::new(config);
    let target = builder.add_virtual_proof_with_pis(&child.common);
    let child_vk = builder.constant_verifier_data(&child.verifier_only);
    builder.verify_proof::<InnerC>(&target, &child_vk, &child.common);
    builder.register_public_inputs(&target.public_inputs);
    (builder, target)
}

pub fn high_rate_config() -> CircuitConfig {
    high_rate_config_with_inner_repetitions(InnerRepetitions::default())
}

pub fn high_rate_config_with_inner_repetitions(
    inner_repetitions: InnerRepetitions,
) -> CircuitConfig {
    let standard = inner_repetitions.standard_config();
    CircuitConfig {
        fri_config: FriConfig {
            rate_bits: 7,
            num_query_rounds: 12,
            proof_of_work_bits: 16,
            ..standard.fri_config.clone()
        },
        ..standard
    }
}

pub fn terminal_config(rate_bits: usize) -> Result<CircuitConfig> {
    terminal_profile_config(match rate_bits {
        8 => "rate8-v1",
        9 => "rate9-v1",
        _ => return Err(anyhow!("legacy terminal rate bits must be 8 or 9")),
    })
}

/// Named experimental profiles pin the entire rate/query/grinding schedule.
pub fn terminal_profile_config(profile: &str) -> Result<CircuitConfig> {
    let (rate_bits, num_query_rounds, proof_of_work_bits) = match profile {
        "rate8-v1" => (8, 10, 20),
        "rate9-v1" => (9, 9, 20),
        "size37-v1" => (11, 7, 24),
        _ => return Err(anyhow!("unknown terminal profile {profile}")),
    };
    Ok(CircuitConfig {
        num_routed_wires: 37,
        zero_knowledge: false,
        fri_config: FriConfig {
            rate_bits,
            num_query_rounds,
            proof_of_work_bits,
            cap_height: 0,
            reduction_strategy: FriReductionStrategy::Fixed(vec![3, 3]),
            ..InnerRepetitions::Two.standard_config().fri_config
        },
        ..InnerRepetitions::Two.standard_config()
    })
}

#[derive(Serialize)]
pub struct SavedStats {
    pub raw_bytes: usize,
    pub compact_bytes: usize,
    pub verifier_bytes: usize,
    pub raw_sha256: String,
    pub compact_sha256: String,
    pub verifier_sha256: String,
    pub verified_after_deserialization: bool,
    pub verifier_trust: &'static str,
}

/// The caller owns output-directory validation. Files are never overwritten.
pub fn persist_final(stage: &Stage<KC>, out: &Path, expected: &[F]) -> Result<SavedStats> {
    let verifier = stage
        .verifier
        .to_bytes(&DefaultGateSerializer)
        .map_err(|e| anyhow!("encoding verifier data: {e:?}"))?;
    let raw = stage.proof.to_bytes();
    let compact = stage
        .proof
        .clone()
        .compress(
            &stage.verifier.verifier_only.circuit_digest,
            &stage.verifier.common,
        )?
        .to_bytes();
    let stats = verify_encoded(&verifier, &raw, &compact, expected)?;
    write_new(&out.join("final.verifier.bin"), &verifier)?;
    write_new(&out.join("final.proof.bin"), &raw)?;
    write_new(&out.join("final.compact.bin"), &compact)?;
    Ok(stats)
}

pub fn verify_saved(
    out: &Path,
    expected: &[F],
    trusted_vk_sha256: Option<&str>,
) -> Result<SavedStats> {
    let verifier = read_bounded(&out.join("final.verifier.bin"), 16 * 1024 * 1024)?;
    if let Some(digest) = trusted_vk_sha256 {
        ensure!(
            hex_digest(&verifier) == digest.to_ascii_lowercase(),
            "trusted verifier hash mismatch"
        );
    }
    let raw = read_bounded(&out.join("final.proof.bin"), 64 * 1024 * 1024)?;
    let compact = read_bounded(&out.join("final.compact.bin"), 64 * 1024 * 1024)?;
    verify_encoded(&verifier, &raw, &compact, expected)
}

#[derive(Serialize)]
pub struct CompactSavedStats {
    pub compact_bytes: usize,
    pub verifier_bytes: usize,
    pub compact_sha256: String,
    pub verifier_sha256: String,
    pub compact_breakdown: ByteBreakdown,
    pub verified_after_deserialization: bool,
    pub externally_supplied_verifier_hash_checked: bool,
}

/// Verifies using only the compact proof, authenticated verifier data, and
/// externally supplied public statement. No raw proof or neighboring report is read.
pub fn verify_compact_saved(
    out: &Path,
    expected: &[F],
    trusted_vk_sha256: &str,
) -> Result<CompactSavedStats> {
    // The pinned upstream decompressor indexes query maps using recomputed
    // Fiat-Shamir challenges. Malformed proofs can panic on a missing entry.
    // Keep this public input boundary fallible; no mutable verifier state is
    // retained or reused after an unwind. The upstream panic hook may log it.
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        verify_compact_saved_inner(out, expected, trusted_vk_sha256)
    }))
    .map_err(|_| anyhow!("malformed compact proof or verifier data rejected"))?
}

fn verify_compact_saved_inner(
    out: &Path,
    expected: &[F],
    trusted_vk_sha256: &str,
) -> Result<CompactSavedStats> {
    let verifier_bytes = read_bounded(&out.join("final.verifier.bin"), 16 * 1024 * 1024)?;
    ensure!(
        trusted_vk_sha256.len() == 64
            && trusted_vk_sha256.bytes().all(|b| b.is_ascii_hexdigit())
            && hex_digest(&verifier_bytes) == trusted_vk_sha256.to_ascii_lowercase(),
        "trusted verifier hash mismatch"
    );
    let verifier =
        VerifierCircuitData::<F, KC, D>::from_bytes(verifier_bytes.clone(), &DefaultGateSerializer)
            .map_err(|e| anyhow!("decoding externally trusted verifier data: {e:?}"))?;
    ensure!(
        verifier
            .to_bytes(&DefaultGateSerializer)
            .map_err(|e| anyhow!("encoding verifier data: {e:?}"))?
            == verifier_bytes,
        "verifier encoding is not canonical"
    );
    let compact_bytes = read_bounded(&out.join("final.compact.bin"), 64 * 1024 * 1024)?;
    let proof = CompressedProofWithPublicInputs::<F, KC, D>::from_bytes(
        compact_bytes.clone(),
        &verifier.common,
    )?;
    ensure!(
        proof.to_bytes() == compact_bytes,
        "compact proof encoding is not canonical"
    );
    ensure!(
        proof.public_inputs == expected,
        "compact proof has the wrong statement"
    );
    let compact_breakdown = accounting::compact_breakdown::<KC>(&proof, compact_bytes.len())?;
    verifier.verify_compressed(proof)?;
    Ok(CompactSavedStats {
        compact_bytes: compact_bytes.len(),
        verifier_bytes: verifier_bytes.len(),
        compact_sha256: hex_digest(&compact_bytes),
        verifier_sha256: hex_digest(&verifier_bytes),
        compact_breakdown,
        verified_after_deserialization: true,
        externally_supplied_verifier_hash_checked: true,
    })
}

#[derive(Serialize)]
pub struct SubmissionStats {
    pub submission_bytes: usize,
    pub submission_sha256: String,
    pub complete_bound_bytes: usize,
    pub header_bytes: usize,
    pub statement_bytes: usize,
    pub omitted_public_bytes: usize,
    pub stock_compact_bytes: usize,
    pub reconstructed_stock_sha256: String,
    pub verifier_sha256: String,
    pub verifier_bytes: usize,
    pub statement_kind: &'static str,
    pub stock_compact_breakdown: ByteBreakdown,
    pub verified: bool,
}

/// Write the sole per-batch payload. The verifier definition is registered separately.
pub fn persist_submission(
    stage: &Stage<KC>,
    out: &Path,
    statement: &[u8],
    kind: StatementKind,
    expected: &[F; 68],
) -> Result<SubmissionStats> {
    let verifier = stage
        .verifier
        .to_bytes(&DefaultGateSerializer)
        .map_err(|e| anyhow!("encoding verifier data: {e:?}"))?;
    let digest: [u8; 32] = Sha256::digest(&verifier).into();
    let compact = stage
        .proof
        .clone()
        .compress(
            &stage.verifier.verifier_only.circuit_digest,
            &stage.verifier.common,
        )?
        .to_bytes();
    let encoded = submission::encode(digest, kind, statement, &compact, expected)?;
    let stats = verify_submission_encoded(
        &verifier,
        &encoded,
        &hex_digest(&verifier),
        kind,
        Some(statement),
        |_| Ok(*expected),
    )?;
    write_new(&out.join("final.submission.bin"), &encoded)?;
    Ok(stats)
}

/// Read only a submission and externally authenticated verifier data. The mapping
/// is the caller's registered statement interpretation, never supplied by the proof.
pub fn verify_submission_saved<M>(
    out: &Path,
    kind: StatementKind,
    trusted_vk_sha256: &str,
    expected_statement: Option<&[u8]>,
    mapping: M,
) -> Result<SubmissionStats>
where
    M: FnOnce(&[u8]) -> Result<[F; 68]>,
{
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let verifier = read_bounded(&out.join("final.verifier.bin"), 16 * 1024 * 1024)?;
        let encoded = read_bounded(
            &out.join("final.submission.bin"),
            submission::MAX_SUBMISSION_BYTES,
        )?;
        verify_submission_encoded(
            &verifier,
            &encoded,
            trusted_vk_sha256,
            kind,
            expected_statement,
            mapping,
        )
    }))
    .map_err(|_| anyhow!("malformed submission or verifier data rejected"))?
}

fn verify_submission_encoded<M>(
    verifier_bytes: &[u8],
    encoded: &[u8],
    trusted_vk_sha256: &str,
    kind: StatementKind,
    expected_statement: Option<&[u8]>,
    mapping: M,
) -> Result<SubmissionStats>
where
    M: FnOnce(&[u8]) -> Result<[F; 68]>,
{
    let verifier_sha256 = hex_digest(verifier_bytes);
    ensure!(
        trusted_vk_sha256.len() == 64
            && trusted_vk_sha256
                .bytes()
                .all(|byte| byte.is_ascii_hexdigit())
            && verifier_sha256 == trusted_vk_sha256.to_ascii_lowercase(),
        "trusted verifier hash mismatch"
    );
    let digest: [u8; 32] = Sha256::digest(verifier_bytes).into();
    let decoded = submission::decode(encoded, digest, kind)?;
    if let Some(expected) = expected_statement {
        ensure!(
            decoded.statement == expected,
            "submission differs from expected statement"
        );
    }
    let expected = mapping(decoded.statement)?;
    let compact_bytes = submission::reconstruct(decoded.body, &expected)?;
    let verifier = VerifierCircuitData::<F, KC, D>::from_bytes(
        verifier_bytes.to_vec(),
        &DefaultGateSerializer,
    )
    .map_err(|e| anyhow!("decoding externally trusted verifier data: {e:?}"))?;
    ensure!(
        verifier
            .to_bytes(&DefaultGateSerializer)
            .map_err(|e| anyhow!("encoding verifier data: {e:?}"))?
            == verifier_bytes,
        "verifier encoding is not canonical"
    );
    ensure!(
        verifier.common.num_public_inputs == 68,
        "submission requires 68 public words"
    );
    let proof = CompressedProofWithPublicInputs::<F, KC, D>::from_bytes(
        compact_bytes.clone(),
        &verifier.common,
    )?;
    ensure!(
        proof.to_bytes() == compact_bytes,
        "compact proof encoding is not canonical"
    );
    ensure!(
        proof.public_inputs == expected,
        "reconstructed public inputs mismatch"
    );
    ensure!(
        submission::encode(digest, kind, decoded.statement, &compact_bytes, &expected)? == encoded,
        "submission encoding is not canonical"
    );
    let stock_compact_breakdown = accounting::compact_breakdown::<KC>(&proof, compact_bytes.len())?;
    let bound = accounting::compact_upper_bound::<KC>(&verifier.common)?;
    bound.check_measured(&stock_compact_breakdown)?;
    let complete_bound_bytes = bound
        .breakdown
        .total
        .checked_sub(submission::PUBLIC_INPUT_BYTES)
        .and_then(|n| n.checked_add(submission::HEADER_BYTES + submission::STATEMENT_BYTES))
        .ok_or_else(|| anyhow!("invalid submission bound"))?;
    ensure!(
        encoded.len() <= complete_bound_bytes,
        "submission exceeds circuit size bound"
    );
    verifier.verify_compressed(proof)?;
    Ok(SubmissionStats {
        submission_bytes: encoded.len(),
        submission_sha256: hex_digest(encoded),
        complete_bound_bytes,
        header_bytes: submission::HEADER_BYTES,
        statement_bytes: submission::STATEMENT_BYTES,
        omitted_public_bytes: submission::PUBLIC_INPUT_BYTES,
        stock_compact_bytes: compact_bytes.len(),
        reconstructed_stock_sha256: hex_digest(&compact_bytes),
        verifier_sha256,
        verifier_bytes: verifier_bytes.len(),
        statement_kind: match kind {
            StatementKind::Synthetic => "synthetic",
            StatementKind::Registered => "registered",
        },
        stock_compact_breakdown,
        verified: true,
    })
}

/// Harness check: every carried word must affect the terminal proof's verification.
pub fn check_public_input_mutations(stage: &Stage<KC>) -> Result<usize> {
    use plonky2::field::types::Field;
    for index in 0..stage.proof.public_inputs.len() {
        let mut changed = stage.proof.clone();
        changed.public_inputs[index] += F::ONE;
        ensure!(
            stage.verifier.verify(changed).is_err(),
            "terminal accepted changed public input {index}"
        );
    }
    Ok(stage.proof.public_inputs.len())
}

fn verify_encoded(
    verifier_bytes: &[u8],
    raw_bytes: &[u8],
    compact_bytes: &[u8],
    expected: &[F],
) -> Result<SavedStats> {
    let verifier = VerifierCircuitData::<F, KC, D>::from_bytes(
        verifier_bytes.to_vec(),
        &DefaultGateSerializer,
    )
    .map_err(|e| anyhow!("decoding externally trusted verifier data: {e:?}"))?;
    ensure!(
        verifier
            .to_bytes(&DefaultGateSerializer)
            .map_err(|e| anyhow!("encoding verifier data: {e:?}"))?
            == verifier_bytes,
        "verifier encoding is not canonical"
    );
    let raw = ProofWithPublicInputs::<F, KC, D>::from_bytes(raw_bytes.to_vec(), &verifier.common)?;
    let compact = CompressedProofWithPublicInputs::<F, KC, D>::from_bytes(
        compact_bytes.to_vec(),
        &verifier.common,
    )?;
    ensure!(
        raw.to_bytes() == raw_bytes,
        "raw proof encoding is not canonical"
    );
    ensure!(
        compact.to_bytes() == compact_bytes,
        "compact proof encoding is not canonical"
    );
    ensure!(
        raw.public_inputs == expected,
        "raw proof has the wrong registered statement"
    );
    ensure!(
        compact.public_inputs == expected,
        "compact proof has the wrong registered statement"
    );
    verifier.verify(raw.clone())?;
    verifier.verify_compressed(compact.clone())?;
    let decompressed =
        compact.decompress(&verifier.verifier_only.circuit_digest, &verifier.common)?;
    ensure!(
        decompressed == raw,
        "compact and raw artifacts describe different proofs"
    );
    Ok(SavedStats {
        raw_bytes: raw_bytes.len(),
        compact_bytes: compact_bytes.len(),
        verifier_bytes: verifier_bytes.len(),
        raw_sha256: hex_digest(raw_bytes),
        compact_sha256: hex_digest(compact_bytes),
        verifier_sha256: hex_digest(verifier_bytes),
        verified_after_deserialization: true,
        verifier_trust: "Verifier data is an externally trusted input. A hash stored beside the proof does not authenticate its circuit.",
    })
}

pub fn write_new(path: &Path, bytes: &[u8]) -> Result<()> {
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut file = options
        .open(path)
        .with_context(|| format!("creating {}", path.display()))?;
    file.write_all(bytes)?;
    Ok(())
}

pub fn read_bounded(path: &Path, limit: usize) -> Result<Vec<u8>> {
    let file = File::open(path).with_context(|| format!("opening {}", path.display()))?;
    let length = file.metadata()?.len();
    ensure!(length <= limit as u64, "input exceeds size limit");
    let mut bytes = Vec::with_capacity(length as usize);
    file.take(limit as u64 + 1).read_to_end(&mut bytes)?;
    ensure!(bytes.len() <= limit, "input grew beyond size limit");
    Ok(bytes)
}

fn hex_digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use plonky2::field::types::Field;

    #[test]
    fn inner_repetitions_leave_terminal_profiles_at_two() -> Result<()> {
        let repetitions = InnerRepetitions::Three;
        assert_eq!(repetitions.standard_config().num_challenges, 3);
        let high_rate = high_rate_config_with_inner_repetitions(repetitions);
        assert_eq!(high_rate.num_challenges, 3);
        assert_eq!(
            high_rate,
            CircuitConfig {
                num_challenges: 3,
                ..high_rate_config()
            }
        );
        for profile in ["rate8-v1", "rate9-v1", "size37-v1"] {
            assert_eq!(terminal_profile_config(profile)?.num_challenges, 2);
        }
        Ok(())
    }

    fn synthetic_leaf(alternate_key: bool) -> Result<(Stage<PC>, Vec<F>)> {
        let mut builder =
            CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_zk_config());
        let two = builder.constant(F::from_canonical_u64(2));
        let three = builder.constant(F::from_canonical_u64(3));
        let key_bound = builder.add_virtual_target();
        builder.connect(key_bound, if alternate_key { three } else { two });
        let x = builder.add_virtual_target();
        // Consume the bound target in a real gate, so changing its constant
        // changes the routed copy constraints and therefore the child key.
        let bound_product = builder.mul(key_bound, x);
        let product_witness = builder.add_virtual_target();
        builder.connect(bound_product, product_witness);
        let square = builder.mul(x, x);
        builder.register_public_input(square);
        let mut expected = vec![F::from_canonical_u64(49)];
        for index in 1..68 {
            let value = F::from_canonical_usize(index);
            let target = builder.constant(value);
            builder.register_public_input(target);
            expected.push(value);
        }
        let mut witness = PartialWitness::new();
        witness.set_target(x, F::from_canonical_u64(7))?;
        witness.set_target(
            product_witness,
            F::from_canonical_u64(if alternate_key { 21 } else { 14 }),
        )?;
        witness.set_target(
            key_bound,
            F::from_canonical_u64(if alternate_key { 3 } else { 2 }),
        )?;
        let child = prove_stage::<PC>("synthetic_leaf", builder, witness, &expected)?;
        Ok((child, expected))
    }

    /// Small arithmetic fixture; this does not instantiate the ZisK verifier.
    #[test]
    fn synthetic_fixed_key_recursion_carries_68_publics_and_serializes() -> Result<()> {
        let (child, expected) = synthetic_leaf(false)?;
        let (other_child, other_expected) = synthetic_leaf(true)?;
        ensure!(expected == other_expected);
        ensure!(
            child.verifier.common == other_child.verifier.common,
            "negative fixture must have compatible common data"
        );
        ensure!(
            child.verifier.verifier_only != other_child.verifier.verifier_only,
            "negative fixture must have a different verifier key"
        );
        let (builder, target) =
            recursive_builder(&child.verifier, CircuitConfig::standard_recursion_config());
        let data = builder.build::<KC>();
        let mut witness = PartialWitness::new();
        witness.set_proof_with_pis_target(&target, &child.proof)?;
        let proof = data.prove(witness)?;
        let parent_vk = data.verifier_data();
        parent_vk.verify(proof.clone())?;
        ensure!(proof.public_inputs == expected);
        let mut wrong_witness = PartialWitness::new();
        wrong_witness.set_proof_with_pis_target(&target, &other_child.proof)?;
        if let Ok(wrong_proof) = data.prove(wrong_witness) {
            ensure!(
                parent_vk.verify(wrong_proof).is_err(),
                "parent accepted a proof from a different child verifier key"
            );
        }
        let verifier = parent_vk
            .to_bytes(&DefaultGateSerializer)
            .map_err(|e| anyhow!("encoding synthetic verifier: {e:?}"))?;
        let raw = proof.to_bytes();
        let compact = proof
            .clone()
            .compress(&parent_vk.verifier_only.circuit_digest, &parent_vk.common)?
            .to_bytes();
        verify_encoded(&verifier, &raw, &compact, &expected)?;
        for index in [0, 67] {
            let mut changed = proof.clone();
            changed.public_inputs[index] += F::ONE;
            ensure!(
                parent_vk.verify(changed).is_err(),
                "changed public input accepted"
            );
        }
        let mut wrong_expected = expected;
        wrong_expected[67] += F::ONE;
        ensure!(verify_encoded(&verifier, &raw, &compact, &wrong_expected).is_err());
        Ok(())
    }
}
