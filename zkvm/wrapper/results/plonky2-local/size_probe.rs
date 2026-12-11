//! Complete proof-size probe following `test_size_optimized_recursion`.
//!
//! Example: cargo run --release -p plonky2 --example size_probe -- --out /tmp/probe
//! Replay without building a circuit: size_probe --verify-only /tmp/probe
//! The statement and circuit construction are reproducible. ZK randomness is supplied by
//! the upstream prover, so proof bytes, shared Merkle paths, and timings vary between runs.
//! This small arithmetic fixture measures a recursive wrapper, not a ZisK verifier.

use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use anyhow::{anyhow, ensure, Context, Result};
use plonky2::field::extension::Extendable;
use plonky2::field::goldilocks_field::GoldilocksField;
use plonky2::field::types::{Field, PrimeField64};
use plonky2::fri::proof::{FriInitialTreeProof, FriQueryStep};
use plonky2::fri::reduction_strategies::FriReductionStrategy;
use plonky2::fri::FriConfig;
use plonky2::gates::noop::NoopGate;
use plonky2::hash::merkle_tree::MerkleCap;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::{CircuitConfig, CircuitData, VerifierCircuitData};
use plonky2::plonk::config::{
    AlgebraicHasher, GenericConfig, Hasher, KeccakGoldilocksConfig, PoseidonGoldilocksConfig,
};
use plonky2::plonk::proof::{CompressedProofWithPublicInputs, OpeningSet, ProofWithPublicInputs};
use plonky2::util::serialization::{DefaultGateSerializer, IoResult, Write};
use serde::Serialize;
use serde_json::{json, Value};
use structopt::StructOpt;

const D: usize = 2;
type F = GoldilocksField;
type E = <F as Extendable<D>>::Extension;
type PC = PoseidonGoldilocksConfig;
type KC = KeccakGoldilocksConfig;
const CONTEXT: [u64; 3] = [0x73697a655f70726f, 1, 20261203];

#[derive(Debug, StructOpt)]
#[structopt(name = "size_probe")]
struct Options {
    /// Explicitly select the default: enable upstream ZK on the private arithmetic leaf.
    #[structopt(long, conflicts_with = "no-leaf-zk")]
    leaf_zk: bool,
    /// Disable leaf masking for a size comparison; this mode does not claim privacy.
    #[structopt(long, conflicts_with = "leaf-zk")]
    no_leaf_zk: bool,
    /// Enable upstream ZK on the final Keccak wrapper as well.
    #[structopt(long)]
    terminal_zk: bool,
    /// Noop rows added to the real leaf relation before upstream padding and ZK rows.
    #[structopt(long, default_value = "4000")]
    leaf_noops: usize,
    /// Number of standard recursion stages before the high-rate and final stages.
    #[structopt(long, default_value = "1")]
    standard_rounds: usize,
    #[structopt(long, default_value = "8")]
    final_rate_bits: usize,
    #[structopt(long, default_value = "10")]
    final_queries: usize,
    /// Explicit FRI reduction arity bits, e.g. 3,3,3; otherwise use upstream MinSize.
    #[structopt(long)]
    final_folds: Option<String>,
    /// Directory for all four stages' proof bytes, public verifier data, and JSON reports.
    #[structopt(long, parse(from_os_str), default_value = "size-probe-artifacts")]
    out: PathBuf,
    /// Verify saved final proof files using only saved public verifier data and statement.
    #[structopt(long, parse(from_os_str))]
    verify_only: Option<PathBuf>,
}

struct Stage<C: GenericConfig<D, F = F>> {
    proof: ProofWithPublicInputs<F, C, D>,
    verifier: VerifierCircuitData<F, C, D>,
}

/// Count actual upstream encodings outside the timed prover/verifier operations.
/// One reusable buffer retains capacity across components and does not copy witnesses.
#[derive(Default)]
struct Meter(Vec<u8>);

impl Meter {
    fn bytes(&mut self, write: impl FnOnce(&mut Vec<u8>) -> IoResult<()>) -> Result<usize> {
        self.0.clear();
        write(&mut self.0).map_err(|e| anyhow!("component serialization: {e:?}"))?;
        Ok(self.0.len())
    }
}

/// Disjoint categories: authentication excludes path-length bytes, which are framing.
#[derive(Default, Serialize)]
struct Breakdown {
    commitment_caps: usize,
    opening_values: usize,
    fri_commitment_caps: usize,
    fri_initial_values: usize,
    fri_initial_authentication: usize,
    fri_fold_values: usize,
    fri_fold_authentication: usize,
    terminal_polynomial: usize,
    pow_witness: usize,
    public_inputs: usize,
    framing: usize,
    total: usize,
}

impl Breakdown {
    fn finish(mut self, actual: usize) -> Result<Self> {
        self.total = self.commitment_caps
            + self.opening_values
            + self.fri_commitment_caps
            + self.fri_initial_values
            + self.fri_initial_authentication
            + self.fri_fold_values
            + self.fri_fold_authentication
            + self.terminal_polynomial
            + self.pow_witness
            + self.public_inputs
            + self.framing;
        ensure!(
            self.total == actual,
            "byte accounting mismatch: {} != {actual}",
            self.total
        );
        Ok(self)
    }

    fn initial<C: GenericConfig<D, F = F>>(
        &mut self,
        meter: &mut Meter,
        initial: &FriInitialTreeProof<F, C::Hasher>,
    ) -> Result<()> {
        for (values, path) in &initial.evals_proofs {
            self.fri_initial_values += meter.bytes(|w| w.write_field_vec(values))?;
            let framing = meter.bytes(|w| w.write_u8(path.siblings.len() as u8))?;
            self.fri_initial_authentication +=
                meter.bytes(|w| w.write_merkle_proof(path))? - framing;
            self.framing += framing;
        }
        Ok(())
    }

    fn fold<C: GenericConfig<D, F = F>>(
        &mut self,
        meter: &mut Meter,
        step: &FriQueryStep<F, C::Hasher, D>,
    ) -> Result<()> {
        self.fri_fold_values += meter.bytes(|w| w.write_field_ext_vec::<F, D>(&step.evals))?;
        let framing = meter.bytes(|w| w.write_u8(step.merkle_proof.siblings.len() as u8))?;
        self.fri_fold_authentication +=
            meter.bytes(|w| w.write_merkle_proof(&step.merkle_proof))? - framing;
        self.framing += framing;
        Ok(())
    }
}

fn fixed_bytes<C: GenericConfig<D, F = F>>(
    meter: &mut Meter,
    caps: [&MerkleCap<F, C::Hasher>; 3],
    openings: &OpeningSet<F, D>,
    fri_caps: &[MerkleCap<F, C::Hasher>],
    terminal: &[E],
    pow: F,
    public_inputs: &[F],
) -> Result<Breakdown> {
    let mut b = Breakdown::default();
    for cap in caps {
        b.commitment_caps += meter.bytes(|w| w.write_merkle_cap(cap))?;
    }
    b.opening_values = meter.bytes(|w| w.write_opening_set(openings))?;
    for cap in fri_caps {
        b.fri_commitment_caps += meter.bytes(|w| w.write_merkle_cap(cap))?;
    }
    b.terminal_polynomial = meter.bytes(|w| w.write_field_ext_vec::<F, D>(terminal))?;
    b.pow_witness = meter.bytes(|w| w.write_field(pow))?;
    b.public_inputs = meter.bytes(|w| w.write_field_vec(public_inputs))?;
    Ok(b)
}

fn raw_breakdown<C: GenericConfig<D, F = F>>(
    proof: &ProofWithPublicInputs<F, C, D>,
    size: usize,
) -> Result<Breakdown> {
    let p = &proof.proof;
    let fri = &p.opening_proof;
    let mut meter = Meter::default();
    let mut b = fixed_bytes::<C>(
        &mut meter,
        [
            &p.wires_cap,
            &p.plonk_zs_partial_products_cap,
            &p.quotient_polys_cap,
        ],
        &p.openings,
        &fri.commit_phase_merkle_caps,
        &fri.final_poly.coeffs,
        fri.pow_witness,
        &proof.public_inputs,
    )?;
    b.framing += meter.bytes(|w| w.write_usize(proof.public_inputs.len()))?;
    for query in &fri.query_round_proofs {
        b.initial::<C>(&mut meter, &query.initial_trees_proof)?;
        for step in &query.steps {
            b.fold::<C>(&mut meter, step)?;
        }
    }
    b.finish(size)
}

fn compact_breakdown<C: GenericConfig<D, F = F>>(
    proof: &CompressedProofWithPublicInputs<F, C, D>,
    size: usize,
) -> Result<Breakdown> {
    let p = &proof.proof;
    let fri = &p.opening_proof;
    let mut meter = Meter::default();
    let mut b = fixed_bytes::<C>(
        &mut meter,
        [
            &p.wires_cap,
            &p.plonk_zs_partial_products_cap,
            &p.quotient_polys_cap,
        ],
        &p.openings,
        &fri.commit_phase_merkle_caps,
        &fri.final_poly.coeffs,
        fri.pow_witness,
        &proof.public_inputs,
    )?;
    for &index in &fri.query_round_proofs.indices {
        b.framing += meter.bytes(|w| w.write_u32(index as u32))?;
    }
    // The serializer sorts these maps. Their order cannot affect their total byte count.
    for initial in fri.query_round_proofs.initial_trees_proofs.values() {
        b.initial::<C>(&mut meter, initial)?;
    }
    for layer in &fri.query_round_proofs.steps {
        for step in layer.values() {
            b.fold::<C>(&mut meter, step)?;
        }
    }
    b.finish(size)
}

fn opening_lengths(openings: &OpeningSet<F, D>) -> Value {
    json!({
        "constants": openings.constants.len(), "sigmas": openings.plonk_sigmas.len(),
        "wires": openings.wires.len(), "zs": openings.plonk_zs.len(),
        "zs_next": openings.plonk_zs_next.len(), "partial_products": openings.partial_products.len(),
        "quotient": openings.quotient_polys.len(), "lookup_zs": openings.lookup_zs.len(),
        "lookup_zs_next": openings.lookup_zs_next.len(),
    })
}

fn write_json(path: &Path, value: &Value) -> Result<()> {
    fs::write(path, serde_json::to_vec_pretty(value)?)
        .with_context(|| format!("write {}", path.display()))
}

fn expected_statement() -> Vec<F> {
    [49, CONTEXT[0], CONTEXT[1], CONTEXT[2]]
        .map(F::from_canonical_u64)
        .to_vec()
}

fn finish_stage<C: GenericConfig<D, F = F>>(
    name: &str,
    builder: CircuitBuilder<F, D>,
    witness: PartialWitness<F>,
    construction_seconds: f64,
    out: &Path,
) -> Result<Stage<C>> {
    let gates_before_build = builder.num_gates();
    let start = Instant::now();
    let data: CircuitData<F, C, D> = builder.build::<C>();
    let build_seconds = start.elapsed().as_secs_f64();
    let start = Instant::now();
    let proof = data.prove(witness)?;
    let prove_seconds = start.elapsed().as_secs_f64();
    ensure!(
        proof.public_inputs == expected_statement(),
        "{name}: statement changed"
    );
    let verifier = data.verifier_data();
    drop(data);

    let proof_to_verify = proof.clone();
    let start = Instant::now();
    verifier.verify(proof_to_verify)?;
    let verify_seconds = start.elapsed().as_secs_f64();
    let start = Instant::now();
    let raw = proof.to_bytes();
    let serialize_raw_seconds = start.elapsed().as_secs_f64();
    let start = Instant::now();
    let raw_restored = ProofWithPublicInputs::<F, C, D>::from_bytes(raw.clone(), &verifier.common)?;
    let decode_raw_seconds = start.elapsed().as_secs_f64();
    ensure!(proof == raw_restored, "{name}: raw proof roundtrip");
    let start = Instant::now();
    verifier.verify(raw_restored)?;
    let verify_raw_roundtrip_seconds = start.elapsed().as_secs_f64();

    let proof_to_compress = proof.clone();
    let start = Instant::now();
    let compressed =
        proof_to_compress.compress(&verifier.verifier_only.circuit_digest, &verifier.common)?;
    let compress_seconds = start.elapsed().as_secs_f64();
    let start = Instant::now();
    let compact = compressed.to_bytes();
    let serialize_compact_seconds = start.elapsed().as_secs_f64();
    let start = Instant::now();
    let compact_restored =
        CompressedProofWithPublicInputs::<F, C, D>::from_bytes(compact.clone(), &verifier.common)?;
    let decode_compact_seconds = start.elapsed().as_secs_f64();
    ensure!(
        compressed == compact_restored,
        "{name}: compact proof roundtrip"
    );
    let proof_to_verify = compact_restored.clone();
    let start = Instant::now();
    verifier.verify_compressed(proof_to_verify)?;
    let verify_compact_seconds = start.elapsed().as_secs_f64();
    let start = Instant::now();
    let decompressed =
        compact_restored.decompress(&verifier.verifier_only.circuit_digest, &verifier.common)?;
    let decompress_seconds = start.elapsed().as_secs_f64();
    ensure!(
        proof == decompressed,
        "{name}: decompress(compress(proof)) differs"
    );

    // Mutate each carried public value, including the application context, without changing
    // the proof. This checks that recursion did not merely discard the child's statement.
    for i in 0..proof.public_inputs.len() {
        let mut changed = proof.clone();
        changed.public_inputs[i] += F::ONE;
        ensure!(
            verifier.verify(changed).is_err(),
            "{name}: accepted mutated public input {i}"
        );
    }

    let verifier_bytes = verifier
        .to_bytes(&DefaultGateSerializer)
        .map_err(|e| anyhow!("verifier encode: {e:?}"))?;
    let restored_verifier =
        VerifierCircuitData::<F, C, D>::from_bytes(verifier_bytes.clone(), &DefaultGateSerializer)
            .map_err(|e| anyhow!("verifier decode: {e:?}"))?;
    ensure!(
        restored_verifier == verifier,
        "{name}: public verifier roundtrip"
    );
    restored_verifier.verify_compressed(compressed.clone())?;

    let common = &verifier.common;
    let report = json!({
        "stage": name,
        "security_status": "upstream target 100 bits; conjectured FRI; not certified; recursive Poseidon assumptions remain",
        "config": common.config,
        "rows": common.degree(), "degree_bits": common.degree_bits(),
        "gates_before_build": gates_before_build,
        "num_constants": common.num_constants, "num_partial_products": common.num_partial_products,
        "quotient_degree_factor": common.quotient_degree_factor,
        "reduction_arity_bits": common.fri_params.reduction_arity_bits,
        "fri_hiding": common.fri_params.hiding,
        "hash_bytes": <C::Hasher as Hasher<F>>::HASH_SIZE,
        "hash_config": std::any::type_name::<C>(),
        "opening_vector_lengths": opening_lengths(&proof.proof.openings),
        "terminal_coefficients": proof.proof.opening_proof.final_poly.coeffs.len(),
        "public_inputs": proof.public_inputs.iter().map(|x| x.to_canonical_u64()).collect::<Vec<_>>(),
        "raw_bytes": raw.len(), "compact_bytes": compact.len(),
        "public_verifier_data_bytes": verifier_bytes.len(),
        "raw_breakdown": raw_breakdown::<C>(&proof, raw.len())?,
        "compact_breakdown": compact_breakdown::<C>(&compressed, compact.len())?,
        "seconds": {
            "construct": construction_seconds, "build": build_seconds, "prove": prove_seconds,
            "verify": verify_seconds, "compress": compress_seconds, "decompress": decompress_seconds,
            "serialize_raw": serialize_raw_seconds, "decode_raw": decode_raw_seconds,
            "verify_raw_roundtrip": verify_raw_roundtrip_seconds,
            "serialize_compact": serialize_compact_seconds, "decode_compact": decode_compact_seconds,
            "verify_compact": verify_compact_seconds,
        },
        "checks": {"raw_roundtrip": true, "compact_roundtrip": true, "decompression_identity": true,
            "public_verifier_roundtrip": true, "mutated_public_inputs_rejected": 4},
    });
    fs::write(out.join(format!("{name}.proof.bin")), raw)?;
    fs::write(out.join(format!("{name}.compact.bin")), compact)?;
    fs::write(out.join(format!("{name}.verifier.bin")), verifier_bytes)?;
    write_json(&out.join(format!("{name}.json")), &report)?;
    println!("{}", serde_json::to_string(&report)?);
    Ok(Stage { proof, verifier })
}

fn leaf(config: CircuitConfig, noops: usize, out: &Path) -> Result<Stage<PC>> {
    let start = Instant::now();
    let mut builder = CircuitBuilder::<F, D>::new(config);
    let private_x = builder.add_virtual_target();
    let y = builder.mul(private_x, private_x);
    builder.register_public_input(y);
    for value in CONTEXT {
        let context = builder.constant(F::from_canonical_u64(value));
        builder.register_public_input(context);
    }
    for _ in 0..noops {
        builder.add_gate(NoopGate, vec![]);
    }
    let mut witness = PartialWitness::new();
    witness.set_target(private_x, F::from_canonical_u64(7))?;
    finish_stage("leaf", builder, witness, start.elapsed().as_secs_f64(), out)
}

fn recurse<C: GenericConfig<D, F = F>, InnerC: GenericConfig<D, F = F>>(
    name: &str,
    child: &Stage<InnerC>,
    config: CircuitConfig,
    out: &Path,
) -> Result<Stage<C>>
where
    InnerC::Hasher: AlgebraicHasher<F>,
{
    let start = Instant::now();
    let mut builder = CircuitBuilder::<F, D>::new(config);
    let target = builder.add_virtual_proof_with_pis(&child.verifier.common);
    let child_vk = builder.constant_verifier_data(&child.verifier.verifier_only);
    builder.verify_proof::<InnerC>(&target, &child_vk, &child.verifier.common);
    builder.register_public_inputs(&target.public_inputs);
    let mut witness = PartialWitness::new();
    witness.set_proof_with_pis_target(&target, &child.proof)?;
    finish_stage(name, builder, witness, start.elapsed().as_secs_f64(), out)
}

fn verify_saved(out: &Path) -> Result<()> {
    let verifier = VerifierCircuitData::<F, KC, D>::from_bytes(
        fs::read(out.join("final.verifier.bin"))?,
        &DefaultGateSerializer,
    )
    .map_err(|e| anyhow!("public verifier decode: {e:?}"))?;
    let raw_bytes = fs::read(out.join("final.proof.bin"))?;
    let compact_bytes = fs::read(out.join("final.compact.bin"))?;
    let raw = ProofWithPublicInputs::<F, KC, D>::from_bytes(raw_bytes.clone(), &verifier.common)?;
    let compact = CompressedProofWithPublicInputs::<F, KC, D>::from_bytes(
        compact_bytes.clone(),
        &verifier.common,
    )?;
    ensure!(raw.to_bytes() == raw_bytes, "raw encoding is not canonical");
    ensure!(
        compact.to_bytes() == compact_bytes,
        "compact encoding is not canonical"
    );
    ensure!(
        raw.public_inputs == expected_statement(),
        "wrong raw statement"
    );
    ensure!(
        compact.public_inputs == expected_statement(),
        "wrong compact statement"
    );
    let start = Instant::now();
    verifier.verify(raw.clone())?;
    let raw_seconds = start.elapsed().as_secs_f64();
    let start = Instant::now();
    verifier.verify_compressed(compact)?;
    let compact_seconds = start.elapsed().as_secs_f64();
    for i in 0..raw.public_inputs.len() {
        let mut changed = raw.clone();
        changed.public_inputs[i] += F::ONE;
        ensure!(
            verifier.verify(changed).is_err(),
            "accepted mutated public input {i}"
        );
    }
    println!(
        "{}",
        json!({"mode": "public_only_replay", "verified": true,
        "raw_bytes": raw_bytes.len(), "compact_bytes": compact_bytes.len(),
        "raw_verify_seconds": raw_seconds, "compact_verify_seconds": compact_seconds,
        "mutated_public_inputs_rejected": 4,
        "verifier_key_trust": "saved public key is an externally trusted input, not authenticated by this file format"})
    );
    Ok(())
}

fn main() -> Result<()> {
    let options = Options::from_args_safe()?;
    if let Some(out) = &options.verify_only {
        return verify_saved(out);
    }
    ensure!(
        (1..=12).contains(&options.final_rate_bits),
        "final rate bits must be in 1..=12"
    );
    ensure!(
        (1..=128).contains(&options.final_queries),
        "final queries must be in 1..=128"
    );
    ensure!(
        (1..=4).contains(&options.standard_rounds),
        "standard rounds must be in 1..=4"
    );
    ensure!(
        options.final_rate_bits * options.final_queries + 20 >= 100,
        "final parameters fail the upstream rate*queries+PoW >= 100 check"
    );
    let strategy = match &options.final_folds {
        None => FriReductionStrategy::MinSize(None),
        Some(value) => {
            let bits = value
                .split(',')
                .map(str::parse::<usize>)
                .collect::<std::result::Result<Vec<_>, _>>()
                .context("--final-folds requires comma-separated integers")?;
            ensure!(
                !bits.is_empty() && bits.iter().all(|b| (1..=8).contains(b)),
                "each final fold arity bit count must be in 1..=8"
            );
            FriReductionStrategy::Fixed(bits)
        }
    };
    fs::create_dir_all(&options.out)?;
    let leaf_zk = options.leaf_zk || !options.no_leaf_zk;
    let metadata = json!({
        "mode": "recursive_size_probe", "leaf_zk": leaf_zk, "terminal_zk": options.terminal_zk,
        "leaf_noops": options.leaf_noops, "standard_rounds": options.standard_rounds,
        "final_rate_bits": options.final_rate_bits, "final_queries": options.final_queries,
        "final_folds": options.final_folds,
        "fixture": "private x*x=y; padded with noops; public [y, context0, context1, context2]",
        "child_verifier_key": "circuit constant at every recursion layer",
        "randomness": "upstream prover randomness; proof bytes are not deterministic",
        "security_status": "100-bit upstream configuration target, not certification; default Poseidon remains in recursive chain",
        "security_limitations": "upstream README notes approximately 95-bit default Poseidon security; final KeccakGoldilocksConfig still uses Poseidon InnerHasher",
        "public_inputs": expected_statement().iter().map(|x| x.to_canonical_u64()).collect::<Vec<_>>(),
        "rayon_num_threads": std::env::var("RAYON_NUM_THREADS").ok(),
    });
    write_json(&options.out.join("run.json"), &metadata)?;
    println!("{metadata}");
    let standard = CircuitConfig::standard_recursion_config();
    let mut current = leaf(
        CircuitConfig {
            zero_knowledge: leaf_zk,
            ..standard.clone()
        },
        options.leaf_noops,
        &options.out,
    )?;
    for i in 0..options.standard_rounds {
        let name = if options.standard_rounds == 1 {
            "standard".to_owned()
        } else {
            format!("standard_{}", i + 1)
        };
        current = recurse::<PC, PC>(&name, &current, standard.clone(), &options.out)?;
    }
    let high_rate = CircuitConfig {
        fri_config: FriConfig {
            rate_bits: 7,
            num_query_rounds: 12,
            proof_of_work_bits: 16,
            ..standard.fri_config.clone()
        },
        ..standard
    };
    let third = recurse::<PC, PC>("high_rate", &current, high_rate.clone(), &options.out)?;
    drop(current);
    let final_config = CircuitConfig {
        num_routed_wires: 37,
        zero_knowledge: options.terminal_zk,
        fri_config: FriConfig {
            rate_bits: options.final_rate_bits,
            num_query_rounds: options.final_queries,
            proof_of_work_bits: 20,
            cap_height: 0,
            reduction_strategy: strategy,
        },
        ..high_rate
    };
    let final_stage = recurse::<KC, PC>("final", &third, final_config, &options.out)?;
    drop(final_stage);
    drop(third);
    verify_saved(&options.out)
}
