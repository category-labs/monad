//! Complete research wrapper: private proving and separately invoked public verification.
#[cfg(feature = "aes-grinding")]
use hypercat::FiatShamirTranscript;
use hypercat::{
    CryptographicRandomSource, Field, Goldilocks as F, RandomSource, WhirHidingGroupedCommitment,
};
use monad_zisk_relation::{
    Result,
    hypercat_bridge::{Bridge, BridgeLimits},
    lower,
    profile::{FLAG_WIRE, Profile, R1CS_SHA256},
    prover_parameters::{
        COMPRESSION_PROFILE, Parameters, Proof, ProverWorkspace, Snark, Transcript,
        VerifierWorkspace, WITNESS_COLUMNS,
    },
    r1cs::{MAX_R1CS_BYTES, R1cs},
    submission,
};
use serde::{Deserialize, Serialize};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    path::{Path, PathBuf},
    time::Instant,
};

const RELATION_ID: &str = "15f548b97be1711506a514c1feea4bf1b3714b4497e9935ea80f3f815b7e5da9";
const PACKAGE_FORMAT: &str = "monad-zisk-public-package-v3";
const TRANSCRIPT_DOMAIN: &[u8] = b"monad/zisk-wrapper/direct-selectors/submission-v1";
type GroupedCommitment = WhirHidingGroupedCommitment<[u8; 32]>;

#[cfg(feature = "profile-internals")]
fn internal_profile(
    outer: &hypercat::profiling::hyperplonk::Report,
    pcs: &hypercat::profiling::whir::Report,
) -> serde_json::Value {
    use hypercat::profiling::{hyperplonk, whir};
    let outer_phases: Vec<_> = hyperplonk::Phase::ALL
        .iter()
        .map(|&phase| json!({"name":phase.name(),"nanoseconds":outer.phase_ns(phase),"calls":outer.phase_calls(phase)}))
        .collect();
    let outer_details: Vec<_> = hyperplonk::Detail::ALL
        .iter()
        .map(|&detail| json!({"name":detail.name(),"nanoseconds":outer.detail_ns(detail),"calls":outer.detail_calls(detail)}))
        .collect();
    let pcs_phases: Vec<_> = whir::Phase::ALL
        .iter()
        .map(|&phase| json!({"name":phase.name(),"nanoseconds":pcs.phase_ns(phase),"calls":pcs.phase_calls(phase)}))
        .collect();
    let pcs_details: Vec<_> = whir::Detail::ALL
        .iter()
        .map(|&detail| json!({"name":detail.name(),"nanoseconds":pcs.detail_ns(detail),"calls":pcs.detail_calls(detail)}))
        .collect();
    json!({
        "format":"monad-zisk-prover-profile-v1",
        "scope":"one Snark::prove call; current-thread timers",
        "accounting":"outer phases are disjoint; details are nested; WHIR counters overlap outer phases; do not sum across these categories",
        "hyperplonk":{"wall_nanoseconds":outer.wall_ns(),"instrumented_nanoseconds":outer.instrumented_ns(),"phases":outer_phases,"details":outer_details},
        "whir":{"wall_nanoseconds":pcs.wall_ns(),"instrumented_nanoseconds":pcs.instrumented_ns(),"phases":pcs_phases,"details":pcs_details}
    })
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    format: String,
    pcs_profile: String,
    r1cs_sha256: String,
    relation_sha256: String,
    profile_sha256: String,
    parameter_id: String,
    pcs_parameter_id: String,
    fixed_commitments: Vec<String>,
    selector_digest: String,
}

impl Manifest {
    fn validate_direct_selectors(&self) -> Result<[u8; 32]> {
        if self.format != PACKAGE_FORMAT
            || self.pcs_profile != COMPRESSION_PROFILE
            || self.r1cs_sha256 != R1CS_SHA256
            || self.relation_sha256 != RELATION_ID
            || !self.fixed_commitments.is_empty()
        {
            return Err("unsupported direct-selector public package".into());
        }
        unhex::<32>(&self.selector_digest)
    }
}

struct OsEntropy;
impl RandomSource for OsEntropy {
    type Error = hypercat::Error;
    fn fill_bytes(&mut self, output: &mut [u8]) -> std::result::Result<(), Self::Error> {
        getrandom::fill(output).map_err(|_| hypercat::Error::BackendFailure)
    }
}
impl CryptographicRandomSource for OsEntropy {}

fn main() {
    if let Err(error) = run() {
        eprintln!("wrapper: {error}");
        std::process::exit(1);
    }
}
fn run() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    match args.first().and_then(|arg|arg.to_str()) {
        Some("prove") if args.len()==6=>prove(&args[1..].iter().map(PathBuf::from).collect::<Vec<_>>()),
        Some("verify"|"verify-and-test") if args.len()==4=>verify(Path::new(&args[1]),args[2].to_str().ok_or("package digest is not UTF-8")?,Path::new(&args[3]),args[0]=="verify-and-test"),
        _=>Err("usage: wrapper prove CIRCUIT RAW STATEMENT PROFILE NEW_OUT_DIR | wrapper verify[-and-test] PUBLIC_PACKAGE_DIR TRUSTED_MANIFEST_SHA256 SUBMISSION".into()),
    }
}
fn read(path: &Path, limit: usize) -> Result<Vec<u8>> {
    let file = File::open(path)?;
    if file.metadata()?.len() > limit as u64 {
        return Err("file exceeds limit".into());
    }
    let mut bytes = Vec::new();
    file.take(limit as u64 + 1).read_to_end(&mut bytes)?;
    if bytes.len() > limit {
        return Err("file grew beyond limit".into());
    }
    Ok(bytes)
}
fn write_new(path: &Path, bytes: &[u8]) -> Result<()> {
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut file = options.open(path)?;
    file.write_all(bytes)?;
    Ok(())
}
fn directory(path: &Path) -> Result<()> {
    let builder = fs::DirBuilder::new();
    #[cfg(unix)]
    let builder = {
        use std::os::unix::fs::DirBuilderExt;
        let mut builder = builder;
        builder.mode(0o700);
        builder
    };
    builder.create(path)?;
    Ok(())
}
fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}
fn unhex<const N: usize>(text: &str) -> Result<[u8; N]> {
    if text.len() != 2 * N
        || !text
            .bytes()
            .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
    {
        return Err("noncanonical hexadecimal value".into());
    }
    let mut bytes = [0; N];
    for (i, byte) in bytes.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&text[2 * i..2 * i + 2], 16)?;
    }
    Ok(bytes)
}
fn hash(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}
fn transcript(package: &[u8; 32]) -> Transcript {
    let mut transcript = Transcript::new(TRANSCRIPT_DOMAIN);
    transcript.absorb(b"registered-package", package);
    transcript
}

fn checked_witness_commitment(proof: &Proof) -> Result<&GroupedCommitment> {
    let commitment = proof
        .witness_commitment()
        .ok_or("missing witness commitment")?;
    if commitment.polynomial_count() != WITNESS_COLUMNS {
        return Err("witness commitment does not bind exactly three columns".into());
    }
    Ok(commitment)
}

fn load_relation(
    bytes: &[u8],
    profile: &Profile,
) -> Result<(monad_zisk_relation::ir::Relation, Bridge)> {
    profile.check_r1cs_bytes(bytes)?;
    let source = R1cs::parse(bytes)?;
    profile.check_source(&source)?;
    let relation = lower::compile(&source, FLAG_WIRE, 1 << 24)?;
    if relation.digest() != RELATION_ID {
        return Err("compiled relation identity changed".into());
    }
    let bridge = Bridge::compile(&relation, BridgeLimits::default())?;
    Ok((relation, bridge))
}

fn prove(paths: &[PathBuf]) -> Result<()> {
    let whole = Instant::now();
    let mut stages = serde_json::Map::new();
    let circuit_bytes = read(&paths[0], MAX_R1CS_BYTES)?;
    let profile_bytes = read(&paths[3], 16384)?;
    let profile = Profile::from_json(&profile_bytes)?;
    let statement = read(&paths[2], 209)?;
    let publics = profile.expected_publics(&statement)?;
    let raw_bytes = read(&paths[1], 336368 * 8)?;
    if raw_bytes.len() != 336368 * 8 {
        return Err("wrong raw witness length".into());
    }
    let raw: Vec<_> = raw_bytes
        .chunks_exact(8)
        .map(|bytes| {
            let value = u64::from_le_bytes(bytes.try_into().unwrap());
            if value < F::MODULUS {
                Ok(F::from(value))
            } else {
                Err("noncanonical raw field")
            }
        })
        .collect::<std::result::Result<_, _>>()?;
    directory(&paths[4])?;
    let public_dir = paths[4].join("public");
    directory(&public_dir)?;
    eprintln!("Compiling the registered public relation");
    let start = Instant::now();
    let (relation, bridge) = load_relation(&circuit_bytes, &profile)?;
    stages.insert(
        "relation_and_index_seconds".into(),
        json!(start.elapsed().as_secs_f64()),
    );
    let start = Instant::now();
    let values = relation.assign(&raw)?;
    let witness = bridge.materialize_witness(&relation, &values)?;
    drop(values);
    drop(raw);
    let instance = bridge.materialize_instance(&publics)?;
    stages.insert(
        "lowering_and_placement_seconds".into(),
        json!(start.elapsed().as_secs_f64()),
    );
    let start = Instant::now();
    bridge.check(&witness.each_ref().map(Vec::as_slice), &publics)?;
    stages.insert(
        "preflight_validation_seconds".into(),
        json!(start.elapsed().as_secs_f64()),
    );
    drop(relation);
    let circuit = bridge.into_circuit();
    let parameters = Parameters::for_circuit(&circuit)?;
    eprintln!("Preparing calibrated PCS domains and workspace");
    let start = Instant::now();
    let prepared = parameters.prepare()?;
    let pcs = parameters.pcs(&prepared)?;
    let mut entropy = OsEntropy;
    let mut pcs_workspace = prepared.prover_workspace(&parameters, 1, &mut entropy)?;
    stages.insert(
        "pcs_preparation_seconds".into(),
        json!(start.elapsed().as_secs_f64()),
    );
    eprintln!("Compiling direct selectors and the MulPerm index");
    let start = Instant::now();
    let key = Snark::preprocess_direct_selectors(
        circuit,
        &pcs,
        &mut pcs_workspace,
        monad_zisk_relation::prover_parameters::MAX_SELECTOR_SLOTS,
    )?;
    let ledger = parameters.calibrate(key.circuit(), key.mulperm_index())?;
    stages.insert(
        "preprocessing_seconds".into(),
        json!(start.elapsed().as_secs_f64()),
    );
    if !key.fixed_commitments().is_empty() {
        return Err("direct selectors must not produce fixed PCS commitments".into());
    }
    let selector_digest = key
        .direct_selector_digest()
        .ok_or("missing direct selector binding")?;
    let manifest = Manifest {
        format: PACKAGE_FORMAT.to_owned(),
        pcs_profile: COMPRESSION_PROFILE.to_owned(),
        r1cs_sha256: R1CS_SHA256.to_owned(),
        relation_sha256: RELATION_ID.to_owned(),
        profile_sha256: hex(&hash(&profile_bytes)),
        parameter_id: hex(&key.parameter_id()),
        pcs_parameter_id: hex(parameters.hiding.parameter_id()),
        fixed_commitments: vec![],
        selector_digest: hex(&selector_digest),
    };
    let manifest_bytes = serde_json::to_vec_pretty(&manifest)?;
    let package_id = hash(&manifest_bytes);
    write_new(&public_dir.join("circuit.r1cs"), &circuit_bytes)?;
    write_new(&public_dir.join("profile.json"), &profile_bytes)?;
    write_new(&public_dir.join("manifest.json"), &manifest_bytes)?;
    write_new(
        &public_dir.join("ledger.json"),
        &serde_json::to_vec_pretty(&ledger)?,
    )?;
    eprintln!("Preparing outer proof workspace");
    let start = Instant::now();
    let mut outer_workspace = ProverWorkspace::new(key.circuit(), key.mulperm_index())?;
    let mut proof =
        Proof::new_direct_selectors(key.circuit(), key.mulperm_index(), parameters.opening()?)?;
    stages.insert(
        "outer_workspace_seconds".into(),
        json!(start.elapsed().as_secs_f64()),
    );
    let retained_outer = outer_workspace.retained_field_bytes();
    let retained_pcs = pcs_workspace.retained_bytes();
    eprintln!(
        "Retained outer field workspace: {retained_outer} bytes; PCS workspace: {retained_pcs} bytes"
    );
    let mut proofs = Vec::new();
    let mut first_roots: Option<([u8; 32], [u8; 32])> = None;
    for repetition in 0..2 {
        eprintln!("Proving complete wrapper {repetition}");
        let start = Instant::now();
        #[cfg(feature = "profile-internals")]
        {
            hypercat::profiling::whir::begin();
            hypercat::profiling::hyperplonk::begin();
        }
        let prove_result = Snark::prove(
            &key,
            &pcs,
            &[&instance],
            &witness.each_ref().map(Vec::as_slice),
            &mut entropy,
            &mut transcript(&package_id),
            &mut proof,
            &mut outer_workspace,
            &mut pcs_workspace,
        );
        #[cfg(feature = "profile-internals")]
        let measured = (
            hypercat::profiling::hyperplonk::finish(),
            hypercat::profiling::whir::finish(),
        );
        let prove_seconds = start.elapsed().as_secs_f64();
        prove_result?;
        #[cfg(feature = "profile-internals")]
        write_new(
            &paths[4].join(format!("profile-{repetition}.json")),
            &serde_json::to_vec_pretty(&internal_profile(&measured.0, &measured.1))?,
        )?;
        let witness_commitment = checked_witness_commitment(&proof)?;
        let roots = (
            witness_commitment.root(),
            proof.mask_precommitment().ok_or("missing mask root")?,
        );
        if let Some(first) = first_roots {
            if first.0 == roots.0 || first.1 == roots.1 {
                return Err("fresh proving did not change both masking commitments".into());
            }
        } else {
            first_roots = Some(roots);
        }
        let start = Instant::now();
        let mut encoded = vec![0; proof.compact_encoded_size()?];
        proof.encode_compact(&mut encoded)?;
        let submission = submission::encode(&package_id, &statement, &encoded)?;
        write_new(
            &public_dir.join(format!("submission-{repetition}.bin")),
            &submission,
        )?;
        let serialization_and_write_seconds = start.elapsed().as_secs_f64();
        let elapsed_to_submission_seconds = whole.elapsed().as_secs_f64();
        let start = Instant::now();
        let mut full = vec![0; proof.canonical_encoded_size()];
        proof.encode_canonical(&mut full)?;
        let full_submission = submission::encode(&package_id, &statement, &full)?;
        write_new(
            &public_dir.join(format!("submission-full-{repetition}.bin")),
            &full_submission,
        )?;
        let full_reference_serialization_and_write_seconds = start.elapsed().as_secs_f64();
        let savings = full
            .len()
            .checked_sub(encoded.len())
            .ok_or("compact proof exceeds full proof")?;
        proofs.push(json!({"number":repetition,"proof_bytes":encoded.len(),"submission_bytes":submission.len(),
            "full_proof_bytes":full.len(),"full_submission_bytes":full_submission.len(),
            "fresh_value_savings_bytes":savings,
            "proving_seconds":prove_seconds,"serialization_and_write_seconds":serialization_and_write_seconds,
            "full_reference_serialization_and_write_seconds":full_reference_serialization_and_write_seconds,
            "elapsed_to_submission_seconds":elapsed_to_submission_seconds}));
        eprintln!(
            "Saved wrapper {repetition}: {} compact bytes, {} full reference bytes; prove {prove_seconds:.3}s; elapsed {elapsed_to_submission_seconds:.3}s",
            submission.len(),
            full_submission.len()
        );
    }
    let report = json!({"package_sha256":hex(&package_id),"parameter_id":manifest.parameter_id,
        "ledger":ledger,"stages":stages,"proofs":proofs,"fresh_witness_and_mask_roots":true,
        "outer_workspace_field_bytes":retained_outer,"pcs_workspace_bytes":retained_pcs,
        "total_seconds":whole.elapsed().as_secs_f64(),"verified_in_separate_process":false});
    write_new(
        &paths[4].join("prove-report.json"),
        &serde_json::to_vec_pretty(&report)?,
    )?;
    write_new(
        &paths[4].join("private-input-receipt.json"),
        &serde_json::to_vec_pretty(
            &json!({"raw_sha256":hex(&hash(&raw_bytes)),"statement_sha256":hex(&hash(&statement))}),
        )?,
    )?;
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(())
}

fn verify(
    directory: &Path,
    trusted_manifest: &str,
    submission_path: &Path,
    negatives: bool,
) -> Result<()> {
    let whole = Instant::now();
    let package_id = unhex::<32>(trusted_manifest)?;
    let manifest_bytes = read(&directory.join("manifest.json"), 16384)?;
    if hash(&manifest_bytes) != package_id {
        return Err("public package differs from trusted registration".into());
    }
    let manifest: Manifest = serde_json::from_slice(&manifest_bytes)?;
    let selector_digest = manifest.validate_direct_selectors()?;
    let profile_bytes = read(&directory.join("profile.json"), 16384)?;
    if hex(&hash(&profile_bytes)) != manifest.profile_sha256 {
        return Err("public profile digest mismatch".into());
    }
    let profile = Profile::from_json(&profile_bytes)?;
    let submitted = read(
        submission_path,
        submission::OVERHEAD_BYTES + submission::MAX_PROOF_BYTES,
    )?;
    let decoded = submission::decode(&submitted, &package_id)?;
    let publics = profile.expected_publics(decoded.statement)?;
    eprintln!("Loading verifier using only registered public files");
    let start = Instant::now();
    let (relation, bridge) = load_relation(
        &read(&directory.join("circuit.r1cs"), MAX_R1CS_BYTES)?,
        &profile,
    )?;
    drop(relation);
    let instance = bridge.materialize_instance(&publics)?;
    let circuit = bridge.into_circuit();
    let parameters = Parameters::for_circuit(&circuit)?;
    if hex(parameters.hiding.parameter_id()) != manifest.pcs_parameter_id {
        return Err("PCS profile mismatch".into());
    }
    let prepared = parameters.prepare()?;
    let pcs = parameters.pcs(&prepared)?;
    let owner = Snark::prepare_public_verifier_direct_selectors(
        circuit,
        &pcs,
        unhex::<32>(&manifest.parameter_id)?,
        monad_zisk_relation::prover_parameters::MAX_SELECTOR_SLOTS,
    )?;
    if owner.direct_selector_digest() != Some(selector_digest) {
        return Err("selector table digest differs from trusted registration".into());
    }
    let key = owner.verifier_key();
    let ledger = parameters.calibrate_for_verifier(key.circuit(), key.mulperm_index())?;
    let mut workspace = VerifierWorkspace::new(key.circuit(), key.mulperm_index())?;
    workspace.prepare_direct_selectors(owner.verifier_key())?;
    let mut pcs_workspace = parameters.verifier_workspace()?;
    let load_seconds = start.elapsed().as_secs_f64();
    let start = Instant::now();
    let mut proof = Proof::new_direct_selectors_for_verifier(
        key.circuit(),
        key.mulperm_index(),
        parameters.opening()?,
    )?;
    let compact = proof.decode_canonical_or_compact_into(decoded.proof)?;
    checked_witness_commitment(&proof)?;
    // Ensure the accepted wire has exactly one representation.
    let mut reencoded = vec![0; decoded.proof.len()];
    if compact {
        proof.encode_compact(&mut reencoded)?;
    } else {
        proof.encode_canonical(&mut reencoded)?;
    }
    if reencoded != decoded.proof {
        return Err("proof encoding is not canonical".into());
    }
    let decode_seconds = start.elapsed().as_secs_f64();
    let start = Instant::now();
    if !Snark::verify(
        owner.verifier_key(),
        &pcs,
        &[&instance],
        &proof,
        &mut transcript(&package_id),
        &mut workspace,
        &mut pcs_workspace,
    )? {
        return Err("outer proof verification failed".into());
    }
    let verify_seconds = start.elapsed().as_secs_f64();
    let mut negative_results = Vec::new();
    if negatives {
        // Test statement binding through the real verifier, not a framing rejection.
        let mut changed_instance = instance;
        let mut changed_statement = decoded.statement.to_vec();
        changed_statement[0] ^= 1;
        let changed_publics = profile.expected_publics(&changed_statement)?;
        changed_instance[2 + 4] = changed_publics[4];
        if Snark::verify(
            owner.verifier_key(),
            &pcs,
            &[&changed_instance],
            &proof,
            &mut transcript(&package_id),
            &mut workspace,
            &mut pcs_workspace,
        )
        .unwrap_or(false)
        {
            return Err("changed statement accepted".into());
        }
        changed_instance[2 + 4] = publics[4];
        negative_results.push("changed_statement");
        changed_instance[2] += F::ONE;
        if Snark::verify(
            owner.verifier_key(),
            &pcs,
            &[&changed_instance],
            &proof,
            &mut transcript(&package_id),
            &mut workspace,
            &mut pcs_workspace,
        )
        .unwrap_or(false)
        {
            return Err("changed program key accepted".into());
        }
        changed_instance[2] -= F::ONE;
        negative_results.push("changed_program_key");
        for offset in [4usize, 40, decoded.proof.len() / 2, decoded.proof.len() - 1] {
            let mut changed = decoded.proof.to_vec();
            changed[offset] ^= 1;
            let mut rejected = Proof::new_direct_selectors_for_verifier(
                key.circuit(),
                key.mulperm_index(),
                parameters.opening()?,
            )?;
            if rejected.decode_canonical_or_compact_into(&changed).is_ok()
                && Snark::verify(
                    owner.verifier_key(),
                    &pcs,
                    &[&changed_instance],
                    &rejected,
                    &mut transcript(&package_id),
                    &mut workspace,
                    &mut pcs_workspace,
                )
                .unwrap_or(false)
            {
                return Err("altered proof accepted".into());
            }
        }
        negative_results.push("altered_proof_at_four_offsets");
        for bytes in [
            &decoded.proof[..decoded.proof.len() - 1],
            &[decoded.proof, &[0]].concat(),
        ] {
            let mut rejected = Proof::new_direct_selectors_for_verifier(
                key.circuit(),
                key.mulperm_index(),
                parameters.opening()?,
            )?;
            if rejected.decode_canonical_or_compact_into(bytes).is_ok() {
                return Err("malformed proof length accepted".into());
            }
        }
        negative_results.push("truncated_and_trailing_proof");
        let mut wrong_id = package_id;
        wrong_id[0] ^= 1;
        if submission::decode(&submitted, &wrong_id).is_ok() {
            return Err("wrong registered package accepted".into());
        }
        negative_results.push("wrong_registration");
        if !Snark::verify(
            owner.verifier_key(),
            &pcs,
            &[&changed_instance],
            &proof,
            &mut transcript(&package_id),
            &mut workspace,
            &mut pcs_workspace,
        )? {
            return Err("positive replay failed after negative checks".into());
        }
        negative_results.push("positive_replay_after_rejections");
    }
    println!(
        "{}",
        serde_json::to_string_pretty(&json!({"verified":true,"public_material_only":true,
        "package_sha256":trusted_manifest,"proof_bytes":decoded.proof.len(),"submission_bytes":submitted.len(),
        "proof_encoding":if compact {"compact"} else {"full"},
        "public_package_circuit_bytes":12149019,"cold_load_seconds":load_seconds,"decode_seconds":decode_seconds,
        "verify_seconds":verify_seconds,"total_seconds":whole.elapsed().as_secs_f64(),"ledger":ledger,
        "verifier_workspace_bytes":workspace.retained_bytes(),"pcs_verifier_workspace_bytes":pcs_workspace.retained_bytes(),
        "negative_checks":negative_results}))?
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_selector_package_requires_binding_and_no_fixed_commitments() {
        let mut manifest = Manifest {
            format: PACKAGE_FORMAT.to_owned(),
            pcs_profile: COMPRESSION_PROFILE.to_owned(),
            r1cs_sha256: R1CS_SHA256.to_owned(),
            relation_sha256: RELATION_ID.to_owned(),
            profile_sha256: String::new(),
            parameter_id: String::new(),
            pcs_parameter_id: String::new(),
            fixed_commitments: vec![],
            selector_digest: hex(&[17; 32]),
        };
        assert_eq!(manifest.validate_direct_selectors().unwrap(), [17; 32]);
        for other_profile in [
            "monad-zisk-conditional-full-rate-direct-selectors-v1",
            "monad-zisk-conditional-full-rate-direct-selectors-latency-v1",
            "monad-zisk-conditional-full-rate-direct-selectors-grinding-margin-v1",
            "monad-zisk-conditional-full-rate-direct-selectors-aes256-v1",
        ] {
            if other_profile != COMPRESSION_PROFILE {
                manifest.pcs_profile = other_profile.to_owned();
                assert!(manifest.validate_direct_selectors().is_err());
            }
        }
        manifest.pcs_profile = COMPRESSION_PROFILE.to_owned();
        manifest.fixed_commitments.push(hex(&[0; 36]));
        assert!(manifest.validate_direct_selectors().is_err());
        manifest.fixed_commitments.clear();
        manifest.selector_digest.pop();
        assert!(manifest.validate_direct_selectors().is_err());
        manifest.selector_digest = hex(&[17; 32]);
        manifest.pcs_profile = "monad-zisk-conditional-full-rate-compression-v1".to_owned();
        assert!(manifest.validate_direct_selectors().is_err());
    }

    #[test]
    fn trusted_manifest_is_checked_before_other_package_files() {
        let root =
            std::env::temp_dir().join(format!("monad-wrapper-registration-{}", std::process::id()));
        directory(&root).unwrap();
        let manifest = root.join("manifest.json");
        write_new(&manifest, b"{}").unwrap();
        let error = verify(&root, &hex(&[0; 32]), &root.join("missing.bin"), false).unwrap_err();
        assert_eq!(
            error.to_string(),
            "public package differs from trusted registration"
        );
        fs::remove_file(manifest).unwrap();
        fs::remove_dir(root).unwrap();
    }
}
