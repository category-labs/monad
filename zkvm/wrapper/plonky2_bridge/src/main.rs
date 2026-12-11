//! Local registered-source bridge driver. Proof artifacts require an explicit
//! fresh output directory outside this repository. Raw witnesses are never saved.

use anyhow::{Context, Result, anyhow, bail, ensure};
use monad_zisk_plonky2_bridge::{
    compiler, input, preflight, profiles::InnerRepetitions, recursion, submission::StatementKind,
    synthetic,
};
use monad_zisk_relation::profile::{Profile, R1CS_SHA256};
use plonky2::{
    field::types::Field,
    iop::witness::{PartialWitness, WitnessWrite},
};
use recursion::{F, KC, PC};
use serde_json::json;
use std::{
    ffi::OsString,
    path::{Path, PathBuf},
    time::Instant,
};

const HELP: &str = "monad-zisk-plonky2-bridge
  --synthetic [--repetitions 1..64] [--statement-seed N] --out ABSOLUTE_FRESH_PRIVATE_DIRECTORY
    [--standard-rounds 2] [--final-rate-bits 8|9] [--count-only]
  --source CIRCUIT.r1cs --profile PROFILE.json --count-only
  --source CIRCUIT.r1cs --profile PROFILE.json --raw RAW.bin --statement STATEMENT.bin
    --out ABSOLUTE_FRESH_PRIVATE_DIRECTORY [--standard-rounds 2] [--final-rate-bits 8|9]
  --verify-only DIRECTORY --profile PROFILE.json --statement STATEMENT.bin
    [--trusted-verifier-sha256 EXTERNALLY_AUTHENTICATED_SHA256]
  --verify-only DIRECTORY --synthetic --statement STATEMENT.bin
    --compact-only --trusted-verifier-sha256 EXTERNALLY_AUTHENTICATED_SHA256
  --verify-only DIRECTORY --synthetic --submission-only
    --trusted-verifier-sha256 EXTERNALLY_AUTHENTICATED_SHA256 [--statement EXPECTED.bin]
  --preflight-only DIRECTORY --terminal-profile size37-v1
    --trusted-verifier-sha256 EXTERNALLY_AUTHENTICATED_SHA256

Proving accepts --terminal-profile rate8-v1|rate9-v1|size37-v1 instead of --final-rate-bits.
size37-v1 uses rate 1/2048, seven queries, 24 grinding bits; it is experimental.
Proving and counting accept --inner-repetitions 2|3. The default is 2.
The experimental 3-repetition profile changes the leaf, standard recursion, and
high-rate circuits. The terminal layer uses two repetitions.

Defaults: ZK leaf -> two standard recursion layers -> rate-7 shrinking layer ->
terminal Keccak (rate-8, 10 queries, 20 PoW bits, cap 0, FRI folds 3,3).
Rate-9 uses 9 terminal queries. Count-only stops before circuit preprocessing.
Synthetic mode exercises the compiler and all gate families; it is not a ZisK proof.
Compact-only replay requires the trusted verifier digest and reads no raw proof.
Replay treats final.verifier.bin as externally trusted. Its neighboring manifest
does not authenticate the verifier key or establish that it proves ZisK.
The upstream 100-bit configuration target is not a certified security claim.
";

struct Options {
    source: Option<PathBuf>,
    profile: Option<PathBuf>,
    raw: Option<PathBuf>,
    statement: Option<PathBuf>,
    out: Option<PathBuf>,
    verify_only: Option<PathBuf>,
    trusted_vk_sha256: Option<String>,
    count_only: bool,
    standard_rounds: usize,
    inner_repetitions: InnerRepetitions,
    final_rate_bits: usize,
    synthetic: bool,
    repetitions: usize,
    statement_seed: u64,
    compact_only: bool,
    submission_only: bool,
    terminal_profile: Option<String>,
    preflight_only: Option<PathBuf>,
}

impl Options {
    fn parse(mut args: impl Iterator<Item = OsString>) -> Result<Option<Self>> {
        let mut options = Self {
            source: None,
            profile: None,
            raw: None,
            statement: None,
            out: None,
            verify_only: None,
            trusted_vk_sha256: None,
            count_only: false,
            standard_rounds: 2,
            inner_repetitions: InnerRepetitions::default(),
            final_rate_bits: 8,
            synthetic: false,
            repetitions: 1,
            statement_seed: 0,
            compact_only: false,
            submission_only: false,
            terminal_profile: None,
            preflight_only: None,
        };
        let mut explicit_rate_bits = false;
        let mut explicit_inner_repetitions = false;
        while let Some(option) = args.next() {
            let name = option
                .to_str()
                .ok_or_else(|| anyhow!("option names must be UTF-8"))?;
            match name {
                "--help" | "-h" => {
                    print!("{HELP}");
                    return Ok(None);
                }
                "--count-only" => options.count_only = true,
                "--synthetic" => options.synthetic = true,
                "--compact-only" => options.compact_only = true,
                "--submission-only" => options.submission_only = true,
                "--preflight-only" => {
                    set_path(&mut options.preflight_only, next(&mut args, name)?, name)?
                }
                "--terminal-profile" => {
                    ensure!(
                        options.terminal_profile.is_none(),
                        "duplicate terminal profile"
                    );
                    let profile = next(&mut args, name)?
                        .into_string()
                        .map_err(|_| anyhow!("invalid terminal profile"))?;
                    recursion::terminal_profile_config(&profile)?;
                    options.terminal_profile = Some(profile);
                }
                "--repetitions" => {
                    options.repetitions = parse_number(next(&mut args, name)?, name)?
                }
                "--statement-seed" => {
                    options.statement_seed = next(&mut args, name)?
                        .to_str()
                        .ok_or_else(|| anyhow!("invalid statement seed"))?
                        .parse()?;
                }
                "--source" | "--r1cs" => {
                    set_path(&mut options.source, next(&mut args, name)?, name)?
                }
                "--profile" => set_path(&mut options.profile, next(&mut args, name)?, name)?,
                "--raw" | "--raw-witness" => {
                    set_path(&mut options.raw, next(&mut args, name)?, name)?
                }
                "--statement" => set_path(&mut options.statement, next(&mut args, name)?, name)?,
                "--out" | "--output" => set_path(&mut options.out, next(&mut args, name)?, name)?,
                "--verify-only" => {
                    set_path(&mut options.verify_only, next(&mut args, name)?, name)?
                }
                "--standard-rounds" => {
                    options.standard_rounds = parse_number(next(&mut args, name)?, name)?
                }
                "--inner-repetitions" => {
                    ensure!(!explicit_inner_repetitions, "duplicate {name}");
                    explicit_inner_repetitions = true;
                    options.inner_repetitions =
                        InnerRepetitions::try_from(parse_number(next(&mut args, name)?, name)?)?;
                }
                "--final-rate-bits" => {
                    explicit_rate_bits = true;
                    options.final_rate_bits = parse_number(next(&mut args, name)?, name)?
                }
                "--trusted-verifier-sha256" => {
                    ensure!(options.trusted_vk_sha256.is_none(), "duplicate {name}");
                    let value = next(&mut args, name)?
                        .into_string()
                        .map_err(|_| anyhow!("invalid SHA-256 text"))?;
                    ensure!(
                        value.len() == 64 && value.bytes().all(|b| b.is_ascii_hexdigit()),
                        "SHA-256 must have 64 hex digits"
                    );
                    options.trusted_vk_sha256 = Some(value);
                }
                _ => bail!("unknown option {name}\n{HELP}"),
            }
        }
        ensure!(
            !(options.count_only && options.verify_only.is_some()),
            "count-only and verify-only are exclusive"
        );
        ensure!(
            (1..=4).contains(&options.standard_rounds),
            "standard rounds must be 1..=4"
        );
        ensure!(
            matches!(options.final_rate_bits, 8 | 9),
            "terminal rate bits must be 8 or 9"
        );
        ensure!(
            options.trusted_vk_sha256.is_none()
                || options.verify_only.is_some()
                || options.preflight_only.is_some(),
            "trusted verifier hash requires replay or preflight"
        );
        ensure!(
            !options.compact_only
                || (options.verify_only.is_some() && options.trusted_vk_sha256.is_some()),
            "compact-only requires verify-only and an externally trusted verifier hash"
        );
        ensure!(
            !options.submission_only
                || (options.verify_only.is_some()
                    && options.trusted_vk_sha256.is_some()
                    && !options.compact_only),
            "submission-only requires verify-only, trusted hash, and excludes compact-only"
        );
        ensure!(
            !explicit_rate_bits || options.terminal_profile.is_none(),
            "choose terminal-profile or final-rate-bits, not both"
        );
        ensure!(
            !explicit_inner_repetitions
                || (options.verify_only.is_none() && options.preflight_only.is_none()),
            "inner repetitions require proving or counting"
        );
        ensure!(
            options.preflight_only.is_none()
                || (options.verify_only.is_none()
                    && !options.count_only
                    && options.trusted_vk_sha256.is_some()
                    && options.selected_profile() == "size37-v1"),
            "preflight requires size37-v1 and trusted hash, excluding proving-count and replay modes"
        );
        ensure!(
            !options.synthetic
                || (options.source.is_none() && options.profile.is_none() && options.raw.is_none()),
            "synthetic mode cannot load a registered source, profile, or witness"
        );
        ensure!(
            options.synthetic || (options.repetitions == 1 && options.statement_seed == 0),
            "repetitions and statement seed require synthetic mode"
        );
        ensure!(
            (1..=64).contains(&options.repetitions),
            "repetitions must be 1..=64"
        );
        ensure!(
            !options.synthetic || options.verify_only.is_some() || options.statement.is_none(),
            "synthetic proving generates its statement; --statement is for replay"
        );
        Ok(Some(options))
    }

    fn selected_profile(&self) -> &str {
        self.terminal_profile
            .as_deref()
            .unwrap_or(if self.final_rate_bits == 8 {
                "rate8-v1"
            } else {
                "rate9-v1"
            })
    }
}

fn next(args: &mut impl Iterator<Item = OsString>, name: &str) -> Result<OsString> {
    args.next()
        .ok_or_else(|| anyhow!("{name} requires a value"))
}

fn set_path(slot: &mut Option<PathBuf>, value: OsString, name: &str) -> Result<()> {
    ensure!(slot.is_none(), "duplicate {name}");
    *slot = Some(value.into());
    Ok(())
}

fn parse_number(value: OsString, name: &str) -> Result<usize> {
    value
        .to_str()
        .ok_or_else(|| anyhow!("invalid {name}"))?
        .parse()
        .with_context(|| format!("invalid {name}"))
}

fn required<'a>(value: &'a Option<PathBuf>, name: &str) -> Result<&'a Path> {
    value
        .as_deref()
        .ok_or_else(|| anyhow!("missing {name}\n{HELP}"))
}

/// Resolve the existing parent before creating anything; a junction cannot make
/// the requested output silently land inside the repository.
fn private_output(path: &Path) -> Result<PathBuf> {
    ensure!(path.is_absolute(), "--out must be an absolute path");
    ensure!(!path.exists(), "--out must be a new directory");
    let parent = path
        .parent()
        .ok_or_else(|| anyhow!("output has no parent"))?
        .canonicalize()
        .context("output parent must already exist")?;
    let name = path
        .file_name()
        .ok_or_else(|| anyhow!("output has no directory name"))?;
    let resolved = parent.join(name);
    ensure!(
        !parent
            .ancestors()
            .any(|ancestor| ancestor.join(".git").exists()),
        "private proof output must be outside every Git checkout"
    );
    let repository = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .ok_or_else(|| anyhow!("cannot locate repository boundary"))?
        .canonicalize()?;
    let fold = |p: &Path| p.to_string_lossy().replace('\\', "/").to_lowercase();
    let output_text = fold(&resolved);
    let repo_text = fold(&repository);
    ensure!(
        output_text != repo_text && !output_text.starts_with(&(repo_text + "/")),
        "proof output must be outside the repository"
    );
    let directory = std::fs::DirBuilder::new();
    #[cfg(unix)]
    let directory = {
        use std::os::unix::fs::DirBuilderExt;
        let mut directory = directory;
        directory.mode(0o700);
        directory
    };
    directory.create(&resolved)?;
    Ok(resolved)
}

fn expected_publics(options: &Options, statement: &[u8]) -> Result<[F; 68]> {
    if options.synthetic {
        synthetic::expected_publics(statement)
    } else {
        let profile_bytes =
            recursion::read_bounded(required(&options.profile, "--profile")?, 16_384)?;
        let profile = Profile::from_json(&profile_bytes).map_err(|e| anyhow!(e.to_string()))?;
        Ok(profile
            .expected_publics(statement)
            .map_err(|e| anyhow!(e.to_string()))?
            .map(|value| F::from_canonical_u64(value.as_canonical_u64())))
    }
}

fn statement_kind(options: &Options) -> StatementKind {
    if options.synthetic {
        StatementKind::Synthetic
    } else {
        StatementKind::Registered
    }
}

fn replay(options: &Options, out: &Path) -> Result<()> {
    if options.submission_only {
        let external = options
            .statement
            .as_deref()
            .map(|p| recursion::read_bounded(p, input::STATEMENT_BYTES))
            .transpose()?;
        let stats = recursion::verify_submission_saved(
            out,
            statement_kind(options),
            options
                .trusted_vk_sha256
                .as_deref()
                .ok_or_else(|| anyhow!("missing trusted hash"))?,
            external.as_deref(),
            |statement| expected_publics(options, statement),
        )?;
        println!(
            "{}",
            serde_json::to_string_pretty(&json!({
                "mode": "complete_submission_public_replay", "verified": true,
                "submission_only": true, "externally_supplied_verifier_hash_checked": true,
                "external_expected_statement_checked": external.is_some(),
                "circuit_identity": "externally trusted verifier data", "submission": stats,
            }))?
        );
        return Ok(());
    }
    let statement = recursion::read_bounded(
        required(&options.statement, "--statement")?,
        input::STATEMENT_BYTES,
    )?;
    let expected = expected_publics(options, &statement)?;
    let stats = if options.compact_only {
        serde_json::to_value(recursion::verify_compact_saved(
            out,
            &expected,
            options
                .trusted_vk_sha256
                .as_deref()
                .ok_or_else(|| anyhow!("missing trusted verifier hash"))?,
        )?)?
    } else {
        serde_json::to_value(recursion::verify_saved(
            out,
            &expected,
            options.trusted_vk_sha256.as_deref(),
        )?)?
    };
    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "mode": if options.synthetic { "synthetic_statement_public_replay" } else { "registered_statement_public_replay" },
            "verified": true,
            "statement_mapping": if options.synthetic { "synthetic" } else { "registered" },
            "circuit_identity": "externally trusted verifier data",
            "compact_only": options.compact_only,
            "externally_supplied_verifier_hash_checked": options.trusted_vk_sha256.is_some(),
            "artifacts": stats,
        }))?
    );
    Ok(())
}

fn run() -> Result<()> {
    let Some(options) = Options::parse(std::env::args_os().skip(1))? else {
        return Ok(());
    };
    if let Some(directory) = &options.preflight_only {
        let verifier =
            recursion::read_bounded(&directory.join("final.verifier.bin"), 16 * 1024 * 1024)?;
        let report = preflight::from_trusted_verifier_bytes(
            &verifier,
            options
                .trusted_vk_sha256
                .as_deref()
                .ok_or_else(|| anyhow!("missing trusted hash"))?,
            &recursion::terminal_profile_config(options.selected_profile())?,
        )?;
        println!("{}", serde_json::to_string_pretty(&report)?);
        return Ok(());
    }
    if let Some(out) = &options.verify_only {
        return replay(&options, out);
    }
    let start = Instant::now();
    let (pending, loaded, synthetic_statement, fixture_stats) = if options.synthetic {
        let fixture = synthetic::build_with_inner_repetitions(
            options.repetitions,
            options.statement_seed,
            options.inner_repetitions,
        )?;
        (
            fixture.pending,
            Some((fixture.raw, fixture.expected)),
            Some(fixture.statement),
            Some(serde_json::to_value(fixture.stats)?),
        )
    } else {
        let source = input::load_source(
            required(&options.source, "--source")?,
            required(&options.profile, "--profile")?,
        )?;
        let pending = compiler::compile_with_inner_repetitions(&source, options.inner_repetitions)?;
        let loaded = if options.count_only {
            None
        } else {
            let loaded = input::load_witness(
                &source,
                required(&options.raw, "--raw")?,
                required(&options.statement, "--statement")?,
            )?;
            Some((loaded.raw, loaded.publics.map(F::from_canonical_u64)))
        };
        (pending, loaded, None, None)
    };
    let construct_seconds = start.elapsed().as_secs_f64();
    let source_stats = serde_json::to_value(&pending.stats)?;
    let inner_domain_separator = options.inner_repetitions.domain_separator_tag().map(|tag| {
        json!({
            "tag": tag,
            "goldilocks_elements": ["tag bytes", "stage name byte length", "stage name bytes", "repetition count"],
        })
    });
    if options.count_only {
        println!(
            "{}",
            serde_json::to_string_pretty(&json!({
                "mode": if options.synthetic { "synthetic_source_count_only" } else { "registered_source_count_only" },
                "r1cs_sha256": if options.synthetic { None } else { Some(R1CS_SHA256) },
                "actual_zisk_proof": false, "synthetic_fixture": fixture_stats,
                "compiler": source_stats, "construct_seconds": construct_seconds,
                "inner_repetitions": options.inner_repetitions.count(),
                "inner_repetitions_experimental": options.inner_repetitions == InnerRepetitions::Three,
                "inner_domain_separator": inner_domain_separator,
                "preprocessed": false, "proof_generated": false,
                "post_padding_rows": null,
            }))?
        );
        return Ok(());
    }
    let (raw, expected) = loaded.ok_or_else(|| anyhow!("missing proving witness"))?;
    let statement = match synthetic_statement {
        Some(statement) => statement.to_vec(),
        None => recursion::read_bounded(
            required(&options.statement, "--statement")?,
            input::STATEMENT_BYTES,
        )?,
    };
    ensure!(
        expected_publics(&options, &statement)? == expected,
        "statement changed since witness validation"
    );
    ensure!(
        pending.builder.config.zero_knowledge,
        "private leaf must enable upstream ZK"
    );
    ensure!(
        pending.raw_targets.len() == raw.len(),
        "raw target count differs from witness"
    );
    let mut witness = PartialWitness::new();
    for (&target, &word) in pending.raw_targets.iter().zip(&raw) {
        witness.set_target(target, F::from_canonical_u64(word))?;
    }
    drop(raw);
    let out = private_output(required(&options.out, "--out")?)?;
    recursion::write_new(&out.join("statement.bin"), &statement)?;
    let mut stages = Vec::new();
    eprintln!(
        "Building and proving the {} leaf",
        if options.synthetic {
            "synthetic native-source"
        } else {
            "registered ZisK verifier"
        }
    );
    let mut current = recursion::prove_stage::<PC>("leaf", pending.builder, witness, &expected)?;
    stages.push(serde_json::to_value(&current.stats)?);
    save_stage_stats(&out, &current.stats)?;
    for index in 0..options.standard_rounds {
        let name = format!("standard_{}", index + 1);
        eprintln!("Building and proving {name}");
        current = recursion::recursive_stage::<PC, PC>(
            &name,
            &current,
            options.inner_repetitions.standard_config(),
            &expected,
        )?;
        stages.push(serde_json::to_value(&current.stats)?);
        save_stage_stats(&out, &current.stats)?;
    }
    eprintln!("Building and proving the high-rate shrinking layer");
    let high_rate = recursion::recursive_stage::<PC, PC>(
        "high_rate",
        &current,
        recursion::high_rate_config_with_inner_repetitions(options.inner_repetitions),
        &expected,
    )?;
    drop(current);
    stages.push(serde_json::to_value(&high_rate.stats)?);
    save_stage_stats(&out, &high_rate.stats)?;
    eprintln!("Building and proving the terminal Keccak layer");
    let terminal = recursion::recursive_stage::<KC, PC>(
        "final",
        &high_rate,
        recursion::terminal_profile_config(options.selected_profile())?,
        &expected,
    )?;
    drop(high_rate);
    stages.push(serde_json::to_value(&terminal.stats)?);
    save_stage_stats(&out, &terminal.stats)?;
    let artifacts = recursion::persist_final(&terminal, &out, &expected)?;
    let submission = recursion::persist_submission(
        &terminal,
        &out,
        &statement,
        statement_kind(&options),
        &expected,
    )?;
    if options.selected_profile() == "size37-v1" {
        ensure!(
            submission.complete_bound_bytes <= 40_000,
            "size37-v1 circuit exceeds the 40,000-byte complete size target"
        );
    }
    let public_mutations_rejected = if options.synthetic {
        recursion::check_public_input_mutations(&terminal)?
    } else {
        0
    };
    let report = json!({
        "format": "monad-zisk-plonky2-bridge-v3",
        "mode": if options.synthetic { "synthetic_source_full_chain" } else { "registered_source_full_proof" },
        "r1cs_sha256": if options.synthetic { None } else { Some(R1CS_SHA256) },
        "actual_zisk_proof": !options.synthetic, "synthetic_fixture": fixture_stats,
        "public_mutations_rejected": public_mutations_rejected,
        "expected_plonky2_revision": "5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f",
        "compiler": source_stats, "source_construct_seconds": construct_seconds,
        "standard_rounds": options.standard_rounds,
        "inner_repetitions": options.inner_repetitions.count(),
        "inner_repetitions_experimental": options.inner_repetitions == InnerRepetitions::Three,
        "inner_domain_separator": inner_domain_separator,
        "final_rate_bits": terminal.stats.config.fri_config.rate_bits,
        "terminal_profile": options.selected_profile(), "submission": submission,
        "leaf_zero_knowledge": true, "child_verifier_keys": "circuit constants",
        "public_input_count": expected.len(), "stages": stages, "artifacts": artifacts,
        "security_status": "Experimental composition using the upstream 100-bit configuration target and conjectured FRI. This is not a security certification; upstream notes approximately 95-bit default Poseidon security.",
        "privacy_status": "Privacy inheritance is conditional on upstream leaf zero knowledge and composition. Successful proof verification is not a proof of zero knowledge.",
        "output_permissions": "Unix requests directory0700 and file0600. Windows inherits the chosen parent's ACL; no independent private-ACL guarantee is asserted.",
        "artifacts_exclude": ["raw witness", "leaf prover data", "intermediate proofs"],
    });
    let encoded = serde_json::to_vec_pretty(&report)?;
    recursion::write_new(&out.join("report.json"), &encoded)?;
    println!("{}", String::from_utf8(encoded)?);
    Ok(())
}

fn save_stage_stats(out: &Path, stats: &recursion::StageStats) -> Result<()> {
    recursion::write_new(
        &out.join(format!("{}.json", stats.stage)),
        &serde_json::to_vec_pretty(stats)?,
    )
}

fn main() {
    if let Err(error) = run() {
        eprintln!("Plonky2 bridge: {error:#}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inner_repetitions_accepts_only_two_or_three() {
        let parse = |args: &[&str]| Options::parse(args.iter().copied().map(OsString::from));
        let default = parse(&["--synthetic", "--count-only"]).unwrap().unwrap();
        assert_eq!(default.inner_repetitions, InnerRepetitions::Two);
        for (value, expected) in [("2", InnerRepetitions::Two), ("3", InnerRepetitions::Three)] {
            let options = parse(&["--synthetic", "--count-only", "--inner-repetitions", value])
                .unwrap()
                .unwrap();
            assert_eq!(options.inner_repetitions, expected);
        }
        for value in ["0", "1", "4", "invalid"] {
            assert!(parse(&["--synthetic", "--count-only", "--inner-repetitions", value]).is_err());
        }
        assert!(parse(&["--verify-only", "proof", "--inner-repetitions", "3"]).is_err());
        assert!(parse(&["--inner-repetitions", "2", "--inner-repetitions", "3"]).is_err());
    }
}
