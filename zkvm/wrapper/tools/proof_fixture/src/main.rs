use anyhow::{bail, ensure, Context, Result};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    env,
    fs::{DirBuilder, File, OpenOptions},
    io::{self, BufWriter, Read, Write},
    path::{Path, PathBuf},
    process::ExitCode,
};
use zisk_common::{HashMode, ProgramVK, Proof, ProofBody, VadcopKind, GOLDILOCKS_ORDER};

const STATEMENT_BYTES: usize = 209;
const APP_WORDS: usize = 64;
const VK_WORDS: usize = 4;
const PUBLIC_WORDS: usize = 1 + VK_WORDS + APP_WORDS;
const MAX_KEY_JSON_BYTES: usize = 4096;
const ZISK_REVISION: &str = "306a9c934ba4947b1d586d69b67120f8b4c41466";

fn read_bounded(path: &Path, limit: usize) -> Result<Vec<u8>> {
    let file = File::open(path).with_context(|| format!("open {}", path.display()))?;
    let mut bytes = Vec::new();
    file.take((limit + 1) as u64)
        .read_to_end(&mut bytes)
        .with_context(|| format!("read {}", path.display()))?;
    ensure!(
        bytes.len() <= limit,
        "{} exceeds {limit} bytes",
        path.display()
    );
    Ok(bytes)
}

fn parse_key(bytes: &[u8]) -> Result<[u64; VK_WORDS]> {
    let fields: [Value; VK_WORDS] =
        serde_json::from_slice(bytes).context("expected a JSON array of four limbs")?;
    let mut key = [0; VK_WORDS];
    for (index, (limb, output)) in fields.iter().zip(&mut key).enumerate() {
        let word = match limb {
            Value::Number(n) => n.as_u64(),
            Value::String(s) if !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit()) => {
                s.parse().ok()
            }
            _ => None,
        }
        .with_context(|| format!("limb {index} must be an unsigned 64-bit integer"))?;
        ensure!(
            word < GOLDILOCKS_ORDER,
            "limb {index} is outside Goldilocks"
        );
        *output = word;
    }
    Ok(key)
}

fn check_publics(
    publics: &[u64],
    program_vk: &[u64; VK_WORDS],
    statement: &[u8; STATEMENT_BYTES],
) -> Result<()> {
    ensure!(
        publics.len() == PUBLIC_WORDS,
        "unexpected public word count"
    );
    ensure!(
        publics.iter().all(|&word| word < GOLDILOCKS_ORDER),
        "public vector contains a noncanonical Goldilocks word"
    );
    ensure!(publics[0] == 1, "expected single-program leaf flag 1");
    ensure!(
        &publics[1..1 + VK_WORDS] == program_vk,
        "program key mismatch"
    );
    let mut padded = [0; APP_WORDS * 4];
    padded[..STATEMENT_BYTES].copy_from_slice(statement);
    for (slot, chunk) in padded.chunks_exact(4).enumerate() {
        let expected = u64::from(u32::from_le_bytes(chunk.try_into().unwrap()));
        ensure!(
            publics[1 + VK_WORDS + slot] == expected,
            "output slot {slot} differs from statement"
        );
    }
    Ok(())
}

fn create_private_directory(path: &Path) -> Result<()> {
    let mut builder = DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder
        .create(path)
        .with_context(|| format!("create {}", path.display()))
}

fn create_output(path: &Path) -> Result<BufWriter<File>> {
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let file = options
        .open(path)
        .with_context(|| format!("create {}", path.display()))?;
    Ok(BufWriter::new(file))
}

fn write_words(path: &Path, words: impl IntoIterator<Item = u64>) -> Result<String> {
    let mut file = create_output(path)?;
    let mut digest = Sha256::new();
    for word in words {
        let bytes = word.to_le_bytes();
        file.write_all(&bytes)?;
        digest.update(bytes);
    }
    file.flush()
        .with_context(|| format!("write {}", path.display()))?;
    Ok(format!("{:x}", digest.finalize()))
}

fn run(
    proof_path: &Path,
    setup_key_path: &Path,
    program_key_path: &Path,
    statement_path: &Path,
    output_dir: &Path,
) -> Result<()> {
    let setup_bytes = read_bounded(setup_key_path, MAX_KEY_JSON_BYTES)?;
    let setup_key = parse_key(&setup_bytes).context("expected setup key")?;
    let program_bytes = read_bounded(program_key_path, MAX_KEY_JSON_BYTES)?;
    let program_key = parse_key(&program_bytes).context("expected program key")?;
    let statement: [u8; STATEMENT_BYTES] = read_bounded(statement_path, STATEMENT_BYTES)?
        .try_into()
        .map_err(|_| anyhow::anyhow!("statement must contain exactly {STATEMENT_BYTES} bytes"))?;
    let hash_mode = HashMode::Poseidon2;
    // The SDK loader opens a path itself. Snapshot the bytes so the receipt
    // hashes the same file the verifier consumed.
    let output_parent = output_dir
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let mut snapshot =
        tempfile::NamedTempFile::new_in(output_parent).context("create private proof snapshot")?;
    let mut proof_source = File::open(proof_path).context("open saved ZisK proof")?;
    io::copy(&mut proof_source, snapshot.as_file_mut()).context("snapshot saved ZisK proof")?;
    let mut proof_digest = Sha256::new();
    io::copy(&mut snapshot.reopen()?, &mut proof_digest).context("digest saved ZisK proof")?;
    let proof = Proof::load(snapshot.path()).context("load saved ZisK proof")?;
    match &proof.body {
        ProofBody::Vadcop {
            kind: VadcopKind::Final,
            hash,
            ..
        } if hash == hash_mode.as_str() => {}
        _ => bail!("expected an uncompressed Poseidon2 VadcopFinal leaf"),
    }
    let normalized = proof
        .get_vadcop_final_proof()
        .context("extract VadcopFinal proof")?;
    check_publics(&normalized.public_values, &program_key, &statement)?;
    let expected_program_vk = ProgramVK::new_from_publics_with_mode(&program_key, hash_mode);
    proof
        .verify_builder()
        .with_setup_vk(&setup_key)
        .with_program_vk(&expected_program_vk)
        .verify()
        .context("upstream verification against the pinned setup and program keys failed")?;

    create_private_directory(output_dir)?;
    let public_vector_sha256 = write_words(
        &output_dir.join("publics.bin"),
        normalized.public_values.iter().copied(),
    )?;
    let generator_input_sha256 = write_words(
        &output_dir.join("generator-input.bin"),
        normalized
            .public_values
            .iter()
            .chain(&normalized.proof)
            .copied(),
    )?;
    let report = json!({
        "stage": "VadcopFinal",
        "hash": "Poseidon2",
        "leaf_flag": 1,
        "public_words": PUBLIC_WORDS,
        "stark_words": normalized.proof.len(),
        "statement_bytes": STATEMENT_BYTES,
        "cryptographic_verification": true,
        "zisk_revision": ZISK_REVISION,
        "expected_setup_key_sha256": format!("{:x}", Sha256::digest(&setup_bytes)),
        "expected_program_key_sha256": format!("{:x}", Sha256::digest(&program_bytes)),
        "statement_sha256": format!("{:x}", Sha256::digest(statement)),
        "private_input_proof_sha256": format!("{:x}", proof_digest.finalize()),
        "private_generator_input_sha256": generator_input_sha256,
        "public_vector_artifact": "publics.bin",
        "public_vector_sha256": public_vector_sha256,
    });
    let mut report_file = create_output(&output_dir.join("report.json"))?;
    serde_json::to_writer_pretty(&mut report_file, &report)?;
    report_file.write_all(b"\n")?;
    report_file.flush()?;
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<PathBuf> = env::args_os().skip(1).map(PathBuf::from).collect();
    let [proof, setup_key, program_key, statement, output_dir] = args.as_slice() else {
        eprintln!(
            "usage: monad-zisk-proof-fixture PROOF EXPECTED_SETUP_KEY_JSON EXPECTED_PROGRAM_KEY_JSON STATEMENT NEW_PRIVATE_OUTPUT_DIR"
        );
        return ExitCode::from(2);
    };
    if let Err(error) = run(proof, setup_key, program_key, statement, output_dir) {
        eprintln!("fixture extraction failed: {error:#}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_exactly_four_canonical_key_limbs() {
        assert_eq!(
            parse_key(br#"[0,"1",4294967296,"18446744069414584320"]"#).unwrap(),
            [0, 1, 1 << 32, GOLDILOCKS_ORDER - 1]
        );
        for malformed in [
            "[0,1,2]",
            "[0,1,2,3,4]",
            "[0,1,2,-3]",
            "[0,1,2,3.0]",
            r#"[0,1,2,"+3"]"#,
            r#"[0,1,2,"18446744073709551616"]"#,
            "[0,1,2,18446744069414584321]",
        ] {
            assert!(parse_key(malformed.as_bytes()).is_err(), "{malformed}");
        }
    }

    #[test]
    fn checks_all_public_words_and_padding() {
        let mut statement = [0; STATEMENT_BYTES];
        statement[176..180].copy_from_slice(&[0x01, 0x23, 0x45, 0x67]);
        statement[208] = 0x89;
        let key = [0, 1, 1 << 40, GOLDILOCKS_ORDER - 1];
        let mut publics = [0; PUBLIC_WORDS];
        publics[0] = 1;
        publics[1..5].copy_from_slice(&key);
        publics[5 + 44] = 0x67452301;
        publics[5 + 52] = 0x89;
        check_publics(&publics, &key, &statement).unwrap();
        assert!(check_publics(&publics[..68], &key, &statement).is_err());
        for index in 0..PUBLIC_WORDS {
            let mut modified = publics;
            modified[index] ^= 1;
            assert!(
                check_publics(&modified, &key, &statement).is_err(),
                "word {index}"
            );
        }
        publics[5 + 44] += 1 << 32;
        assert!(check_publics(&publics, &key, &statement).is_err());
    }
}
