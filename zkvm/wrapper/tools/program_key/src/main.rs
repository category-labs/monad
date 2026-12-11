//! Independent early program key using the pinned CPU ROM commitment path.
// The three modules below are byte-identical copies from the pinned ZisK tree.
// Avoid linking the unrelated state-machine/assembly-runner machinery merely
// to call CustomRom::build and read the two memory-operation constants.
extern crate self as zisk_sm_mem_common;
mod custom_rom;
mod error;
#[allow(dead_code)]
mod mem_constants;
pub use mem_constants::{MEMORY_ROM_INIT_OP, MEMORY_STORE_OP};

use anyhow::{ensure, Context, Result};
use custom_rom::CustomRom;
use proofman_fields::{Field, Goldilocks, PrimeField64};
use proofman_starks_lib_c::{
    set_gpu_mode_c, set_hash_family_c, set_omp_num_threads_c, write_custom_commit_c,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    env,
    fs::{self, DirBuilder, OpenOptions},
    io::{Read, Write},
    path::Path,
    process::ExitCode,
};
use zisk_pil::{RomRomTrace, PILOUT_HASH};

const PIN: &str = "306a9c934ba4947b1d586d69b67120f8b4c41466";
const GUARD_SHA256: &str = env!("PROGRAM_KEY_GUARD_SHA256");
const GUARDS: &[u8] = include_bytes!("../source_guards.json");

fn create(path: &Path, bytes: &[u8]) -> Result<()> {
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut file = options.open(path)?;
    file.write_all(bytes)?;
    file.sync_all()?;
    Ok(())
}

fn file_sha256(path: &Path) -> Result<String> {
    let mut input = fs::File::open(path)?;
    let mut hash = Sha256::new();
    let mut buffer = [0u8; 65536];
    loop {
        let count = input.read(&mut buffer)?;
        if count == 0 {
            break;
        }
        hash.update(&buffer[..count]);
    }
    Ok(format!("{:x}", hash.finalize()))
}

fn expected_key(profile: &[u8]) -> Result<[u64; 4]> {
    let profile: Value = serde_json::from_slice(profile)?;
    ensure!(
        profile["zisk_revision"] == PIN && profile["hash_family"] == "Poseidon2",
        "profile does not describe this pinned ROM commitment"
    );
    let words = profile["expected_program_key_decimal"]
        .as_array()
        .context("missing expected program key")?;
    ensure!(words.len() == 4, "expected four key limbs");
    let mut result = [0u64; 4];
    for (value, output) in words.iter().zip(&mut result) {
        *output = if let Some(n) = value.as_u64() {
            n
        } else {
            let s = value
                .as_str()
                .context("key limb must be integer or decimal string")?;
            ensure!(
                !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()),
                "invalid decimal limb"
            );
            s.parse()?
        };
        ensure!(*output < Goldilocks::ORDER_U64, "noncanonical expected key");
    }
    Ok(result)
}

fn derive(elf_path: &Path, profile_path: &Path, output: &Path) -> Result<bool> {
    ensure!(
        cfg!(target_endian = "little") && cfg!(target_pointer_width = "64"),
        "pinned native ABI requires 64-bit little endian"
    );
    ensure!(
        std::mem::size_of::<Goldilocks>() == 8 && std::mem::align_of::<Goldilocks>() == 8,
        "field ABI changed"
    );
    ensure!(
        RomRomTrace::<Goldilocks>::NUM_ROWS == 1 << 22 && RomRomTrace::<Goldilocks>::ROW_SIZE == 12,
        "registered ROM geometry changed"
    );
    ensure!(
        RomRomTrace::<Goldilocks>::AIRGROUP_ID == 0
            && RomRomTrace::<Goldilocks>::AIR_ID == 1
            && RomRomTrace::<Goldilocks>::COMMIT_ID == 0,
        "ROM trace identity changed"
    );
    let profile = fs::read(profile_path)?;
    let expected = expected_key(&profile)?;
    let elf = fs::read(elf_path).context("read exact ELF snapshot")?;
    let elf_sha256 = format!("{:x}", Sha256::digest(&elf));
    let elf_blake3 = blake3::hash(&elf).to_hex().to_string();
    let threads: u64 = env::var("OMP_NUM_THREADS")
        .unwrap_or_else(|_| "1".into())
        .parse()?;
    ensure!((1..=64).contains(&threads), "OMP_NUM_THREADS must be 1..64");
    let mut directory = DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        directory.mode(0o700);
    }
    directory
        .create(output)
        .context("output directory must be fresh")?;
    create(
        &output.join("input-elf.sha256"),
        format!("{elf_sha256}\n").as_bytes(),
    )?;
    create(&output.join("expected-profile.json"), &profile)?;
    create(&output.join("source_guards.json"), GUARDS)?;

    ensure!(set_gpu_mode_c(false), "CPU backend selection rejected");
    set_hash_family_c("Poseidon2");
    set_omp_num_threads_c(threads);
    let mut trace =
        CustomRom::build::<Goldilocks>(&elf).context("pinned ELF-to-ROM transformation")?;
    let mut buffer = trace.get_buffer::<Goldilocks>();
    ensure!(
        buffer.len() == (1 << 22) * 12,
        "unexpected ROM buffer shape"
    );
    drop(trace);
    let mut root = [Goldilocks::ZERO; 4];
    let custom_commit = output.join("rom-custom-commit.bin");
    // This is the exact call made by common::write_custom_commit_trace.
    // At the hash-guarded CPU implementation, d_buffers_ is never read:
    // write_custom_commit_cpu constructs its own MerkleTreeGL and NTT, calls
    // LDE, merkelize, getRoot, then writes the packed small-domain trace.
    // No ProofCtx/globalInfo/basic/recursive setup object is consumed here.
    write_custom_commit_c(
        root.as_mut_ptr().cast(),
        4,
        22,
        23,
        12,
        std::ptr::null_mut(),
        buffer.as_mut_ptr().cast(),
        custom_commit.to_str().context("output path is not UTF-8")?,
    );
    drop(buffer);
    let words = root.map(|x| x.as_canonical_u64());
    let raw: Vec<u8> = words.iter().flat_map(|x| x.to_le_bytes()).collect();
    let mut header = [0u8; 32];
    fs::File::open(&custom_commit)?.read_exact(&mut header)?;
    ensure!(
        header.as_slice() == raw.as_slice(),
        "packed custom commit root disagrees with returned key"
    );
    create(&output.join("program.verkey.bin"), &raw)?;
    create(
        &output.join("program.verkey.json"),
        &serde_json::to_vec_pretty(&words)?,
    )?;
    let matches = words == expected;
    let report = json!({
        "format": "independent-zisk-program-key-v1", "zisk_revision": PIN,
        "build_guard_sha256": GUARD_SHA256, "source_guards_sha256": format!("{:x}", Sha256::digest(GUARDS)),
        "elf_sha256": elf_sha256, "elf_blake3": elf_blake3, "elf_bytes": elf.len(),
        "profile_sha256": format!("{:x}", Sha256::digest(&profile)), "pilout_hash": PILOUT_HASH,
        "hash_mode": "Poseidon2", "blowup_factor": 2, "merkle_arity": 4,
        "rows": 1 << 22, "extended_rows": 1 << 23, "columns": 12,
        "program_key_decimal": words.map(|x| x.to_string()), "expected_program_key_decimal": expected.map(|x| x.to_string()),
        "matches_registered_program_key": matches, "custom_commit_sha256": file_sha256(&custom_commit)?,
        "custom_commit_bytes": fs::metadata(&custom_commit)?.len(), "omp_threads": threads,
        "derived_from": "ELF bytes only, using pinned CustomRom and native CPU LDE/Merkle algorithm",
        "proof_used": false, "recursive_setup_used": false,
        "official_fresh_program_setup_cross_check": "required before acceptance"
    });
    create(
        &output.join("report.json"),
        &serde_json::to_vec_pretty(&report)?,
    )?;
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(matches)
}

fn main() -> ExitCode {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [elf, profile, output] = args.as_slice() else {
        eprintln!("usage: monad-zisk-program-key ELF EXPECTED_PROFILE NEW_PRIVATE_OUTPUT_DIR");
        return ExitCode::from(2);
    };
    match derive(Path::new(elf), Path::new(profile), Path::new(output)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => {
            eprintln!("independently derived key differs from registration; retained report");
            ExitCode::from(3)
        }
        Err(error) => {
            eprintln!("program key derivation failed: {error:#}");
            ExitCode::FAILURE
        }
    }
}
