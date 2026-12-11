//! Export the public padded copy permutation of the accepted wrapper relation.

use monad_zisk_relation::{
    Result,
    hypercat_bridge::{Bridge, BridgeLimits},
    lower,
    profile::{FLAG_WIRE, Profile, R1CS_SHA256},
    r1cs::{MAX_R1CS_BYTES, R1cs},
};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    path::{Path, PathBuf},
};

const PROFILE: &[u8] = include_bytes!("../../../results/phase1/profile.json");
const RELATION_SHA256: &str = "15f548b97be1711506a514c1feea4bf1b3714b4497e9935ea80f3f815b7e5da9";
const LOG_ROWS: u32 = 24;
const ROWS: usize = 1 << LOG_ROWS;
const ACTIVE_WIDTH: usize = 3;
const PADDED_WIDTH: usize = 4;
const EXPECTED_MOVED_CELLS: usize = 25_765_731;
const HEADER_LEN: usize = 88;
const BLOCK_CELLS: usize = 1 << 14;

fn main() {
    if let Err(error) = run() {
        eprintln!("export_permutation: {error}");
        std::process::exit(1);
    }
}

fn run() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [circuit_path, output] = args.as_slice() else {
        return Err("usage: export_permutation CIRCUIT_R1CS NEW_MAPPING_FILE".into());
    };
    let output = Path::new(output);
    match output.symlink_metadata() {
        Ok(_) => return Err("mapping output already exists".into()),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => return Err(error.into()),
    }

    let input = File::open(circuit_path)?;
    if !input.metadata()?.is_file() {
        return Err("circuit input must be a regular file".into());
    }
    let mut bytes = Vec::new();
    input
        .take((MAX_R1CS_BYTES + 1) as u64)
        .read_to_end(&mut bytes)?;
    if bytes.len() > MAX_R1CS_BYTES {
        return Err("R1CS exceeds size limit".into());
    }

    let profile = Profile::from_json(PROFILE)?;
    profile.check_r1cs_bytes(&bytes)?;
    let source = R1cs::parse(&bytes)?;
    profile.check_source(&source)?;
    let relation = lower::compile(&source, FLAG_WIRE, ROWS)?;
    if relation.digest() != RELATION_SHA256 {
        return Err("compiled relation identity changed".into());
    }
    drop(source);
    drop(bytes);

    let bridge = Bridge::compile(&relation, BridgeLimits::default())?;
    drop(relation);
    let permutation = bridge.circuit().copy_permutation();
    if bridge.metrics.domain_rows != ROWS
        || permutation.witness_columns() != [0, 1, 2]
        || permutation.mapping().len() != ROWS * ACTIVE_WIDTH
        || bridge.metrics.copy_cells != EXPECTED_MOVED_CELLS
    {
        return Err("copy permutation geometry differs from the accepted relation".into());
    }

    let mut nonce = [0u8; 16];
    getrandom::fill(&mut nonce).map_err(|error| std::io::Error::other(error.to_string()))?;
    let suffix: String = nonce.iter().map(|byte| format!("{byte:02x}")).collect();
    let temp_path = output.with_file_name(format!(".mulperm-{suffix}.tmp"));
    let file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&temp_path)?;
    let temp = TemporaryOutput(temp_path);

    let (mapping_sha256, moved_cells) = write_mapping(&file, permutation.mapping())?;
    file.sync_all()?;
    drop(file);
    // Publish completed data atomically in the same directory. If output already exists,
    // hard_link fails without touching it, including when two exporters race.
    fs::hard_link(&temp.0, output)?;
    println!(
        "{}",
        json!({
            "format": "MPMAP001",
            "r1cs_sha256": R1CS_SHA256,
            "relation_sha256": RELATION_SHA256,
            "mapping_sha256": mapping_sha256,
            "log_rows": LOG_ROWS,
            "active_width": ACTIVE_WIDTH,
            "padded_width": PADDED_WIDTH,
            "mapping_cells": ROWS * PADDED_WIDTH,
            "moved_cells": moved_cells,
            "mapping_bytes": HEADER_LEN + 4 * ROWS * PADDED_WIDTH,
        })
    );
    Ok(())
}

struct TemporaryOutput(PathBuf);

impl Drop for TemporaryOutput {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn decode_digest(hex: &str) -> Result<[u8; 32]> {
    let mut result = [0u8; 32];
    for (i, byte) in result.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16)?;
    }
    Ok(result)
}

fn write_mapping(mut output: impl Write, active_mapping: &[usize]) -> Result<(String, usize)> {
    let count = ROWS * PADDED_WIDTH;
    let mut header = [0u8; HEADER_LEN];
    header[..8].copy_from_slice(b"MPMAP001");
    header[8..12].copy_from_slice(&LOG_ROWS.to_le_bytes());
    header[12..16].copy_from_slice(&(ACTIVE_WIDTH as u32).to_le_bytes());
    header[16..24].copy_from_slice(&(count as u64).to_le_bytes());
    header[24..56].copy_from_slice(&decode_digest(R1CS_SHA256)?);
    header[56..88].copy_from_slice(&decode_digest(RELATION_SHA256)?);
    output.write_all(&header)?;
    let mut digest = Sha256::new();
    digest.update(header);

    let mut moved = 0;
    let mut block = [0u8; BLOCK_CELLS * 4];
    for (block_id, destinations) in active_mapping.chunks_exact(BLOCK_CELLS).enumerate() {
        let start = block_id * BLOCK_CELLS;
        for (i, (&dest, bytes)) in destinations
            .iter()
            .zip(block.chunks_exact_mut(4))
            .enumerate()
        {
            if dest >= active_mapping.len() {
                return Err("destination leaves the active copy domain".into());
            }
            moved += usize::from(dest != start + i);
            bytes.copy_from_slice(&(dest as u32).to_le_bytes());
        }
        output.write_all(&block)?;
        digest.update(block);
    }
    if moved != EXPECTED_MOVED_CELLS {
        return Err("moved cell count differs from the accepted relation".into());
    }
    for start in (active_mapping.len()..count).step_by(BLOCK_CELLS) {
        for (i, bytes) in block.chunks_exact_mut(4).enumerate() {
            bytes.copy_from_slice(&((start + i) as u32).to_le_bytes());
        }
        output.write_all(&block)?;
        digest.update(block);
    }
    Ok((format!("{:x}", digest.finalize()), moved))
}
