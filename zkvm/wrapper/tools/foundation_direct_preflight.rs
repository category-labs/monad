//! Construct only the direct compiler's source targets and arithmetic rows.
//! No witness, fixed polynomial, Merkle tree or proof is constructed.
use std::path::Path;
use std::{env, fs};
use anyhow::{ensure, Result};
use monad_zisk_plonky2_bridge::{compiler, input};
use serde_json::json;

fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    ensure!(args.len() == 3, "usage: foundation_direct_preflight <r1cs> <profile> <new-report>");
    let output = Path::new(&args[2]);
    ensure!(!output.try_exists()?, "report path already exists");
    let source = input::load_source(Path::new(&args[0]), Path::new(&args[1]))?;
    let pending = compiler::compile(&source)?;
    let config = &pending.builder.config;
    ensure!(config.num_wires == 135 && config.num_routed_wires == 37
        && !config.zero_knowledge && config.num_constants == 2, "foundation configuration");
    let rows = pending.stats.leaf_row_prediction.padded_rows;
    ensure!([1usize<<19,1usize<<20,1usize<<21].contains(&rows), "proved full-source row bound");
    let report = json!({
        "format": "zisk-foundation-direct-preflight-v1",
        "source_witness_read": false, "proof_generated": false,
        "fixed_columns_constructed": false, "registration_authenticated": false,
        "num_wires": config.num_wires, "num_routed_wires": config.num_routed_wires,
        "stock_blinding": config.zero_knowledge,
        "terminal_mask_rows_planned": pending.stats.leaf_row_prediction.zero_knowledge_blinding_rows,
        "source_target_count": pending.raw_targets.len(),
        "parameters": {"rate_bits":11,"queries":13,"work_bits":32,"folds":[4,3],
            "batching":"affine","fixed_columns":"derived"},
        "strict_degrees": [rows+64,rows/16+8,rows/128+4],
        "domains": [rows*2048,rows*128,rows*16],
        "compiler": pending.stats,
        "scope": "Full source lowering and deterministic row prediction, not full registration or security closure"
    });
    let encoded = serde_json::to_vec_pretty(&report)?;
    fs::write(output, &encoded)?;
    println!("{}", String::from_utf8(encoded)?);
    Ok(())
}
