//! Acceptance driver. Private witness-dependent receipts never enter the public index.
use hypercat::{Field, Goldilocks as F};
use monad_zisk_relation::{
    Result,
    gates::GateKind,
    hypercat_bridge::{Bridge, BridgeError, BridgeLimits},
    ir::{Builder, UNUSED},
    lower,
    profile::{FLAG_WIRE, Profile},
    r1cs::{MAX_R1CS_BYTES, R1cs, Term},
};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs::{File, OpenOptions},
    io::{Read, Write},
    path::Path,
};

fn main() {
    if let Err(error) = run() {
        eprintln!("relation validation: {error}");
        std::process::exit(1);
    }
}

fn read_bounded(path: &Path, limit: usize) -> Result<Vec<u8>> {
    let file = File::open(path)?;
    if file.metadata()?.len() > limit as u64 {
        return Err("input exceeds size limit".into());
    }
    let mut bytes = Vec::new();
    file.take(limit as u64 + 1).read_to_end(&mut bytes)?;
    if bytes.len() > limit {
        return Err("input grew beyond size limit".into());
    }
    Ok(bytes)
}

fn run() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if args.len() != 5 {
        return Err("usage: monad-zisk-relation CIRCUIT.r1cs RAW.bin STATEMENT.bin PROFILE.json NEW_PRIVATE_RECEIPT.json".into());
    }
    let profile = Profile::from_json(&read_bounded(Path::new(&args[3]), 16384)?)?;
    let receipt_path = Path::new(&args[4]);
    if receipt_path.exists() {
        return Err("private receipt already exists".into());
    }
    let encoded = read_bounded(Path::new(&args[0]), MAX_R1CS_BYTES)?;
    profile.check_r1cs_bytes(&encoded)?;
    let source = R1cs::parse(&encoded)?;
    profile.check_source(&source)?;
    drop(encoded);
    let raw_bytes = read_bounded(Path::new(&args[1]), 8 * source.header.wire_count as usize)?;
    if raw_bytes.len() != 8 * source.header.wire_count as usize {
        return Err("raw witness length mismatch".into());
    }
    let mut raw = Vec::with_capacity(source.header.wire_count as usize);
    for bytes in raw_bytes.chunks_exact(8) {
        let word = u64::from_le_bytes(bytes.try_into()?);
        if word >= F::MODULUS {
            return Err("raw witness has noncanonical field encoding".into());
        }
        raw.push(F::from(word));
    }
    let statement = read_bounded(Path::new(&args[2]), 209)?;
    let publics = profile.expected_publics(&statement)?;
    eprintln!("Checking original ordinary constraints and independent custom-gate semantics");
    check_source(&source, &raw)?;
    eprintln!("Compiling deterministic three-column relation");
    let relation = lower::compile(&source, FLAG_WIRE, 1 << 24)?;
    let relation_digest = relation.digest();
    let values = relation.assign(&raw)?;
    eprintln!(
        "Compiling Hypercat index for {} rows / {} wires",
        relation.rows.len(),
        relation.wire_count
    );
    let bridge = Bridge::compile(&relation, BridgeLimits::default())?;
    let mut columns = bridge.materialize_witness(&relation, &values)?;
    drop(values);
    eprintln!("Evaluating every compiled gate and copy equation, including padding");
    bridge.check(&columns.each_ref().map(Vec::as_slice), &publics)?;
    eprintln!(
        "Checking altered public values, constants, leaf flag, gate outputs and copy assignments"
    );
    let mut negative_cases = Vec::new();
    for index in 0..68 {
        let mut wrong = publics;
        wrong[index] += F::ONE;
        if bridge
            .check(&columns.each_ref().map(Vec::as_slice), &wrong)
            .is_ok()
        {
            return Err("altered public value accepted".into());
        }
    }
    negative_cases.push("all_68_expected_public_values".to_string());
    for (name, wire) in [("constant", 0), ("leaf_flag", FLAG_WIRE)] {
        mutate_one_wire_cell(&bridge, &relation, &mut columns, &publics, wire)?;
        negative_cases.push(name.to_string());
    }
    let mut definitions = BTreeMap::new();
    for application in &source.gate_applications {
        let definition = &source.gate_definitions[application.definition as usize];
        let kind = GateKind::from_definition(&definition.name, &definition.parameters)?;
        let entry = definitions
            .entry(definition.name.clone())
            .or_insert((0usize, 0usize));
        if entry.0 == 0 {
            let offset = match kind {
                GateKind::Cmul => 6,
                GateKind::Poseidon2 => 16,
                GateKind::CustPoseidon2 => 18,
                GateKind::EvPol4 => 18,
                GateKind::Fft4 { .. } => 12,
                GateKind::TreeSelector4 => 14,
                GateKind::SelectValueArity4 => 18,
            };
            let wires = &source.gate_wires
                [application.wires.start as usize..application.wires.end as usize];
            mutate_one_wire_cell(&bridge, &relation, &mut columns, &publics, wires[offset])?;
            negative_cases.push(format!("{}_output_cell", definition.name));
        }
        entry.0 += 1;
        // Compile one definition once below; applications share shape and parameters.
    }
    for (definition_index, definition) in source.gate_definitions.iter().enumerate() {
        let kind = GateKind::from_definition(&definition.name, &definition.parameters)?;
        let mut builder = Builder::new(kind.arity() as u32, 4096)?;
        let wires: Vec<_> = (0..kind.arity() as u32).collect();
        lower::lower_gate(&mut builder, &kind, &wires)?;
        let count = source
            .gate_applications
            .iter()
            .filter(|app| app.definition as usize == definition_index)
            .count();
        definitions.entry(definition.name.clone()).or_default().1 +=
            count * builder.relation.rows.len();
    }
    // Change two cells of one assignment row so its gate remains satisfied.
    // Only the compiled permutation can detect this local inconsistency.
    let copy = bridge.circuit().copy_permutation();
    let a_slot = copy
        .active_slot(0)
        .ok_or("first witness column has no copies")?;
    let n = bridge.circuit().row_count();
    let (row_index, row) = relation
        .rows
        .iter()
        .enumerate()
        .find(|(index, row)| {
            row.defines_output
                && row.wires[0] != UNUSED
                && row.wires[0] != row.wires[2]
                && copy.mapping()[a_slot * n + index] != a_slot * n + index
        })
        .ok_or("no copy rejection candidate")?;
    let delta = row.coefficients[0] * columns[1][row_index] + row.coefficients[1];
    columns[0][row_index] += F::ONE;
    columns[2][row_index] += delta;
    if !matches!(
        bridge.check(&columns.each_ref().map(Vec::as_slice), &publics),
        Err(BridgeError::Copy { .. })
    ) {
        return Err(
            "coordinated gate-preserving copy mutation did not fail the permutation".into(),
        );
    }
    columns[0][row_index] -= F::ONE;
    columns[2][row_index] -= delta;
    negative_cases.push("gate_preserving_copy_mutation".to_string());
    let m = bridge.metrics;
    let custom_rows: usize = definitions.values().map(|entry| entry.1).sum();
    let family_rows: BTreeMap<_, _> = definitions
        .into_iter()
        .map(|(name, (count, rows))| (name, json!({"applications":count,"rows":rows})))
        .collect();
    let report = json!({
        "format":"monad-zisk-phase2-relation-v1", "r1cs_sha256":monad_zisk_relation::profile::R1CS_SHA256,
        "relation_sha256":relation_digest, "raw_wires":relation.raw_wire_count,"lowered_wires":relation.wire_count,
        "rows":m.rows,"binding_rows":70,"ordinary_rows":m.rows-custom_rows-70,"custom_rows":family_rows,
        "domain_rows":m.domain_rows,"witness_columns":m.witness_columns,"fixed_columns":m.fixed_columns,
        "instance_columns":m.instance_columns,"compiled_degree":m.gate_degree,"active_copy_width":m.active_copy_width,
        "copy_cycles":m.copy_cycles,"copy_cells":m.copy_cells,"active_copy_cells":m.active_copy_cells,
        "copy_density":m.copy_cells as f64/m.active_copy_cells as f64,
        "dense_index_bytes":m.dense_index_bytes,"dense_witness_bytes":m.dense_witness_bytes,
        "dense_instance_bytes":m.dense_instance_bytes,
        "row_ir_logical_bytes":relation.rows.len()*std::mem::size_of::<monad_zisk_relation::ir::Row>(),
        "wire_assignment_bytes":relation.wire_count as usize*8,
        "ordinary_constraints_checked":source.constraints.len(),"custom_applications_checked":source.gate_applications.len(),
        "compiled_gate_and_copy_validation":true,"negative_cases":negative_cases,
        "outer_proof_generated":false
    });
    let receipt = json!({"public_report":report,
        "private_raw_witness_sha256":format!("{:x}",Sha256::digest(&raw_bytes)),
        "private_statement_sha256":format!("{:x}",Sha256::digest(&statement))});
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut receipt_file = options.open(receipt_path)?;
    receipt_file.write_all(serde_json::to_string_pretty(&receipt)?.as_bytes())?;
    receipt_file.write_all(b"\n")?;
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(())
}

fn mutate_one_wire_cell(
    bridge: &Bridge,
    relation: &monad_zisk_relation::ir::Relation,
    columns: &mut [Vec<F>; 3],
    publics: &[F; 68],
    wire: u32,
) -> Result<()> {
    for (row_index, row) in relation.rows.iter().enumerate() {
        if let Some(column) = row.wires.iter().position(|&candidate| candidate == wire) {
            columns[column][row_index] += F::ONE;
            let rejected = bridge
                .check(&columns.each_ref().map(Vec::as_slice), publics)
                .is_err();
            columns[column][row_index] -= F::ONE;
            if !rejected {
                return Err("altered wire cell accepted".into());
            }
            return Ok(());
        }
    }
    Err("mutation wire absent from compiled relation".into())
}

fn check_source(source: &R1cs, raw: &[F]) -> Result<()> {
    const P: u128 = F::MODULUS as u128;
    fn lc(terms: &[Term], raw: &[F]) -> u128 {
        terms.iter().fold(0, |acc, term| {
            let product = (raw[term.wire as usize].as_canonical_u64() as u128
                * term.coefficient.as_canonical_u64() as u128)
                % P;
            (acc + product) % P
        })
    }
    for (index, constraint) in source.constraints.iter().enumerate() {
        let a = lc(
            &source.terms[constraint.a.start as usize..constraint.a.end as usize],
            raw,
        );
        let b = lc(
            &source.terms[constraint.b.start as usize..constraint.b.end as usize],
            raw,
        );
        let c = lc(
            &source.terms[constraint.c.start as usize..constraint.c.end as usize],
            raw,
        );
        if a * b % P != c {
            return Err(format!("original ordinary constraint {index} failed").into());
        }
    }
    let mut signals = [0u64; 34];
    for (index, application) in source.gate_applications.iter().enumerate() {
        let definition = &source.gate_definitions[application.definition as usize];
        let gate = GateKind::from_definition(&definition.name, &definition.parameters)?;
        let wires =
            &source.gate_wires[application.wires.start as usize..application.wires.end as usize];
        for (signal, &wire) in signals.iter_mut().zip(wires) {
            *signal = raw[wire as usize].as_canonical_u64();
        }
        gate.check(&signals[..wires.len()]).map_err(|error| {
            format!(
                "original custom application {index} ({}): {error}",
                definition.name
            )
        })?;
    }
    Ok(())
}
