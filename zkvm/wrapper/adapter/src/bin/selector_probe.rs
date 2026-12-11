//! Measure direct public selectors on the exact registered wrapper circuit.
//! No witness or proof inputs are read, and the proof protocol is unchanged.

use hypercat::{ExtensionField, Field, Goldilocks as F, GoldilocksQuadratic as E};
use monad_zisk_relation::{
    Result,
    hypercat_bridge::{Bridge, BridgeLimits},
    lower,
    profile::{FLAG_WIRE, Profile, R1CS_SHA256},
    public_selectors::PublicSelectorProgram,
    r1cs::{MAX_R1CS_BYTES, R1cs},
};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{fs::File, hint::black_box, io::Read, mem::size_of, time::Instant};

const PROFILE: &[u8] = include_bytes!("../../../results/phase1/profile.json");
const RELATION_SHA256: &str = "15f548b97be1711506a514c1feea4bf1b3714b4497e9935ea80f3f815b7e5da9";
const LOG_ROWS: usize = 24;

fn main() {
    if let Err(error) = run() {
        eprintln!("selector_probe: {error}");
        std::process::exit(1);
    }
}

fn point(sample: usize) -> Vec<E> {
    (0..LOG_ROWS)
        .map(|coordinate| {
            let mut hash = Sha256::new();
            hash.update(b"monad-zisk-selector-probe-v1");
            hash.update((sample as u64).to_le_bytes());
            hash.update((coordinate as u64).to_le_bytes());
            let bytes = hash.finalize();
            E::new(
                F::from(u64::from_le_bytes(bytes[..8].try_into().unwrap())),
                F::from(u64::from_le_bytes(bytes[8..16].try_into().unwrap())),
            )
        })
        .collect()
}

// Exact loop order of Hypercat's existing terminal evaluator: eliminate the
// most-significant live row bit first. The DAG eliminates low bits first.
fn dense(column: &[F], point: &[E], scratch: &mut [E]) -> E {
    for (output, &value) in scratch.iter_mut().zip(column) {
        *output = E::from_base(value);
    }
    let mut active = column.len();
    for &coordinate in point.iter().rev() {
        let half = active / 2;
        for i in 0..half {
            let low = scratch[i];
            scratch[i] = low + (scratch[half + i] - low) * coordinate;
        }
        active = half;
    }
    scratch[0]
}

fn run() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [circuit_path] = args.as_slice() else {
        return Err("usage: selector_probe CIRCUIT_R1CS".into());
    };
    let start = Instant::now();
    let mut bytes = Vec::new();
    File::open(circuit_path)?
        .take((MAX_R1CS_BYTES + 1) as u64)
        .read_to_end(&mut bytes)?;
    if bytes.len() > MAX_R1CS_BYTES {
        return Err("R1CS exceeds size limit".into());
    }
    let profile = Profile::from_json(PROFILE)?;
    profile.check_r1cs_bytes(&bytes)?;
    let source = R1cs::parse(&bytes)?;
    profile.check_source(&source)?;
    let relation = lower::compile(&source, FLAG_WIRE, 1 << LOG_ROWS)?;
    if relation.digest() != RELATION_SHA256 {
        return Err("compiled relation identity changed".into());
    }
    drop(source);
    drop(bytes);
    let bridge = Bridge::compile(&relation, BridgeLimits::default())?;
    drop(relation);
    let relation_seconds = start.elapsed().as_secs_f64();
    let circuit = bridge.circuit();
    let columns: Vec<_> = circuit
        .committed_fixed_columns()
        .iter()
        .map(|&column| circuit.fixed_column(column))
        .collect::<std::result::Result<_, _>>()?;
    if columns.len() != 5 || circuit.row_count() != 1 << LOG_ROWS {
        return Err("unexpected fixed selector geometry".into());
    }

    eprintln!("Compiling public selector program");
    let start = Instant::now();
    let program = PublicSelectorProgram::compile(&columns, 1 << 22)?;
    let compile_seconds = start.elapsed().as_secs_f64();
    let mut scratch = vec![E::ZERO; program.scratch_elements()];
    let mut output = [E::ZERO; 5];
    let mut dense_scratch = vec![E::ZERO; 1 << LOG_ROWS];
    let mut dense_seconds = Vec::new();
    let mut evaluation_digests = Vec::new();
    for sample in 0..3 {
        eprintln!("Checking all five selectors against dense reference, sample {sample}");
        let point = point(sample);
        program.evaluate(&point, &mut scratch, &mut output)?;
        let start = Instant::now();
        for (column, &actual) in columns.iter().zip(&output) {
            if dense(column, &point, &mut dense_scratch) != actual {
                return Err("DAG evaluation differs from dense reference".into());
            }
        }
        dense_seconds.push(start.elapsed().as_secs_f64());
        let mut hash = Sha256::new();
        for value in output {
            hash.update(value.c0().as_canonical_u64().to_le_bytes());
            hash.update(value.c1().as_canonical_u64().to_le_bytes());
        }
        evaluation_digests.push(format!("{:x}", hash.finalize()));
    }
    // Check exact active/padding boundary and power-of-two boundaries without
    // a dense fold. These also catch coordinate reversal and zero padding.
    let rows = [
        0,
        1,
        69,
        1 << 22,
        (1 << 23) - 1,
        1 << 23,
        bridge.metrics.rows - 1,
        bridge.metrics.rows,
        (1 << LOG_ROWS) - 1,
    ];
    for row in rows {
        let point: Vec<_> = (0..LOG_ROWS)
            .map(|bit| E::from(((row >> bit) & 1) as u64))
            .collect();
        program.evaluate(&point, &mut scratch, &mut output)?;
        for (column, &actual) in columns.iter().zip(&output) {
            if actual != E::from_base(column[row]) {
                return Err("DAG Boolean evaluation differs from registered row".into());
            }
        }
    }
    drop(dense_scratch);
    let points: Vec<_> = (0..128).map(point).collect();
    let mut elapsed = Vec::with_capacity(points.len());
    for point in &points {
        let start = Instant::now();
        program.evaluate(
            black_box(point),
            black_box(&mut scratch),
            black_box(&mut output),
        )?;
        black_box(&output);
        elapsed.push(start.elapsed().as_secs_f64());
    }
    let mut sorted = elapsed.clone();
    sorted.sort_by(f64::total_cmp);
    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "format": "monad-zisk-public-selector-probe-v1",
            "r1cs_sha256": R1CS_SHA256,
            "relation_sha256": RELATION_SHA256,
            "rows": bridge.metrics.rows,
            "domain_rows": circuit.row_count(),
            "fixed_columns": columns.len(),
            "relation_seconds": relation_seconds,
            "selector_compile_seconds": compile_seconds,
            "constants": program.constant_count(),
            "interpolation_operations": program.operation_count(),
            "operations_by_coordinate": program.operations_by_coordinate(),
            "retained_program_bytes": program.retained_bytes(),
            "scratch_bytes": scratch.len() * size_of::<E>(),
            "dense_selector_bytes": columns.len() * circuit.row_count() * size_of::<F>(),
            "dense_scratch_bytes": circuit.row_count() * size_of::<E>(),
            "dense_all_five_seconds": dense_seconds,
            "all_five_evaluation_seconds": elapsed,
            "median_all_five_seconds": (sorted[63] + sorted[64]) / 2.0,
            "dense_extension_point_checks": 3,
            "boolean_rows_checked": rows,
            "evaluation_sha256": evaluation_digests,
            "all_checks_passed": true,
            "protocol_modified": false,
            "point_source": "SHA256(monad-zisk-selector-probe-v1 || sample_le64 || coordinate_le64), first two u64 reduced into Goldilocks"
        }))?
    );
    Ok(())
}
