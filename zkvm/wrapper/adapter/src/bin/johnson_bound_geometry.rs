//! Geometry-only export for comparing explicit Johnson agreement theorems.
use hypercat::{Goldilocks, GoldilocksQuadratic, SoundnessField, StirGeometry};
use monad_zisk_relation::prover_parameters::LOG_ROWS;
use serde_json::{Value, json};

fn append<const A: usize>(rows: &mut Vec<Value>) {
    for log_blowup in 1..=3 {
        for final_log_dimension in 1..=12 {
            let mut row = json!({"fold_arity": A, "log_blowup": log_blowup,
                "final_log_dimension": final_log_dimension});
            match StirGeometry::new::<Goldilocks, A>(LOG_ROWS, log_blowup, final_log_dimension) {
                Ok(geometry) => {
                    let mut stages: Vec<_> = geometry
                        .rounds()
                        .iter()
                        .map(|round| {
                            json!({
                                "log_degree": round.input_log_degree(),
                                "log_domain": round.input_log_domain_size(),
                                "log_inverse_rate": round.input_log_inverse_rate(),
                            })
                        })
                        .collect();
                    let final_geometry = geometry.final_geometry();
                    stages.push(json!({
                        "log_degree": final_geometry.input_log_degree(),
                        "log_domain": final_geometry.input_log_domain_size(),
                        "log_inverse_rate": final_geometry.input_log_inverse_rate(),
                    }));
                    row["stages"] = json!(stages);
                }
                Err(error) => row["geometry_error"] = json!(error.to_string()),
            }
            rows.push(row);
        }
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = std::env::args()
        .nth(1)
        .ok_or("usage: johnson_bound_geometry OUTPUT_JSON")?;
    let mut rows = Vec::new();
    append::<4>(&mut rows);
    append::<8>(&mut rows);
    append::<16>(&mut rows);
    let result = json!({"log_rows": LOG_ROWS,
        "field_bits_lower_bound": GoldilocksQuadratic::LOG2_ORDER_LOWER_BOUND,
        "fold_grinding_bits": 24, "query_grinding_bits": 26,
        "transparent_target_bits": 101, "outer_target_bits": 100,
        "mask_log_blowups": [11,12,13,14], "geometries": rows});
    std::fs::write(path, serde_json::to_vec_pretty(&result)?)?;
    Ok(())
}
