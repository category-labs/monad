//! Export actual randomized column geometry for scalar-fold accounting.
#[allow(dead_code)]
#[path = "size_sweep.rs"]
mod outer;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = std::env::args()
        .nth(1)
        .ok_or("usage: scalar_fold_shapes OUTPUT_JSON")?;
    let (capacity, capacity_rejected) = outer::scalar_fold_candidates(false);
    let (johnson, johnson_rejected) = outer::scalar_fold_candidates(true);
    let result = serde_json::json!({"scope":"legacy candidate generator; scalar audit must validate each candidate",
        "capacity":capacity, "capacity_rejected":capacity_rejected,
        "johnson":johnson, "johnson_rejected":johnson_rejected});
    std::fs::write(path, serde_json::to_vec_pretty(&result)?)?;
    Ok(())
}
