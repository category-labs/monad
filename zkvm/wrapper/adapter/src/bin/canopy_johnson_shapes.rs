//! Matched Johnson comparison; retains rejected geometry/security candidates.
#[allow(dead_code)]
#[path = "size_sweep.rs"]
mod outer;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = std::env::args()
        .nth(1)
        .ok_or("usage: canopy_johnson_shapes OUTPUT_JSON")?;
    let (admitted, rejected) = outer::canopy_joint_candidates_for_model(true);
    let result = serde_json::json!({"model":"Johnson BCHKS25 / STIR recurrence; main agreement sqrt(rate)+eta; mask bound 1.05*sqrt(rate)",
        "grinding":"24/26", "source_log_blowup_maximum":3,
        "admitted":admitted, "rejected":rejected});
    std::fs::write(path, serde_json::to_vec_pretty(&result)?)?;
    Ok(())
}
