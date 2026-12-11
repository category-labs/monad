//! Export actual backend mask shapes for the shared-pad communication study.
#[allow(dead_code)]
#[path = "size_sweep.rs"]
mod outer;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = std::env::args()
        .nth(1)
        .ok_or("usage: canopy_shared_mask_shapes OUTPUT_JSON")?;
    std::fs::write(
        path,
        serde_json::to_vec_pretty(&outer::canopy_joint_candidates())?,
    )?;
    Ok(())
}
