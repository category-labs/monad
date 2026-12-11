//! Shared-continuation screen using the existing outer-profile size model.
//! Added join costs are estimates; no new composed security claim is made.
#[allow(dead_code)]
#[path = "size_sweep.rs"]
mod outer;
use serde_json::{Value, json};

fn distinct(n: usize, q: usize) -> f64 {
    if n == 1 {
        1.0
    } else {
        -(n as f64) * ((q as f64) * (-1.0 / n as f64).ln_1p()).exp_m1()
    }
}
fn frontier(log: u32, q: usize, height: u32) -> f64 {
    32.0 * (0..height)
        .map(|l| {
            let n = 1 << (log - l);
            2.0 * distinct(n / 2, q) - distinct(n, q)
        })
        .sum::<f64>()
}
fn number(v: &Value, key: &str) -> usize {
    v[key].as_u64().expect("model integer") as usize
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = std::env::args()
        .nth(1)
        .ok_or("usage: canopy_joint_sweep OUTPUT_JSON")?;
    let candidates = outer::canopy_joint_candidates();
    let mut rows = Vec::new();
    for candidate in &candidates {
        let s = &candidate["schedule"];
        let p = &candidate["projection"];
        let g = p["geometry"]["main"].as_array().ok_or("main geometry")?;
        if g.len() < 2 {
            continue;
        }
        let mut q = p["queries"]["rounds"]
            .as_array()
            .ok_or("round queries")?
            .clone();
        q.push(p["queries"]["final"].clone());
        let a = number(s, "fold_arity");
        let old_log = number(&g[0], "codeword_row_log") as u32;
        let next_log = number(&g[1], "codeword_row_log") as u32;
        let q0 = q[0].as_u64().ok_or("initial q")? as usize;
        let q1 = q[1].as_u64().ok_or("next q")? as usize;
        let destination_log = 24 - a.ilog2();
        let height = old_log - destination_log + 3;
        let baseline = p["bytes"]["expected_compact_submission"]
            .as_f64()
            .ok_or("size")?;
        let bottom = frontier(old_log, q0, height);
        let old_paths = frontier(old_log, q0, old_log);
        let cap_paths = frontier(next_log, q1, next_log);
        let cap_values = distinct(1 << next_log, q1) * a as f64 * 8.0;
        let delta = bottom + cap_paths + cap_values - old_paths;
        let mq = number(&p["queries"], "mask");
        let mask_rows = (mq + 1).next_power_of_two() << number(s, "mask_log_blowup");
        let pad = 32.0
            + 16.0 * (mq + 1) as f64
            + 32.0 * distinct(mask_rows, mq)
            + frontier(mask_rows.ilog2(), mq, mask_rows.ilog2());
        rows.push(json!({
            "schedule":s,"outer_expected_bytes":baseline,
            "outer_security_only":p["security"],
            "height_above_row_hashes":height,"aligned_message_log":destination_log,
            "first_queries":q0,"cap_queries":q1,"cap_leaf_log":next_log,
            "source_storage_bytes":p["geometry"]["initial_source_codeword_total_bytes"],
            "original_source_paths":old_paths,"bottom_paths":bottom,
            "added_cap_values":cap_values,"added_cap_paths":cap_paths,
            "authentication_delta":delta,"remaining_join_budget":-delta,
            "optimistic_total_before_join_costs":baseline+delta,
            "masked_cross_bytes":16,"illustrative_pad_group_bytes":pad,
            "illustrative_total_with_pad":baseline+delta+16.0+pad,
        }));
    }
    rows.sort_by(|a, b| {
        a["illustrative_total_with_pad"]
            .as_f64()
            .unwrap()
            .total_cmp(&b["illustrative_total_with_pad"].as_f64().unwrap())
    });
    let result = json!({
        "format":"canopy-joint-outer-sweep-v1",
        "scope":"Shared-continuation cost screen, not a constructed proof or composed security certificate",
        "grinding":"fixed at 24/26; source log blowup <=3; packed cap; first join only",
        "profiles":rows.len(),"accepted_baseline_expected_bytes":127857.51321024801,
        "rows":rows,
    });
    std::fs::write(path, serde_json::to_vec_pretty(&result)?)?;
    Ok(())
}
