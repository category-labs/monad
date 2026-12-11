use hypercat::{
    Blake3MerkleCompression, Goldilocks, GoldilocksBlake3LeafCompression, GoldilocksQuadratic,
    GoldilocksQuadraticBlake3LeafCompression, GoldilocksReedSolomonKernel, SoundnessError,
    SoundnessField, StirDomainSchedule, StirGeometry, WhirHidingParameters,
    WhirHidingSoundnessRequest, WhirParameters, WhirSoundnessRequest,
};
type Parameters = WhirParameters<
    Goldilocks,
    GoldilocksQuadratic,
    GoldilocksReedSolomonKernel,
    GoldilocksReedSolomonKernel,
    GoldilocksBlake3LeafCompression,
    GoldilocksQuadraticBlake3LeafCompression,
    Blake3MerkleCompression,
    16,
    16,
    64,
>;

fn main() {
    for n in 18..=26_u32 {
        let mu = n as usize + 2;
        let ell = if 4 + mu.div_ceil(4) <= 8 + mu.div_ceil(8) {
            4
        } else {
            8
        };
        let g = if ell == 4 { 2 } else { 3 };
        let b = mu.div_ceil(ell);
        let d = (ell + 2).max(7);
        let m = mu * (d + 1) + (mu + g) * (2 * b + 2) + 3;
        let e = mu * d + ell + 1 + (mu + g) * (2 * b + 1) + b + 2 + 3 + 5;
        let prefix_and_statement = 16 * e + 40 + 269;
        let preferred_final_n = 8 + n % 4;
        let mut best: Option<(f64, String)> = None;
        for final_n in [preferred_final_n, preferred_final_n + 4] {
            for blowup in 3..=8.min(32 - n) {
                let Ok(geometry) = StirGeometry::new::<Goldilocks, 16>(n, blowup, final_n) else {
                    continue;
                };
                let start = Goldilocks::from(7);
                let count = geometry.rounds().len();
                let Some(shifts) = (0..10000_u64).find_map(|attempt| {
                    let values = (0..count as u64)
                        .map(|i| Goldilocks::from(2 + attempt * count as u64 + i))
                        .collect::<Vec<_>>();
                    StirDomainSchedule::new(&geometry, start, &values)
                        .ok()
                        .map(|_| values)
                }) else {
                    continue;
                };
                for transparent_bits in 100..=112 {
                    let request = WhirSoundnessRequest::conditional_full_rate(transparent_bits, 10)
                        .with_grinding(12, 16);
                    let Ok((transparent, transparent_security)) =
                        Parameters::new_scheduled_with_soundness(
                            b"monad/phase1/size-projection",
                            n,
                            blowup,
                            final_n,
                            request,
                            start,
                            &shifts,
                            GoldilocksBlake3LeafCompression::default(),
                            GoldilocksQuadraticBlake3LeafCompression::default(),
                            Blake3MerkleCompression::default(),
                            Blake3MerkleCompression::default(),
                        )
                    else {
                        continue;
                    };
                    for mask_blowup in 7..=11 {
                        let request = WhirHidingSoundnessRequest::new(100, 4, mask_blowup, 1)
                            .unwrap()
                            .with_private_linear_mask_capacity(m, n as usize)
                            .unwrap()
                            .with_fresh_main_leaf_group_size(16)
                            .unwrap();
                        let Ok((hiding, security)) = WhirHidingParameters::derive_with_soundness(
                            &transparent,
                            &transparent_security,
                            request,
                        ) else {
                            continue;
                        };
                        let main_logs: Vec<_> = hiding
                            .oracles()
                            .iter()
                            .map(|shape| shape.codeword_rows().trailing_zeros())
                            .collect();
                        let scalar_logs: Vec<_> = main_logs.iter().map(|n| n + 4).collect();
                        let mask_logs: Vec<_> = hiding
                            .mask_groups()
                            .iter()
                            .map(|group| group.code().codeword_length().trailing_zeros())
                            .collect();
                        if scalar_logs
                            .iter()
                            .chain(&main_logs)
                            .chain(&mask_logs)
                            .any(|&log| log > 32)
                        {
                            continue;
                        }
                        let report = security.report();
                        let second_numerator = mu * (b + 1) + g * (2 * b + 1);
                        let outer_numerator = mu * d + second_numerator + mu + g + 1 + (m - 3);
                        let field_bits = GoldilocksQuadratic::LOG2_ORDER_LOWER_BOUND;
                        let outer_error = SoundnessError::from_log2_probability(
                            (outer_numerator as f64).log2() - field_bits,
                        )
                        .unwrap();
                        let auth_error = SoundnessError::from_bits(128.0).unwrap();
                        let oracle_mask_abort =
                            SoundnessError::from_log2_probability(1.0 - field_bits).unwrap();
                        let complete_bits = report
                            .knowledge_error()
                            .union(outer_error)
                            .union(auth_error)
                            .bits();
                        let privacy_bits = report.privacy_error().union(oracle_mask_abort).bits();
                        if complete_bits < 100.0 || privacy_bits < 100.0 {
                            continue;
                        }
                        let round_queries = transparent_security
                            .rounds()
                            .iter()
                            .map(|r| r.query_count())
                            .collect::<Vec<_>>();
                        let Ok(projected) = hiding
                        .project_row_batched_source_proof_size::<Goldilocks, GoldilocksQuadratic>(
                            16,
                            32,
                            &[3, 3, 2],
                        )
                    else {
                        continue;
                    };
                        let total = projected.total_bytes() + prefix_and_statement as f64;
                        if best.as_ref().is_none_or(|p| total < p.0) {
                            best = Some((
                                total,
                                format!(
                                    "final-n={} pcs={:.0} fixed={} auth-values={:.0} auth-siblings={:.0} outer+submission={} rate=2^-{} mask-rate=2^-{} rq={:?} fq={} mq={} t-target={} pcs-bits={:.3} complete-bits={:.3} privacy-bits={:.3} scalar-logs={:?} main-rs-logs={:?} mask-rs-logs={:?}",
                                    final_n,
                                    projected.total_bytes(),
                                    projected.fixed_bytes(),
                                    projected.authentication_value_bytes(),
                                    projected.authentication_sibling_bytes(),
                                    prefix_and_statement,
                                    blowup,
                                    mask_blowup,
                                    round_queries,
                                    transparent_security.query_count(),
                                    report.mask_query_count(),
                                    transparent_bits,
                                    report.achieved_bits(),
                                    complete_bits,
                                    privacy_bits,
                                    scalar_logs,
                                    main_logs,
                                    mask_logs
                                ),
                            ));
                        }
                    }
                }
            }
        }
        if let Some((total, detail)) = best {
            println!("n={n} M={m} E={e} projected total={total:.0} {detail}");
        } else {
            println!("n={n} M={m} E={e} no candidate in selected schedule");
        }
    }
}
