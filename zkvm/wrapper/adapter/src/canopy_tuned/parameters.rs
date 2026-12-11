use super::*;
mod shape;
use shape::RsShape;
pub type Base = Goldilocks;
pub type Ext = GoldilocksQuadratic;
pub type Rs = GoldilocksReedSolomonKernel;
pub type BL = GoldilocksBlake3LeafCompression;
pub type EL = GoldilocksQuadraticBlake3LeafCompression;
pub type IC = Blake3MerkleCompression;
pub type DP = MultiplicativeTwoAdicWhirDomain;
pub type MP = MultiplicativeTwoAdicWhirMaskCode;
pub type T = AesGrindingTranscript<Transcript>;
pub type Transparent<const A: usize, R = Rs> =
    WhirParameters<Base, Ext, R, R, BL, EL, IC, A, A, 64>;
pub type Scheme<const A: usize, const W: usize, const RW: usize> = WhirHidingPcs<
    Base,
    Ext,
    Rs,
    Rs,
    Rs,
    BL,
    EL,
    IC,
    A,
    A,
    4,
    RW,
    W,
    64,
    GoldilocksQuadraticWhirConstraintKernel,
    Digest,
    T,
>;
pub type Opening = WhirHidingOpening<Base, Ext, Digest>;
pub type PcsParams<'a, const A: usize> =
    WhirHidingPcsParameters<'a, Base, Ext, Rs, Rs, Rs, BL, EL, IC, A, A, 64, Digest>;

fn candidate<const A: usize, R>(
    c: Config,
) -> Result<(
    Transparent<A, R>,
    WhirHidingParameters,
    WhirHidingSoundnessParameters,
)>
where
    R: ReedSolomonKernel<Base> + ReedSolomonKernel<Base, Ext>,
{
    c.check()?;
    if c.arity as usize != A {
        return Err("arity mismatch".into());
    }
    let geometry = StirGeometry::new::<Base, A>(c.n(), c.blowup, c.final_n)?;
    let shifts = (0..1000)
        .find_map(|attempt| {
            let shifts = (0..geometry.rounds().len())
                .map(|i| Base::from(2 + attempt + i as u64))
                .collect::<Vec<_>>();
            StirDomainSchedule::new(&geometry, Base::from(7), &shifts)
                .ok()
                .map(|_| shifts)
        })
        .ok_or("no coset schedule")?;
    let claims = 5 * QUERIES[..c.trees as usize].iter().sum::<usize>();
    let (transparent, security) = Transparent::<A, R>::new_scheduled_with_soundness(
        b"monad/canopy/tunable-layout/aes256/v2",
        c.n(),
        c.blowup,
        c.final_n,
        WhirSoundnessRequest::conditional_full_rate(c.target, claims).with_grinding(24, 26),
        Base::from(7),
        &shifts,
        BL::default(),
        EL::default(),
        IC::default(),
        IC::default(),
    )?;
    let (hiding, security) = WhirHidingParameters::derive_with_soundness(
        &transparent,
        &security,
        WhirHidingSoundnessRequest::new(104, 4, c.mask_blowup, 1)?,
    )?;
    if !security.report().meets_requested_bits() {
        return Err("cap ledger below 104 bits".into());
    }
    Ok((transparent, hiding, security))
}

pub struct Parameters<const A: usize> {
    config: Config,
    pub transparent: Transparent<A>,
    pub hiding: WhirHidingParameters,
    pub security: WhirHidingSoundnessParameters,
    pub domains:
        MultiplicativeTwoAdicWhirDomains<GoldilocksReedSolomonCode, GoldilocksReedSolomonCode>,
    pub masks: MultiplicativeTwoAdicWhirMaskCodes<GoldilocksReedSolomonCode>,
    pub transparent_target_bits: u32,
    pub final_log_dimension: u32,
}
impl<const A: usize> Parameters<A> {
    pub fn new(c: Config) -> Result<Self> {
        let (transparent, hiding, security) = candidate::<A, Rs>(c)?;
        let domains = DP::prepare(&transparent, &hiding).map_err(|e| format!("domains: {e}"))?;
        let masks = MP::prepare::<Base, Ext, Rs>(&hiding).map_err(|e| format!("masks: {e}"))?;
        Ok(Self {
            config: c,
            transparent,
            hiding,
            security,
            domains,
            masks,
            transparent_target_bits: c.target,
            final_log_dimension: c.final_n,
        })
    }
    pub fn pcs(&self) -> Result<PcsParams<'_, A>> {
        Ok(PcsParams::new(
            &self.transparent,
            &self.hiding,
            &self.domains,
            &self.masks,
        )?)
    }
    pub fn opening(&self) -> Result<Opening> {
        Ok(Opening::new(
            &self.transparent,
            &self.hiding,
            self.config.polynomials(),
        )?)
    }
    pub fn prover<const W: usize, const RW: usize>(
        &self,
    ) -> Result<WhirHidingProverWorkspace<Base, Ext, Digest>> {
        Ok(WhirHidingProverWorkspace::new::<
            Rs,
            Rs,
            Rs,
            BL,
            EL,
            IC,
            DP,
            MP,
            _,
            A,
            A,
            4,
            RW,
            W,
            64,
        >(
            &self.transparent,
            &self.hiding,
            &self.domains,
            &self.masks,
            self.config.max_points(),
            1,
            &mut OsEntropy,
        )?)
    }
    pub fn verifier<const W: usize, const RW: usize>(
        &self,
    ) -> Result<WhirHidingVerifierWorkspace<Ext, Digest>> {
        let mut w = WhirHidingVerifierWorkspace::new::<Base, Rs, Rs, BL, EL, IC, A, A, 4, RW, W, 64>(
            &self.transparent,
            &self.hiding,
        )?;
        w.prepare_compact_openings(&self.hiding)?;
        Ok(w)
    }
}
pub struct OsEntropy;
impl RandomSource for OsEntropy {
    type Error = hypercat::Error;
    fn fill_bytes(&mut self, out: &mut [u8]) -> std::result::Result<(), Self::Error> {
        getrandom::fill(out).map_err(|_| hypercat::Error::BackendFailure)
    }
}
impl CryptographicRandomSource for OsEntropy {}

fn distinct(rows: usize, q: usize) -> f64 {
    if rows == 1 {
        1.0
    } else {
        -(rows as f64) * ((q as f64) * (-1.0 / rows as f64).ln_1p()).exp_m1()
    }
}
fn frontier(log: u32, q: usize, height: u32) -> f64 {
    (0..height)
        .map(|l| {
            let rows = 1usize << (log - l);
            2.0 * distinct(rows / 2, q) - distinct(rows, q)
        })
        .sum()
}
fn framing_bits(rounds: usize, masks: usize, sources: usize) -> usize {
    let sumchecks = rounds + 2;
    let round_sources = if rounds == 0 { 0 } else { sources + rounds - 1 };
    let base_sources = if rounds == 0 { sources } else { 1 };
    353 + 33 * sumchecks + 66 * rounds + 65 * (round_sources + base_sources) + 192 * masks
}
// Screening estimate, not a peak-RSS bound. Includes source codewords, trees,
// and two dense extension-field tables per possible opening point.
fn memory_estimate(c: Config) -> f64 {
    let words = 2f64.powi((c.n() + c.blowup) as i32);
    words * (8.0 * c.polynomials() as f64 + 64.0 * c.trees as f64 / c.arity as f64)
        + 32.0 * c.max_points() as f64 * 2f64.powi(c.n() as i32)
}
#[derive(serde::Serialize)]
struct Projection {
    config: Config,
    whole_wrapper: f64,
    cap_compact: f64,
    bottom_paths: f64,
    replaced_paths: f64,
    cap_bits: f64,
    memory_screen_gib: f64,
    initial_query_count: usize,
    first_source_value_bytes: f64,
}
fn project<const A: usize>(c: Config) -> Result<Projection> {
    let (t, h, s) = candidate::<A, RsShape>(c)?;
    let groups = vec![c.width(); c.trees as usize];
    let size = h.project_row_batched_source_proof_size::<Base, Ext>(A, 32, &groups)?;
    let last = h.oracles().last().ok_or("missing final oracle")?;
    let compact = size.total_bytes()
        - distinct(last.codeword_rows(), t.query_count()) * 16.0
        - size.mask_value_bytes() / 2.0
        + framing_bits(h.rounds().len(), h.mask_groups().len(), c.polynomials()).div_ceil(8) as f64;
    let bottom = (0..c.trees as usize)
        .map(|i| 32.0 * frontier(c.leaf_log(i), QUERIES[i], c.tree_height(i)))
        .sum::<f64>();
    let replaced = (0..c.trees as usize)
        .map(|i| 32.0 * frontier(c.leaf_log(i), QUERIES[i], c.leaf_log(i)))
        .sum::<f64>();
    let framing = (8 + CONFIG_BYTES + 32 + c.trees as usize * 8 + 8) as f64;
    let q = h.rounds()[0].query_count();
    let first = h.oracles()[0];
    Ok(Projection {
        config: c,
        whole_wrapper: 127857.51321024801 - replaced + bottom + compact + framing,
        cap_compact: compact,
        bottom_paths: bottom,
        replaced_paths: replaced,
        cap_bits: s.report().achieved_bits(),
        memory_screen_gib: memory_estimate(c) / 1073741824.0,
        initial_query_count: q,
        first_source_value_bytes: distinct(first.codeword_rows(), q)
            * A as f64
            * 8.0
            * c.polynomials() as f64,
    })
}
fn sweep<const A: usize>(rows: &mut Vec<Projection>, attempts: &mut usize) -> Result<()> {
    for packed in [0, 1] {
        for aligned in [0, 1] {
            for trees in [1, 4, 5, 14] {
                let mut best: Option<Projection> = None;
                for height in 1..=22 {
                    for blowup in 2..=14 {
                        let seed = Config {
                            height,
                            scale: 0,
                            blowup,
                            arity: A as u32,
                            packed,
                            aligned,
                            trees,
                            mask_blowup: 12,
                            final_n: 4,
                            target: 105,
                            fresh_width: 4,
                        };
                        if memory_estimate(seed) > 48.0 * 1073741824.0 {
                            continue;
                        }
                        for final_n in 1..=10 {
                            for mask_blowup in [12, 14, 16] {
                                for target in 105..=116 {
                                    let c = Config {
                                        final_n,
                                        mask_blowup,
                                        target,
                                        ..seed
                                    };
                                    if c.check().is_err() {
                                        continue;
                                    }
                                    *attempts += 1;
                                    if let Ok(p) = project::<A>(c) {
                                        if best
                                            .as_ref()
                                            .is_none_or(|b| p.whole_wrapper < b.whole_wrapper)
                                        {
                                            best = Some(p);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some(best) = best {
                    eprintln!(
                        "A={A} packed={packed} aligned={aligned} trees={trees}: {:.2} KiB",
                        best.whole_wrapper / 1024.0
                    );
                    rows.push(best);
                }
            }
        }
    }
    Ok(())
}
pub fn tune(path: &Path) -> Result<()> {
    let mut rows = Vec::new();
    let mut attempts = 0;
    sweep::<4>(&mut rows, &mut attempts)?;
    sweep::<8>(&mut rows, &mut attempts)?;
    sweep::<16>(&mut rows, &mut attempts)?;
    rows.sort_by(|a, b| a.whole_wrapper.total_cmp(&b.whole_wrapper));
    std::fs::write(
        path,
        serde_json::to_vec_pretty(
            &json!({"attempts":attempts,"baseline_expected":127857.51321024801,"memory_screen_limit_gib":48,"candidates":rows}),
        )?,
    )?;
    Ok(())
}
