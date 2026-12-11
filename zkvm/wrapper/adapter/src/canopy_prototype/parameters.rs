use super::*;

pub type Base = Goldilocks;
pub type Ext = GoldilocksQuadratic;
pub type Rs = GoldilocksReedSolomonKernel;
pub type BL = GoldilocksBlake3LeafCompression;
pub type EL = GoldilocksQuadraticBlake3LeafCompression;
pub type IC = Blake3MerkleCompression;
pub type DP = MultiplicativeTwoAdicWhirDomain;
pub type MP = MultiplicativeTwoAdicWhirMaskCode;
pub type T = AesGrindingTranscript<Transcript>;
pub type Transparent = WhirParameters<Base, Ext, Rs, Rs, BL, EL, IC, 16, 16, 64>;
pub type Scheme<const RW: usize> = WhirHidingPcs<
    Base,
    Ext,
    Rs,
    Rs,
    Rs,
    BL,
    EL,
    IC,
    16,
    16,
    4,
    RW,
    4,
    64,
    GoldilocksQuadraticWhirConstraintKernel,
    Digest,
    T,
>;
pub type Opening = WhirHidingOpening<Base, Ext, Digest>;
pub type PcsParams<'a> =
    WhirHidingPcsParameters<'a, Base, Ext, Rs, Rs, Rs, BL, EL, IC, 16, 16, 64, Digest>;

pub struct Parameters {
    pub transparent: Transparent,
    pub hiding: WhirHidingParameters,
    pub security: WhirHidingSoundnessParameters,
    pub domains:
        MultiplicativeTwoAdicWhirDomains<GoldilocksReedSolomonCode, GoldilocksReedSolomonCode>,
    pub masks: MultiplicativeTwoAdicWhirMaskCodes<GoldilocksReedSolomonCode>,
    pub transparent_target_bits: u32,
    pub final_log_dimension: u32,
}

impl Parameters {
    pub fn new(n: u32, blowup: u32) -> Result<Self> {
        let mut best = None;
        let mut best_size = f64::INFINITY;
        for final_n in [4 + n % 4, 8 + n % 4] {
            if n < final_n + 8 {
                continue;
            }
            for target in 105..=116 {
                let Ok((transparent, hiding, security)) =
                    Self::candidate(n, blowup, final_n, target)
                else {
                    continue;
                };
                if !security.report().meets_requested_bits() {
                    continue;
                }
                let size = hiding
                    .project_row_batched_source_proof_size::<Base, Ext>(16, 32, &[5; 14])?
                    .total_bytes();
                if size < best_size {
                    best_size = size;
                    best = Some((size, transparent, hiding, security, target, final_n));
                }
            }
        }
        let (_, transparent, hiding, security, transparent_target_bits, final_log_dimension) =
            best.ok_or("no 104-bit cap profile in bounded search")?;
        let domains = DP::prepare(&transparent, &hiding).map_err(|e| format!("domains: {e}"))?;
        let masks = MP::prepare::<Base, Ext, Rs>(&hiding).map_err(|e| format!("masks: {e}"))?;
        Ok(Self {
            transparent,
            hiding,
            security,
            domains,
            masks,
            transparent_target_bits,
            final_log_dimension,
        })
    }
    fn candidate(
        n: u32,
        blowup: u32,
        final_n: u32,
        target: u32,
    ) -> Result<(
        Transparent,
        WhirHidingParameters,
        WhirHidingSoundnessParameters,
    )> {
        if n < final_n + 8 {
            return Err("prototype dimension needs at least one code switch".into());
        }
        let geometry = StirGeometry::new::<Base, 16>(n, blowup, final_n)
            .map_err(|e| format!("geometry: {e}"))?;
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
        let (transparent, security) = Transparent::new_scheduled_with_soundness(
            b"monad/canopy/padded-five-limb/aes256/v1",
            n,
            blowup,
            final_n,
            WhirSoundnessRequest::conditional_full_rate(target, 625).with_grinding(24, 26),
            Base::from(7),
            &shifts,
            BL::default(),
            EL::default(),
            IC::default(),
            IC::default(),
        )
        .map_err(|e| format!("transparent soundness: {e}"))?;
        let (hiding, security) = WhirHidingParameters::derive_with_soundness(
            &transparent,
            &security,
            WhirHidingSoundnessRequest::new(104, 4, 12, 1)?,
        )
        .map_err(|e| format!("hiding soundness: {e}"))?;
        Ok((transparent, hiding, security))
    }
    pub fn pcs(&self) -> Result<PcsParams<'_>> {
        Ok(PcsParams::new(
            &self.transparent,
            &self.hiding,
            &self.domains,
            &self.masks,
        )?)
    }
    pub fn opening(&self) -> Result<Opening> {
        Ok(Opening::new(&self.transparent, &self.hiding, 70)?)
    }
    pub fn prover<const RW: usize>(&self) -> Result<WhirHidingProverWorkspace<Base, Ext, Digest>> {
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
            16,
            16,
            4,
            RW,
            4,
            64,
        >(
            &self.transparent,
            &self.hiding,
            &self.domains,
            &self.masks,
            125,
            1,
            &mut OsEntropy,
        )?)
    }
    pub fn verifier<const RW: usize>(&self) -> Result<WhirHidingVerifierWorkspace<Ext, Digest>> {
        let mut w =
            WhirHidingVerifierWorkspace::new::<Base, Rs, Rs, BL, EL, IC, 16, 16, 4, RW, 4, 64>(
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
    fn fill_bytes(&mut self, output: &mut [u8]) -> std::result::Result<(), Self::Error> {
        getrandom::fill(output).map_err(|_| hypercat::Error::BackendFailure)
    }
}
impl CryptographicRandomSource for OsEntropy {}
