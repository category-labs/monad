//! Selected wrapper proof profile; the default remains the archived v1 profile.

#[cfg(feature = "small-wrapper-v2")]
#[path = "prover_parameters_v2.rs"]
mod repaired;
#[cfg(feature = "small-wrapper-v2")]
pub use repaired::*;

#[cfg(not(feature = "small-wrapper-v2"))]
mod legacy {

    use crate::Result;
    use hypercat::{
        Blake3MerkleCompression, CryptographicRandomSource, Goldilocks,
        GoldilocksBlake3LeafCompression, GoldilocksQuadratic,
        GoldilocksQuadraticBlake3LeafCompression, GoldilocksQuadraticMulPermKernel,
        GoldilocksQuadraticWhirConstraintKernel, GoldilocksReedSolomonCode,
        GoldilocksReedSolomonKernel, MlPlonkCircuit, MulPermIndex, MulPermVerifierIndex,
        MultiplicativeTwoAdicWhirDomain, MultiplicativeTwoAdicWhirDomains,
        MultiplicativeTwoAdicWhirMaskCode, MultiplicativeTwoAdicWhirMaskCodes, SoundnessError,
        WhirHidingOpening, WhirHidingParameters, WhirHidingPcs, WhirHidingPcsParameters,
        WhirHidingProverWorkspace, WhirHidingSoundnessParameters, WhirHidingSoundnessRequest,
        WhirHidingVerifierWorkspace, WhirParameters, WhirSoundnessParameters, WhirSoundnessRequest,
        ZkHyperPlonk, ZkHyperPlonkProof, ZkHyperPlonkProverWorkspace, ZkHyperPlonkSoundnessReport,
        ZkHyperPlonkVerifierWorkspace,
    };
    use serde_json::{Value, json};

    #[cfg(feature = "aes-grinding")]
    pub type Transcript = hypercat::AesGrindingTranscript<hypercat::Transcript>;
    #[cfg(not(feature = "aes-grinding"))]
    pub type Transcript = hypercat::Transcript;

    /// Domain of the archived Phase 3 control, retained for the shape sweep.
    pub const PROFILE_DOMAIN: &[u8] = b"monad/zisk-wrapper/phase3/conditional-full-rate-v1";
    #[cfg(not(feature = "latency-size-experiment"))]
    mod profile {
        pub const NAME: &str = "monad-zisk-conditional-full-rate-direct-selectors-v1";
        pub const DOMAIN: &[u8] = b"monad/zisk-wrapper/compression/conditional-full-rate-v1";
        pub const MASK_LOG_BLOWUP: u32 = 11;
        pub const FOLD_GRINDING_BITS: u32 = 16;
        pub const QUERY_GRINDING_BITS: u32 = 20;
        pub const MAXIMUM_CLAIMS: usize = 10;
        pub const ROUND_QUERIES: [usize; 3] = [28, 15, 13];
        pub const FINAL_QUERIES: usize = 18;
        pub const MASK_QUERIES: usize = 8;
    }

    #[cfg(all(
        feature = "latency-size-experiment",
        not(feature = "grinding-margin-experiment")
    ))]
    mod profile {
        pub const NAME: &str = "monad-zisk-conditional-full-rate-direct-selectors-latency-v1";
        pub const DOMAIN: &[u8] = b"monad/zisk-wrapper/direct-selectors/latency-v1";
        pub const MASK_LOG_BLOWUP: u32 = 12;
        pub const FOLD_GRINDING_BITS: u32 = 20;
        pub const QUERY_GRINDING_BITS: u32 = 21;
        pub const MAXIMUM_CLAIMS: usize = 5;
        pub const ROUND_QUERIES: [usize; 3] = [28, 14, 11];
        pub const FINAL_QUERIES: usize = 12;
        pub const MASK_QUERIES: usize = 7;
    }

    #[cfg(feature = "grinding-margin-experiment")]
    mod profile {
        #[cfg(not(feature = "aes-grinding"))]
        pub const NAME: &str =
            "monad-zisk-conditional-full-rate-direct-selectors-grinding-margin-v1";
        #[cfg(not(feature = "aes-grinding"))]
        pub const DOMAIN: &[u8] = b"monad/zisk-wrapper/direct-selectors/grinding-margin-v1";
        #[cfg(feature = "aes-grinding")]
        pub const NAME: &str = "monad-zisk-conditional-full-rate-direct-selectors-aes256-v1";
        #[cfg(feature = "aes-grinding")]
        pub const DOMAIN: &[u8] = b"monad/zisk-wrapper/direct-selectors/aes256-v1";
        pub const MASK_LOG_BLOWUP: u32 = 12;
        pub const FOLD_GRINDING_BITS: u32 = 24;
        pub const QUERY_GRINDING_BITS: u32 = 26;
        pub const MAXIMUM_CLAIMS: usize = 5;
        pub const ROUND_QUERIES: [usize; 3] = [26, 13, 9];
        pub const FINAL_QUERIES: usize = 7;
        pub const MASK_QUERIES: usize = 7;
    }

    pub use profile::NAME as COMPRESSION_PROFILE;
    use profile::{
        DOMAIN as COMPRESSION_PROFILE_DOMAIN, FINAL_QUERIES, FOLD_GRINDING_BITS, MASK_LOG_BLOWUP,
        MASK_QUERIES, MAXIMUM_CLAIMS, QUERY_GRINDING_BITS, ROUND_QUERIES,
    };
    pub const LOG_ROWS: u32 = 24;
    pub const WITNESS_COLUMNS: usize = 3;
    pub const FIXED_COLUMNS: usize = 5;
    pub const POLYNOMIAL_COUNT: usize = WITNESS_COLUMNS;
    /// Bound retained selector graph complexity during key construction.
    pub const MAX_SELECTOR_SLOTS: usize = 1 << 22;
    const GATE_DEGREE: usize = 3;
    const LOG_BLOWUP: u32 = 3;
    const FINAL_LOG_DIMENSION: u32 = 8;
    const LEAF_GROUP: usize = 16;
    const FOLD_ARITY: usize = 16;
    const FRESH_MAIN_LEAF_GROUP: usize = 4;
    const REDUCTION_MASK_WIDTH: usize = 32;
    const FOLD_MASK_WIDTH: usize = 4;
    const INPUT_BATCH: usize = 64;
    const TRANSPARENT_BITS: u32 = 101;
    const TARGET_BITS: u32 = 100;
    const AUTHENTICATION_BITS: f64 = 128.0;
    const INITIAL_SHIFT: u64 = 7;
    const NEXT_SHIFTS: [u64; 3] = [2, 3, 4];

    pub type Base = Goldilocks;
    pub type Extension = GoldilocksQuadratic;
    type Rs = GoldilocksReedSolomonKernel;
    type BaseLeaf = GoldilocksBlake3LeafCompression;
    type ExtensionLeaf = GoldilocksQuadraticBlake3LeafCompression;
    type Internal = Blake3MerkleCompression;
    pub type Digest = [u8; 32];
    type DomainPolicy = MultiplicativeTwoAdicWhirDomain;
    type MaskCodePolicy = MultiplicativeTwoAdicWhirMaskCode;

    pub type TransparentParameters = WhirParameters<
        Base,
        Extension,
        Rs,
        Rs,
        BaseLeaf,
        ExtensionLeaf,
        Internal,
        LEAF_GROUP,
        FOLD_ARITY,
        INPUT_BATCH,
    >;
    pub type Scheme = WhirHidingPcs<
        Base,
        Extension,
        Rs,
        Rs,
        Rs,
        BaseLeaf,
        ExtensionLeaf,
        Internal,
        LEAF_GROUP,
        FOLD_ARITY,
        FRESH_MAIN_LEAF_GROUP,
        REDUCTION_MASK_WIDTH,
        FOLD_MASK_WIDTH,
        INPUT_BATCH,
        GoldilocksQuadraticWhirConstraintKernel,
        Digest,
        Transcript,
    >;
    pub type Snark = ZkHyperPlonk<Scheme, Base, Transcript, GoldilocksQuadraticMulPermKernel>;
    pub type Proof = ZkHyperPlonkProof<Scheme, Base, Transcript>;
    pub type Opening = WhirHidingOpening<Base, Extension, Digest>;
    pub type ProverWorkspace = ZkHyperPlonkProverWorkspace<Scheme, Base, Transcript>;
    pub type VerifierWorkspace = ZkHyperPlonkVerifierWorkspace<Scheme, Base, Transcript>;
    pub type PcsProverWorkspace = WhirHidingProverWorkspace<Base, Extension, Digest>;
    pub type PcsVerifierWorkspace = WhirHidingVerifierWorkspace<Extension, Digest>;
    pub type PcsParameters<'a> = WhirHidingPcsParameters<
        'a,
        Base,
        Extension,
        Rs,
        Rs,
        Rs,
        BaseLeaf,
        ExtensionLeaf,
        Internal,
        LEAF_GROUP,
        FOLD_ARITY,
        INPUT_BATCH,
        Digest,
    >;

    type Domains =
        MultiplicativeTwoAdicWhirDomains<GoldilocksReedSolomonCode, GoldilocksReedSolomonCode>;
    type MaskCodes = MultiplicativeTwoAdicWhirMaskCodes<GoldilocksReedSolomonCode>;

    pub struct Parameters {
        pub transparent: TransparentParameters,
        pub hiding: WhirHidingParameters,
        transparent_soundness: WhirSoundnessParameters,
        hiding_soundness: WhirHidingSoundnessParameters,
        private_mask_elements: usize,
    }

    pub struct PreparedParameters {
        domains: Domains,
        mask_codes: MaskCodes,
    }

    impl Parameters {
        /// Derives the pinned PCS geometry without allocating a MulPerm prover index.
        pub fn for_circuit(circuit: &MlPlonkCircuit<Base>) -> Result<Self> {
            if circuit.row_count() != 1 << LOG_ROWS
                || circuit.witness_column_count() != WITNESS_COLUMNS
                || circuit.fixed_column_count() != FIXED_COLUMNS
                || circuit.instance_column_count() != 1
                || circuit.gate_program().degree() != GATE_DEGREE
                || circuit.committed_witness_columns() != [0, 1, 2]
                || circuit.committed_fixed_columns() != [0, 1, 2, 3, 4]
                || circuit.copy_permutation().witness_columns() != [0, 1, 2]
            {
                return Err("unexpected Goldilocks comparison circuit geometry".into());
            }
            Self::derive(private_mask_elements())
        }

        fn derive(private_mask_elements: usize) -> Result<Self> {
            let initial_shift = Base::from(INITIAL_SHIFT);
            let next_shifts = NEXT_SHIFTS.map(Base::from);
            let request =
                WhirSoundnessRequest::conditional_full_rate(TRANSPARENT_BITS, MAXIMUM_CLAIMS)
                    .with_grinding(FOLD_GRINDING_BITS, QUERY_GRINDING_BITS);
            let (transparent, transparent_soundness) =
                TransparentParameters::new_scheduled_with_soundness(
                    COMPRESSION_PROFILE_DOMAIN,
                    LOG_ROWS,
                    LOG_BLOWUP,
                    FINAL_LOG_DIMENSION,
                    request,
                    initial_shift,
                    &next_shifts,
                    BaseLeaf::default(),
                    ExtensionLeaf::default(),
                    Internal::default(),
                    Internal::default(),
                )?;
            let request =
                WhirHidingSoundnessRequest::new(TARGET_BITS, FOLD_MASK_WIDTH, MASK_LOG_BLOWUP, 1)?
                    .with_private_linear_mask_capacity(private_mask_elements, LOG_ROWS as usize)?
                    .with_fresh_main_leaf_group_size(FRESH_MAIN_LEAF_GROUP)?;
            let (hiding, hiding_soundness) = WhirHidingParameters::derive_with_soundness(
                &transparent,
                &transparent_soundness,
                request,
            )?;
            let rounds: Vec<_> = transparent_soundness
                .rounds()
                .iter()
                .map(|round| round.query_count())
                .collect();
            if rounds != ROUND_QUERIES
                || transparent_soundness.query_count() != FINAL_QUERIES
                || hiding_soundness.report().mask_query_count() != MASK_QUERIES
                || hiding_soundness.report().mask_query_grinding_bits() != QUERY_GRINDING_BITS
                || !hiding_soundness.report().meets_requested_bits()
            {
                return Err("comparison profile query schedule or soundness changed".into());
            }
            Ok(Self {
                transparent,
                hiding,
                transparent_soundness,
                hiding_soundness,
                private_mask_elements,
            })
        }

        pub fn prepare(&self) -> Result<PreparedParameters> {
            Ok(PreparedParameters {
                domains: DomainPolicy::prepare(&self.transparent, &self.hiding)
                    .map_err(|error| format!("prepare Goldilocks WHIR domains: {error}"))?,
                mask_codes: MaskCodePolicy::prepare::<Base, Extension, Rs>(&self.hiding)
                    .map_err(|error| format!("prepare Goldilocks WHIR mask codes: {error}"))?,
            })
        }

        pub fn pcs<'a>(&'a self, prepared: &'a PreparedParameters) -> Result<PcsParameters<'a>> {
            Ok(PcsParameters::new(
                &self.transparent,
                &self.hiding,
                &prepared.domains,
                &prepared.mask_codes,
            )?)
        }

        pub fn opening(&self) -> Result<Opening> {
            Ok(Opening::new(
                &self.transparent,
                &self.hiding,
                POLYNOMIAL_COUNT,
            )?)
        }

        pub fn verifier_workspace(&self) -> Result<PcsVerifierWorkspace> {
            let mut workspace = PcsVerifierWorkspace::new::<
                Base,
                Rs,
                Rs,
                BaseLeaf,
                ExtensionLeaf,
                Internal,
                LEAF_GROUP,
                FOLD_ARITY,
                FRESH_MAIN_LEAF_GROUP,
                REDUCTION_MASK_WIDTH,
                FOLD_MASK_WIDTH,
                INPUT_BATCH,
            >(&self.transparent, &self.hiding)?;
            workspace.prepare_compact_openings(&self.hiding)?;
            Ok(workspace)
        }

        /// Checks the shape-only reservation against the actual compiled MulPerm
        /// index and evaluates the complete Hypercat ledger before proving.
        pub fn calibrate(
            &self,
            circuit: &MlPlonkCircuit<Base>,
            mulperm: &MulPermIndex<Base>,
        ) -> Result<Value> {
            if self.private_mask_elements
                != ProverWorkspace::required_private_mask_elements(circuit, mulperm)?
            {
                return Err(
                    "actual MulPerm mask capacity differs from the comparison profile".into(),
                );
            }
            let report = ZkHyperPlonkSoundnessReport::new::<Base, Extension>(
                circuit,
                mulperm,
                self.hiding_soundness.report(),
                self.transparent_soundness.report().claim_batching_error(),
                AUTHENTICATION_BITS,
            )?;
            self.check_ledger(&report)
        }

        /// Recomputes the complete ledger from the public index without prover
        /// bitplanes or other private workspace.
        pub fn calibrate_for_verifier(
            &self,
            circuit: &MlPlonkCircuit<Base>,
            mulperm: &MulPermVerifierIndex,
        ) -> Result<Value> {
            if self.private_mask_elements
                != ProverWorkspace::required_private_mask_elements_for_verifier(circuit, mulperm)?
            {
                return Err(
                    "public MulPerm mask capacity differs from the comparison profile".into(),
                );
            }
            let report = ZkHyperPlonkSoundnessReport::new_for_verifier::<Base, Extension>(
                circuit,
                mulperm,
                self.hiding_soundness.report(),
                self.transparent_soundness.report().claim_batching_error(),
                AUTHENTICATION_BITS,
            )?;
            self.check_ledger(&report)
        }

        fn check_ledger(&self, report: &ZkHyperPlonkSoundnessReport) -> Result<Value> {
            if !report.meets_requested_bits()
                || report.privacy_error().bits() < f64::from(TARGET_BITS)
            {
                return Err(
                    "complete soundness or privacy misses the 100-bit comparison target".into(),
                );
            }
            Ok(self.ledger(report))
        }

        fn ledger(&self, report: &ZkHyperPlonkSoundnessReport) -> Value {
            let hiding = self.hiding_soundness.report();
            let transparent = &self.transparent_soundness;
            let ledger = json!({
                "profile": COMPRESSION_PROFILE,
                "requested_soundness_bits": report.requested_bits(),
                "requested_privacy_bits": TARGET_BITS,
                "achieved_soundness_bits": report.achieved_bits(),
                "soundness_accounting_status": "legacy numeric estimate; scalar grinding coverage and native-ZK list-dependent errors are unverified",
                "scalar_fold_repair": "offline coordinate-only screen is incomplete: epsilon and mask-list terms block certification; no ticket schedule is enabled",
                "achieved_honest_verifier_privacy_bits": report.privacy_error().bits(),
                "privacy_accounting_status": "legacy estimate invalid for this handoff: reused private witness masks occur in public reduction coefficients; see PRIVATE_MASK_HANDOFF_LEAK.md",
                "privacy_claim_valid": false,
                "agreement_id": report.agreement_id(),
                "authentication_assumption": "aggregate BLAKE3 Merkle and selector-table binding error at most 2^-128",
                "privacy_model": "statistical honest-verifier zero knowledge under ideal primitives",
                "fiat_shamir": "uses the Fiat-Shamir transform; the ledger is for the interactive model",
                "schedule": {
                    "row_variables": LOG_ROWS,
                    "witness_columns": WITNESS_COLUMNS,
                    "fixed_columns": FIXED_COLUMNS,
                    "source_commitment_groups": [WITNESS_COLUMNS],
                    "selector_mode": "direct-v1",
                    "actual_claims": WITNESS_COLUMNS + 2,
                    "gate_degree": GATE_DEGREE,
                    "leaf_group_size": LEAF_GROUP,
                    "fold_arity": FOLD_ARITY,
                    "fresh_main_leaf_group_size": FRESH_MAIN_LEAF_GROUP,
                    "log_blowup": LOG_BLOWUP,
                    "final_log_dimension": FINAL_LOG_DIMENSION,
                    "mask_log_blowup": MASK_LOG_BLOWUP,
                    "private_mask_elements": self.private_mask_elements,
                    "maximum_claims": MAXIMUM_CLAIMS,
                    "initial_coset_shift": INITIAL_SHIFT,
                    "destination_coset_shifts": NEXT_SHIFTS,
                    "round_queries": transparent.rounds().iter().map(|round| round.query_count()).collect::<Vec<_>>(),
                    "final_queries": transparent.query_count(),
                    "mask_queries": hiding.mask_query_count(),
                    "fold_grinding_bits": transparent.fold_grinding_bits(),
                    "query_grinding_bits": transparent.query_grinding_bits(),
                    "mask_query_grinding_bits": hiding.mask_query_grinding_bits(),
                },
                "error_bound_bits": {
                    "first_sumcheck": error_bits(report.first_sumcheck_error()),
                    "second_sumcheck": error_bits(report.second_sumcheck_error()),
                    "permutation_identity": error_bits(report.permutation_identity_error()),
                    "group_batching": error_bits(report.group_batching_error()),
                    "gate_batching": error_bits(report.gate_batching_error()),
                    "outer_masked_sumcheck": error_bits(report.outer_masked_sumcheck_error()),
                    "outer_knowledge": error_bits(report.outer_knowledge_error()),
                    "private_linear_batching_in_pcs": error_bits(report.private_linear_batching_error()),
                    "pcs_knowledge": error_bits(report.pcs_knowledge_error()),
                    "retained_transparent": error_bits(hiding.retained_transparent_error()),
                    "randomized_main_oracle": error_bits(hiding.randomized_main_oracle_error()),
                    "mask_code": error_bits(hiding.mask_code_error()),
                    "pcs_masked_sumcheck": error_bits(hiding.masked_sumcheck_error()),
                    "code_switch_zero_evader": error_bits(hiding.code_switch_zero_evader_error()),
                    "code_switch_batching": error_bits(hiding.code_switch_batching_error()),
                    "base_case": error_bits(hiding.base_case_error()),
                    "knowledge_without_hash_binding": error_bits(report.protocol_knowledge_error()),
                    "authentication_binding": error_bits(report.authentication_binding_error()),
                    "pcs_privacy": error_bits(report.pcs_privacy_error()),
                    "shared_oracle_mask_simulator_abort": error_bits(report.oracle_mask_simulator_abort_error()),
                },
            });
            #[cfg(feature = "aes-grinding")]
            let ledger = {
                let mut ledger = ledger;
                ledger["fiat_shamir"] = json!(
                    "conditional query-budget coefficient; grinding is computational, not unconditional interactive error; complete compiler premises remain required"
                );
                ledger["grinding"] = json!({
                    "algorithm": "aes256-transcript-key-feedforward-v1",
                    "model": "classical ideal cipher and independently domain-separated ideal transcript outputs",
                    "nonce_encoding": "LE64(nonce) || 0^64; first g output bits zero",
                    "scope": "conditional transfer under inherited round-by-round/Fiat-Shamir compiler premises",
                    "query_bound": "Q*epsilon/(1-Q/2^128)*(1+Q*2^g_max/(4*2^128)) + 3*Q^2/(2*2^256); add inherited compiler/transcript failure terms",
                    "baseline_coefficient_bits": report.achieved_bits(),
                    "maximum_grinding_bits": FOLD_GRINDING_BITS.max(QUERY_GRINDING_BITS),
                });
                ledger
            };
            ledger
        }
    }

    impl PreparedParameters {
        pub fn prover_workspace<R>(
            &self,
            parameters: &Parameters,
            generation: u64,
            rng: &mut R,
        ) -> Result<PcsProverWorkspace>
        where
            R: CryptographicRandomSource<Error = hypercat::Error> + ?Sized,
        {
            Ok(PcsProverWorkspace::new::<
                Rs,
                Rs,
                Rs,
                BaseLeaf,
                ExtensionLeaf,
                Internal,
                DomainPolicy,
                MaskCodePolicy,
                _,
                LEAF_GROUP,
                FOLD_ARITY,
                FRESH_MAIN_LEAF_GROUP,
                REDUCTION_MASK_WIDTH,
                FOLD_MASK_WIDTH,
                INPUT_BATCH,
            >(
                &parameters.transparent,
                &parameters.hiding,
                &self.domains,
                &self.mask_codes,
                1,
                generation,
                rng,
            )
            .map_err(|error| format!("prepare Goldilocks WHIR prover workspace: {error}"))?)
        }
    }

    fn private_mask_elements() -> usize {
        // MulPerm pads three slots to four. Its balanced grouping minimizes
        // group count plus maximum group size, choosing the smaller count on ties.
        let variables =
            LOG_ROWS as usize + WITNESS_COLUMNS.next_power_of_two().trailing_zeros() as usize;
        let groups = [4, 8]
            .into_iter()
            .min_by_key(|&groups| groups + variables.div_ceil(groups))
            .unwrap();
        let group_variables = groups.trailing_zeros() as usize;
        let largest_group = variables.div_ceil(groups);
        let first_degree = (groups + 2).max(2 * GATE_DEGREE + 1);
        variables * (first_degree + 1)
            + (variables + group_variables) * (2 * largest_group + 2)
            + WITNESS_COLUMNS
    }

    fn error_bits(error: SoundnessError) -> Value {
        if error == SoundnessError::ZERO {
            json!("zero probability")
        } else {
            json!(error.bits())
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn pinned_geometry_reproduces_the_calibrated_pcs_schedule() {
            #[cfg(feature = "aes-grinding")]
            {
                assert_eq!(
                    <Transcript as hypercat::FiatShamirTranscript>::GRINDING_ALGORITHM,
                    hypercat::GrindingAlgorithm::Aes256
                );
                assert_eq!(
                    COMPRESSION_PROFILE,
                    "monad-zisk-conditional-full-rate-direct-selectors-aes256-v1"
                );
                assert_eq!((FOLD_GRINDING_BITS, QUERY_GRINDING_BITS), (24, 26));
            }
            #[cfg(not(feature = "aes-grinding"))]
            assert_eq!(
                <Transcript as hypercat::FiatShamirTranscript>::GRINDING_ALGORITHM,
                hypercat::GrindingAlgorithm::Blake3
            );
            assert_eq!(private_mask_elements(), 659);
            assert_eq!(
                <Scheme as hypercat::Pcs<Transcript>>::MAX_GROUP_SIZE,
                FIXED_COLUMNS
            );
            let parameters = Parameters::derive(private_mask_elements()).unwrap();
            assert!(parameters.hiding_soundness.report().achieved_bits() >= 100.0);
            assert_eq!(
                parameters
                    .hiding
                    .configuration()
                    .reduction_mask_coefficients(),
                28
            );
            assert_eq!(parameters.hiding.oracles().len(), 4);
            assert!(parameters.opening().is_ok());
            assert!(parameters.verifier_workspace().is_ok());
        }
    }
}
#[cfg(not(feature = "small-wrapper-v2"))]
pub use legacy::*;
