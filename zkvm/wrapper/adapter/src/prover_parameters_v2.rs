//! Explicit geometry for the repaired, indexed small-wrapper candidate.
//!
//! These parameters do not use the legacy automatic security calculator.
//! The companion conditional event ledger states the mathematical and ideal
//! primitive assumptions; successful shape checks are not a security certificate.

use crate::Result;
use hypercat::{
    CryptographicRandomSource, Field, Goldilocks, GoldilocksQuadratic,
    GoldilocksQuadraticMulPermKernel, GoldilocksQuadraticWhirConstraintKernel,
    GoldilocksReedSolomonCode, GoldilocksReedSolomonKernel, IndexedBlake3Compression,
    MlPlonkCircuit, MulPermIndex, MulPermVerifierIndex, MultiplicativeTwoAdicWhirDomain,
    MultiplicativeTwoAdicWhirDomains, MultiplicativeTwoAdicWhirMaskCode,
    MultiplicativeTwoAdicWhirMaskCodes, WhirHidingConfiguration, WhirHidingOpening,
    WhirHidingParameters, WhirHidingPcs, WhirHidingPcsParameters, WhirHidingProverWorkspace,
    WhirHidingVerifierWorkspace, WhirParameters, WhirRoundParameters, ZkHyperPlonk,
    ZkHyperPlonkProof, ZkHyperPlonkProverWorkspace, ZkHyperPlonkVerifierWorkspace,
};
use serde_json::{Value, json};

pub type Transcript = hypercat::AesGrindingTranscript<hypercat::Transcript>;
pub const COMPRESSION_PROFILE: &str = "monad-zisk-small-wrapper-indexed-v2-uniform30";
pub const PROFILE_DOMAIN: &[u8] = b"monad/zisk-wrapper/small-wrapper/indexed-v2/uniform30";
pub const LOG_ROWS: u32 = 24;
pub const WITNESS_COLUMNS: usize = 3;
pub const FIXED_COLUMNS: usize = 5;
pub const POLYNOMIAL_COUNT: usize = WITNESS_COLUMNS;
pub const MAX_SELECTOR_SLOTS: usize = 1 << 22;
const GATE_DEGREE: usize = 3;
const LOG_BLOWUP: u32 = 3;
const FINAL_LOG_DIMENSION: u32 = 8;
const LEAF_GROUP: usize = 16;
const FOLD_ARITY: usize = 16;
const FRESH_MAIN_LEAF_GROUP: usize = 1;
const REDUCTION_MASK_WIDTH: usize = 4;
const FOLD_MASK_WIDTH: usize = 4;
const INPUT_BATCH: usize = 64;
const PRIVATE_MASK_ELEMENTS: usize = 659;
const STATIC_ELEMENTS: usize = 724;
const MASK_LOG_ROWS: u32 = 16;
const MASK_QUERIES: usize = 20;
const PREFIX_BITS: u32 = 30;
const QUERY_BITS: u32 = 30;
const ROUND_QUERIES: [usize; 3] = [27, 13, 9];
const FINAL_QUERIES: usize = 8;
const MAIN_DEGREES: [usize; 4] = [1_048_605, 65_551, 4_107, 266];
const MAIN_LOG_ROWS: [u32; 4] = [23, 22, 21, 20];
const MAIN_SEEDS: [usize; 4] = [29, 15, 11, 10];
const MAIN_QUERIES: [usize; 4] = [27, 13, 9, 8];
const MASK_MESSAGES: [usize; 4] = [181, 31, 17, 13];
const MASK_LANES: [usize; 4] = [4, 1, 1, 1];
const OUTER_TICKETS: usize = 28;
const PCS_TICKETS: usize = 29;
const COSET_ROOTS: [u64; 4] = [7, 2, 3, 4];
const GOLDILOCKS_MODULUS: u64 = 0xffff_ffff_0000_0001;
const CONDITIONAL_LEDGER: &str = include_str!("../../results/small-wrapper-masks/ledger.json");

pub type Base = Goldilocks;
pub type Extension = GoldilocksQuadratic;
type Rs = GoldilocksReedSolomonKernel;
type BaseLeaf = IndexedBlake3Compression;
type ExtensionLeaf = IndexedBlake3Compression;
type Internal = IndexedBlake3Compression;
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
}

pub struct PreparedParameters {
    domains: Domains,
    mask_codes: MaskCodes,
}

impl Parameters {
    /// Checks the pinned relation and derives only its small parameter records.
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
            return Err("unexpected circuit geometry for the repaired wrapper profile".into());
        }
        Self::derive()
    }

    fn derive() -> Result<Self> {
        let shifts = powered_cosets()?;
        let rounds =
            ROUND_QUERIES.map(|queries| WhirRoundParameters::new(2, queries, 0, QUERY_BITS));
        let rounds = [rounds[0]?, rounds[1]?, rounds[2]?];
        let transparent = TransparentParameters::new_scheduled(
            PROFILE_DOMAIN,
            LOG_ROWS,
            LOG_BLOWUP,
            FINAL_LOG_DIMENSION,
            2,
            0,
            &rounds,
            FINAL_QUERIES,
            QUERY_BITS,
            shifts[0],
            &shifts[1..],
            BaseLeaf::default(),
            ExtensionLeaf::default(),
            Internal::default(),
            Internal::default(),
        )?;
        // Packed codes derive their inverse rates from the common 2^16 rows.
        // The positive legacy inverse-rate knob is ignored for these codes.
        let configuration = WhirHidingConfiguration::new_uncalibrated(4, 1, MASK_QUERIES, 1)?
            .with_packed_static_masks(PRIVATE_MASK_ELEMENTS, REDUCTION_MASK_WIDTH, MASK_LOG_ROWS)?
            .with_four_coin_private_batching()
            .with_prefix_grinding(PREFIX_BITS)?
            .with_indexed_merkle();
        let hiding = WhirHidingParameters::derive_uncalibrated(&transparent, configuration)?;
        let parameters = Self {
            transparent,
            hiding,
        };
        parameters.check_geometry()?;
        Ok(parameters)
    }

    fn check_geometry(&self) -> Result<()> {
        let configuration = self.hiding.configuration();
        if private_mask_elements() != PRIVATE_MASK_ELEMENTS
            || OUTER_TICKETS
                != LOG_ROWS as usize
                    + WITNESS_COLUMNS.next_power_of_two().trailing_zeros() as usize
                    + 2
            || !configuration.uses_indexed_merkle()
            || configuration.prefix_grinding_bits() != PREFIX_BITS
            || configuration.fresh_main_leaf_group_size() != FRESH_MAIN_LEAF_GROUP
            || configuration.mask_query_count() != MASK_QUERIES
            || configuration.openings_per_commitment() != 1
            || self.hiding.oracles().len() != 4
            || self.hiding.rounds().len() != 3
            || self.hiding.mask_groups().len() != 8
            || self.hiding.final_message_coefficients() != 256
            || self.hiding.final_randomness_coefficients() != 10
        {
            return Err("repaired wrapper configuration differs from its registration".into());
        }
        for (i, oracle) in self.hiding.oracles().iter().enumerate() {
            if oracle.folding_width() != FOLD_ARITY
                || oracle.codeword_rows() != 1 << MAIN_LOG_ROWS[i]
                || oracle.occupied_rows() != MAIN_DEGREES[i]
                || oracle.randomness_rows() != MAIN_SEEDS[i]
                || oracle.aggregate_query_budget() != MAIN_QUERIES[i]
            {
                return Err(
                    format!("repaired main oracle {i} differs from its registration").into(),
                );
            }
        }
        for (i, group_index) in [0, 2, 4, 6].into_iter().enumerate() {
            let group = self.hiding.mask_groups()[group_index];
            if group.width() != MASK_LANES[i]
                || group.storage_width() != MASK_LANES[i]
                || group.code().message_coefficients() != MASK_MESSAGES[i]
                || group.code().randomness_coefficients() != MASK_QUERIES + 2
                || group.code().codeword_length() != 1 << MASK_LOG_ROWS
            {
                return Err(format!(
                    "repaired mask group {group_index} differs from its registration"
                )
                .into());
            }
        }
        if self.hiding.reduction_mask().message_coefficients() * REDUCTION_MASK_WIDTH
            != STATIC_ELEMENTS
            || self
                .hiding
                .fixed_proof_size::<Extension>(32)?
                .grinding_nonces
                != PCS_TICKETS * 8
        {
            return Err("repaired static packing or ticket inventory changed".into());
        }
        for round in self.hiding.rounds() {
            if round.ood_pad_coefficients() != 2 {
                return Err("repaired code switch requires a two-point OOD block".into());
            }
        }
        Ok(())
    }

    pub fn prepare(&self) -> Result<PreparedParameters> {
        Ok(PreparedParameters {
            domains: DomainPolicy::prepare(&self.transparent, &self.hiding)
                .map_err(|error| format!("prepare repaired Goldilocks domains: {error}"))?,
            mask_codes: MaskCodePolicy::prepare::<Base, Extension, Rs>(&self.hiding)
                .map_err(|error| format!("prepare repaired Goldilocks mask codes: {error}"))?,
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

    /// Retains the driver's interface, but checks geometry rather than issuing
    /// a legacy-calculator security certificate.
    pub fn calibrate(
        &self,
        circuit: &MlPlonkCircuit<Base>,
        mulperm: &MulPermIndex<Base>,
    ) -> Result<Value> {
        if ProverWorkspace::required_private_mask_elements(circuit, mulperm)?
            != PRIVATE_MASK_ELEMENTS
        {
            return Err(
                "compiled outer private pool differs from the repaired registration".into(),
            );
        }
        self.ledger()
    }

    pub fn calibrate_for_verifier(
        &self,
        circuit: &MlPlonkCircuit<Base>,
        mulperm: &MulPermVerifierIndex,
    ) -> Result<Value> {
        if ProverWorkspace::required_private_mask_elements_for_verifier(circuit, mulperm)?
            != PRIVATE_MASK_ELEMENTS
        {
            return Err("public outer private pool differs from the repaired registration".into());
        }
        self.ledger()
    }

    fn ledger(&self) -> Result<Value> {
        self.check_geometry()?;
        let conditional: Value = serde_json::from_str(CONDITIONAL_LEDGER)?;
        if conditional["main_queries"] != json!(MAIN_QUERIES)
            || conditional["main_degrees"] != json!(MAIN_DEGREES)
            || conditional["ticket_bits"] != PREFIX_BITS
            || conditional["nonce_count"] != OUTER_TICKETS + PCS_TICKETS
            || conditional["mask"]["queries"] != MASK_QUERIES
            || conditional["mask"]["log_rows"] != MASK_LOG_ROWS
        {
            return Err("conditional event ledger differs from the executable profile".into());
        }
        let fixed = self.hiding.fixed_proof_size::<Extension>(32)?;
        Ok(json!({
            "profile": COMPRESSION_PROFILE,
            "security_status": "experimental explicit geometry; conditional theorem assumptions remain required",
            "certification": false,
            "legacy_calculator_used": false,
            "privacy_model": "classical programmable addressed-Merkle random oracle with an online field simulator and a secure randomness expander",
            "soundness_model": "accepted main-code capacity/list and affine-MCA hypotheses; Johnson mask bounds; classical transcript ROM and AES-256 ideal cipher",
            "conditional_query_coefficient_bits": conditional["event_union_coefficient_bits"],
            "query_budget": conditional["target_query_budget"],
            "schedule": {
                "row_variables": LOG_ROWS,
                "witness_columns": WITNESS_COLUMNS,
                "fixed_columns": FIXED_COLUMNS,
                "source_commitment_groups": [WITNESS_COLUMNS],
                "selector_mode": "direct-v1",
                "actual_claims": 5,
                "private_mask_elements": PRIVATE_MASK_ELEMENTS,
                "static_message_elements": STATIC_ELEMENTS,
                "main_queries": MAIN_QUERIES,
                "main_degrees": MAIN_DEGREES,
                "main_seed_coefficients": MAIN_SEEDS,
                "main_log_rows": MAIN_LOG_ROWS,
                "mask_message_coefficients": MASK_MESSAGES,
                "mask_lanes": MASK_LANES,
                "mask_log_rows": MASK_LOG_ROWS,
                "mask_queries": MASK_QUERIES,
                "mask_seed_coefficients": MASK_QUERIES + 2,
                "fresh_main_leaf_group_size": FRESH_MAIN_LEAF_GROUP,
                "fold_arity": FOLD_ARITY,
                "leaf_group_size": LEAF_GROUP,
                "coset_roots": COSET_ROOTS,
                "coset_power": 64,
                "prefix_grinding_bits": PREFIX_BITS,
                "query_grinding_bits": QUERY_BITS,
                "outer_tickets": OUTER_TICKETS,
                "pcs_tickets": PCS_TICKETS,
                "total_tickets": OUTER_TICKETS + PCS_TICKETS,
                "instance_nonce_bytes": 32,
            },
            "fixed_pcs_bytes": fixed.total_bytes(),
            "conditional_event_ledger": conditional,
        }))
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
        .map_err(|error| format!("prepare repaired Goldilocks prover workspace: {error}"))?)
    }
}

fn powered_cosets() -> Result<[Base; 4]> {
    let shifts = COSET_ROOTS.map(|root| Base::from(root).pow(&[64]));
    for shift in shifts {
        if shift.is_zero() || shift.pow(&[(GOLDILOCKS_MODULUS - 1) / 64]) != Base::ONE {
            return Err("main coset shift is not a nonzero Goldilocks 64th power".into());
        }
    }
    // new_scheduled additionally checks disjointness from every natural fold.
    Ok(shifts)
}

fn private_mask_elements() -> usize {
    let variables =
        LOG_ROWS as usize + WITNESS_COLUMNS.next_power_of_two().trailing_zeros() as usize;
    let groups = [4_usize, 8]
        .into_iter()
        .min_by_key(|&groups| groups + variables.div_ceil(groups))
        .unwrap();
    let first_degree = (groups + 2).max(2 * GATE_DEGREE + 1);
    variables * (first_degree + 1)
        + (variables + groups.trailing_zeros() as usize) * (2 * variables.div_ceil(groups) + 2)
        + WITNESS_COLUMNS
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pinned_full_geometry_matches_the_repaired_registration() {
        let parameters = Parameters::derive().unwrap();
        parameters.check_geometry().unwrap();
        assert_eq!(private_mask_elements(), 659);
        assert_eq!(parameters.hiding.mask_groups()[0].width(), 4);
        assert_eq!(
            parameters.hiding.mask_groups()[0]
                .code()
                .message_coefficients()
                * 4,
            724
        );
        assert_eq!(
            parameters.hiding.rounds()[0]
                .switch_mask()
                .message_coefficients(),
            31
        );
        assert_eq!(
            parameters
                .hiding
                .fixed_proof_size::<Extension>(32)
                .unwrap()
                .grinding_nonces
                / 8
                + OUTER_TICKETS,
            57
        );
        let opening = parameters.opening().unwrap();
        assert_eq!(opening.proof_size_breakdown().fixed_bytes(), 20_856);
        // Both codecs write the same count/tag framing. Compact encoding also
        // needs query-derived omission offsets, absent from an unpopulated proof.
        assert_eq!(opening.canonical_encoded_size(), 20_856 + 331);
        assert!(opening.compact_encoded_size().is_err());
        assert!(opening.uses_indexed_merkle());
        assert_eq!(opening.prefix_grinding_bits(), 30);
        assert_eq!(
            opening
                .sumchecks()
                .iter()
                .map(|sc| sc.prefix_grinding_nonces().len())
                .sum::<usize>(),
            21
        );
        let actual_pcs_tickets = opening
            .sumchecks()
            .iter()
            .map(|sc| {
                sc.prefix_grinding_nonces().len() + usize::from(sc.fold_grinding_nonce().is_some())
            })
            .sum::<usize>()
            + opening
                .rounds()
                .iter()
                .map(|round| {
                    usize::from(round.query_grinding_nonce().is_some())
                        + usize::from(round.constraint_grinding_nonce().is_some())
                })
                .sum::<usize>()
            + usize::from(opening.base_case().query_grinding_nonce().is_some())
            + usize::from(opening.base_case().gamma_grinding_nonce().is_some());
        assert_eq!(actual_pcs_tickets, PCS_TICKETS);
        assert!(parameters.verifier_workspace().is_ok());
        let ledger = parameters.ledger().unwrap();
        assert_eq!(ledger["certification"], false);
        assert_eq!(ledger["legacy_calculator_used"], false);
        assert_eq!(ledger["schedule"]["total_tickets"], 57);
        eprintln!(
            "{}",
            json!({
                "profile": COMPRESSION_PROFILE,
                "actual_pcs_ticket_slots": actual_pcs_tickets,
                "schedule": ledger["schedule"],
                "fixed_pcs_bytes": ledger["fixed_pcs_bytes"],
                "conditional_query_coefficient_bits": ledger["conditional_query_coefficient_bits"],
                "certification": false,
            })
        );
    }
}
