//! Exact byte ledgers for the pinned Plonky2 proof codecs.
//!
//! These totals include the serialized public inputs. They exclude application
//! envelopes, statements sent separately, and externally registered verifier data.
//! Measurement runs outside the timed prover/verifier operations. The component
//! writers and category boundaries match the pinned `size_probe` example.

use anyhow::{Result, anyhow, ensure};
use plonky2::{
    field::extension::Extendable,
    fri::proof::{FriInitialTreeProof, FriQueryStep},
    hash::merkle_tree::MerkleCap,
    plonk::{
        circuit_data::CommonCircuitData,
        config::{GenericConfig, Hasher},
        plonk_common::salt_size,
        proof::{CompressedProofWithPublicInputs, OpeningSet, ProofWithPublicInputs},
    },
    util::serialization::{IoResult, Write},
};
use serde::Serialize;

use crate::{D, F};

type E = <F as Extendable<D>>::Extension;

/// One reusable serialization buffer; no proof or witness is cloned.
#[derive(Default)]
struct Meter(Vec<u8>);

impl Meter {
    fn bytes(&mut self, write: impl FnOnce(&mut Vec<u8>) -> IoResult<()>) -> Result<usize> {
        self.0.clear();
        write(&mut self.0).map_err(|error| anyhow!("component serialization: {error:?}"))?;
        Ok(self.0.len())
    }
}

/// Disjoint categories. Authentication excludes path-length bytes (framing).
#[derive(Debug, Clone, Default, Serialize)]
pub struct ByteBreakdown {
    pub commitment_caps: usize,
    pub opening_values: usize,
    pub fri_commitment_caps: usize,
    pub fri_initial_values: usize,
    pub fri_initial_authentication: usize,
    pub fri_fold_values: usize,
    pub fri_fold_authentication: usize,
    pub terminal_polynomial: usize,
    pub pow_witness: usize,
    pub public_inputs: usize,
    pub framing: usize,
    pub total: usize,
}

impl ByteBreakdown {
    fn sum(&self) -> Result<usize> {
        checked_sum(&[
            self.commitment_caps,
            self.opening_values,
            self.fri_commitment_caps,
            self.fri_initial_values,
            self.fri_initial_authentication,
            self.fri_fold_values,
            self.fri_fold_authentication,
            self.terminal_polynomial,
            self.pow_witness,
            self.public_inputs,
            self.framing,
        ])
    }

    fn finish(mut self, actual_encoded_len: usize) -> Result<Self> {
        self.total = self.sum()?;
        ensure!(
            self.total == actual_encoded_len,
            "byte accounting mismatch: {} != {actual_encoded_len}",
            self.total
        );
        Ok(self)
    }

    fn initial<C: GenericConfig<D, F = F>>(
        &mut self,
        meter: &mut Meter,
        initial: &FriInitialTreeProof<F, C::Hasher>,
    ) -> Result<()> {
        for (values, path) in &initial.evals_proofs {
            self.fri_initial_values += meter.bytes(|writer| writer.write_field_vec(values))?;
            let path_len = u8::try_from(path.siblings.len())?;
            let framing = meter.bytes(|writer| writer.write_u8(path_len))?;
            self.fri_initial_authentication +=
                meter.bytes(|writer| writer.write_merkle_proof(path))? - framing;
            self.framing += framing;
        }
        Ok(())
    }

    fn fold<C: GenericConfig<D, F = F>>(
        &mut self,
        meter: &mut Meter,
        step: &FriQueryStep<F, C::Hasher, D>,
    ) -> Result<()> {
        self.fri_fold_values +=
            meter.bytes(|writer| writer.write_field_ext_vec::<F, D>(&step.evals))?;
        let path_len = u8::try_from(step.merkle_proof.siblings.len())?;
        let framing = meter.bytes(|writer| writer.write_u8(path_len))?;
        self.fri_fold_authentication +=
            meter.bytes(|writer| writer.write_merkle_proof(&step.merkle_proof))? - framing;
        self.framing += framing;
        Ok(())
    }
}

fn fixed_bytes<C: GenericConfig<D, F = F>>(
    meter: &mut Meter,
    caps: [&MerkleCap<F, C::Hasher>; 3],
    openings: &OpeningSet<F, D>,
    fri_caps: &[MerkleCap<F, C::Hasher>],
    terminal: &[E],
    pow: F,
    public_inputs: &[F],
) -> Result<ByteBreakdown> {
    let mut result = ByteBreakdown::default();
    for cap in caps {
        result.commitment_caps += meter.bytes(|writer| writer.write_merkle_cap(cap))?;
    }
    result.opening_values = meter.bytes(|writer| writer.write_opening_set(openings))?;
    for cap in fri_caps {
        result.fri_commitment_caps += meter.bytes(|writer| writer.write_merkle_cap(cap))?;
    }
    result.terminal_polynomial =
        meter.bytes(|writer| writer.write_field_ext_vec::<F, D>(terminal))?;
    result.pow_witness = meter.bytes(|writer| writer.write_field(pow))?;
    result.public_inputs = meter.bytes(|writer| writer.write_field_vec(public_inputs))?;
    Ok(result)
}

/// Account for a raw proof and check against the caller's actual codec length.
pub fn raw_breakdown<C: GenericConfig<D, F = F>>(
    proof: &ProofWithPublicInputs<F, C, D>,
    actual_encoded_len: usize,
) -> Result<ByteBreakdown> {
    let inner = &proof.proof;
    let fri = &inner.opening_proof;
    let mut meter = Meter::default();
    let mut result = fixed_bytes::<C>(
        &mut meter,
        [
            &inner.wires_cap,
            &inner.plonk_zs_partial_products_cap,
            &inner.quotient_polys_cap,
        ],
        &inner.openings,
        &fri.commit_phase_merkle_caps,
        &fri.final_poly.coeffs,
        fri.pow_witness,
        &proof.public_inputs,
    )?;
    // The raw codec writes a public-input count; the compact codec does not.
    result.framing += meter.bytes(|writer| writer.write_usize(proof.public_inputs.len()))?;
    for query in &fri.query_round_proofs {
        result.initial::<C>(&mut meter, &query.initial_trees_proof)?;
        for step in &query.steps {
            result.fold::<C>(&mut meter, step)?;
        }
    }
    result.finish(actual_encoded_len)
}

/// Account for a compact proof, including deduplication and inferred FRI values.
pub fn compact_breakdown<C: GenericConfig<D, F = F>>(
    proof: &CompressedProofWithPublicInputs<F, C, D>,
    actual_encoded_len: usize,
) -> Result<ByteBreakdown> {
    let inner = &proof.proof;
    let fri = &inner.opening_proof;
    let mut meter = Meter::default();
    let mut result = fixed_bytes::<C>(
        &mut meter,
        [
            &inner.wires_cap,
            &inner.plonk_zs_partial_products_cap,
            &inner.quotient_polys_cap,
        ],
        &inner.openings,
        &fri.commit_phase_merkle_caps,
        &fri.final_poly.coeffs,
        fri.pow_witness,
        &proof.public_inputs,
    )?;
    for &index in &fri.query_round_proofs.indices {
        let index = u32::try_from(index)?;
        result.framing += meter.bytes(|writer| writer.write_u32(index))?;
    }
    // The serializer sorts these maps. Ordering cannot change their byte totals.
    for initial in fri.query_round_proofs.initial_trees_proofs.values() {
        result.initial::<C>(&mut meter, initial)?;
    }
    for layer in &fri.query_round_proofs.steps {
        for step in layer.values() {
            result.fold::<C>(&mut meter, step)?;
        }
    }
    result.finish(actual_encoded_len)
}

/// Deterministic bound for stock compact encodings with this common-data shape.
/// This is a wire-size statement, not a security estimate or a proof of validity.
#[derive(Debug, Clone, Serialize)]
pub struct CompactBound {
    pub breakdown: ByteBreakdown,
    pub query_rounds: usize,
    pub public_input_count: usize,
    pub hash_bytes: usize,
    pub cap_height: usize,
    pub initial_tree_height: usize,
    pub initial_leaf_field_elements: [usize; 4],
    pub fold_tree_heights: Vec<usize>,
    pub fold_leaf_extension_elements: Vec<usize>,
    pub scope: &'static str,
}

impl CompactBound {
    /// Compare the exact compact ledger with every bound category.
    pub fn check_measured(&self, measured: &ByteBreakdown) -> Result<()> {
        let bound = &self.breakdown;
        ensure!(
            measured.commitment_caps == bound.commitment_caps
                && measured.opening_values == bound.opening_values
                && measured.fri_commitment_caps == bound.fri_commitment_caps
                && measured.terminal_polynomial == bound.terminal_polynomial
                && measured.pow_witness == bound.pow_witness
                && measured.public_inputs == bound.public_inputs,
            "compact proof fixed fields differ from its common-data shape"
        );
        ensure!(
            measured.fri_initial_values <= bound.fri_initial_values
                && measured.fri_initial_authentication <= bound.fri_initial_authentication
                && measured.fri_fold_values <= bound.fri_fold_values
                && measured.fri_fold_authentication <= bound.fri_fold_authentication
                && measured.framing <= bound.framing
                && measured.total == measured.sum()?
                && measured.total <= bound.total,
            "compact proof exceeds its common-data size bound"
        );
        Ok(())
    }
}

fn checked_sum(values: &[usize]) -> Result<usize> {
    values.iter().try_fold(0usize, |sum, &value| {
        sum.checked_add(value)
            .ok_or_else(|| anyhow!("byte-count overflow"))
    })
}

fn checked_product(values: &[usize]) -> Result<usize> {
    values.iter().try_fold(1usize, |product, &value| {
        product
            .checked_mul(value)
            .ok_or_else(|| anyhow!("byte-count overflow"))
    })
}

fn power_of_two(bits: usize) -> Result<usize> {
    ensure!(bits < usize::BITS as usize, "tree size exceeds usize");
    Ok(1usize << bits)
}

/// Maximum boundary size for at most `queries` leaves below a binary Merkle cap.
/// For cap zero and q <= 2^(height-1), this is
/// `2 - q + sum(k=1..height-1, min(q, 2^k))`.
fn maximum_frontier(height: usize, cap: usize, queries: usize) -> Result<usize> {
    ensure!(cap <= height, "Merkle cap is above the tree height");
    if height == cap || queries == 0 {
        return Ok(0);
    }
    // Beyond half the leaves, adding leaves can only decrease the largest
    // boundary. Repeated query draws permit any smaller distinct-leaf count.
    let q = queries.min(power_of_two(height - 1)?);
    let mut frontier = checked_product(&[2, q.min(power_of_two(cap)?)])?;
    for depth in cap + 1..height {
        frontier = checked_sum(&[frontier, q.min(power_of_two(depth)?)])?;
    }
    Ok(frontier - q)
}

/// Build a conservative maximum from the pinned PLONK/FRI common-data schema.
/// Four initial oracles use the same row indices. Only the three private
/// oracles receive base-field salts when `fri_params.hiding` is set. FRI fold
/// leaves carry extension values with one inferred value omitted by compression.
pub fn compact_upper_bound<C: GenericConfig<D, F = F>>(
    common: &CommonCircuitData<F, D>,
) -> Result<CompactBound> {
    let params = &common.fri_params;
    ensure!(
        params.config == common.config.fri_config,
        "inconsistent FRI config"
    );
    ensure!(
        params.hiding == common.config.zero_knowledge,
        "inconsistent PLONK/FRI hiding configuration"
    );
    let queries = params.config.num_query_rounds;
    ensure!(queries > 0, "FRI needs at least one query");
    let height = checked_sum(&[params.degree_bits, params.config.rate_bits])?;
    ensure!(height <= 32, "compact query indices exceed the u32 codec");
    let cap = params.config.cap_height;
    ensure!(cap <= height, "invalid initial Merkle cap");
    let hash_bytes = C::Hasher::HASH_SIZE;
    let cap_nodes = power_of_two(cap)?;
    let challenges = common.config.num_challenges;
    let preprocessing = checked_sum(&[common.num_constants, common.config.num_routed_wires])?;
    let partial_products = checked_product(&[common.num_partial_products, challenges])?;
    let lookups = checked_product(&[common.num_lookup_polys, challenges])?;
    let quotient = checked_product(&[common.quotient_degree_factor, challenges])?;
    let salt = salt_size(params.hiding);
    let initial_leaf_field_elements = [
        preprocessing,
        checked_sum(&[common.config.num_wires, salt])?,
        checked_sum(&[challenges, partial_products, lookups, salt])?,
        checked_sum(&[quotient, salt])?,
    ];
    let opening_elements = checked_sum(&[
        preprocessing,
        common.config.num_wires,
        challenges,
        challenges,
        partial_products,
        lookups,
        lookups,
        quotient,
    ])?;
    let initial_distinct = queries.min(power_of_two(height)?);
    let mut result = ByteBreakdown {
        commitment_caps: checked_product(&[3, cap_nodes, hash_bytes])?,
        opening_values: checked_product(&[opening_elements, D, 8])?,
        fri_commitment_caps: checked_product(&[
            params.reduction_arity_bits.len(),
            cap_nodes,
            hash_bytes,
        ])?,
        fri_initial_values: checked_product(&[
            initial_distinct,
            checked_sum(&initial_leaf_field_elements)?,
            8,
        ])?,
        fri_initial_authentication: checked_product(&[
            4,
            maximum_frontier(height, cap, queries)?,
            hash_bytes,
        ])?,
        pow_witness: 8,
        public_inputs: checked_product(&[common.num_public_inputs, 8])?,
        // Four-byte draw indices plus one path-length byte per distinct leaf
        // per oracle. Vector lengths otherwise come from the common data.
        framing: checked_sum(&[
            checked_product(&[queries, 4])?,
            checked_product(&[initial_distinct, 4])?,
        ])?,
        ..ByteBreakdown::default()
    };
    let mut remaining_degree = params.degree_bits;
    let mut fold_height = height;
    let mut fold_tree_heights = Vec::with_capacity(params.reduction_arity_bits.len());
    let mut fold_leaf_extension_elements = Vec::with_capacity(params.reduction_arity_bits.len());
    for &bits in &params.reduction_arity_bits {
        ensure!(
            bits > 0 && bits <= remaining_degree,
            "invalid FRI fold degree"
        );
        remaining_degree -= bits;
        fold_height -= bits;
        ensure!(cap <= fold_height, "FRI fold tree is below the cap");
        let values = power_of_two(bits)? - 1;
        let distinct = queries.min(power_of_two(fold_height)?);
        result.fri_fold_values = checked_sum(&[
            result.fri_fold_values,
            checked_product(&[distinct, values, D, 8])?,
        ])?;
        result.fri_fold_authentication = checked_sum(&[
            result.fri_fold_authentication,
            checked_product(&[maximum_frontier(fold_height, cap, queries)?, hash_bytes])?,
        ])?;
        result.framing = checked_sum(&[result.framing, distinct])?;
        fold_tree_heights.push(fold_height);
        fold_leaf_extension_elements.push(values);
    }
    result.terminal_polynomial = checked_product(&[power_of_two(remaining_degree)?, D, 8])?;
    result.total = result.sum()?;
    Ok(CompactBound {
        breakdown: result,
        query_rounds: queries,
        public_input_count: common.num_public_inputs,
        hash_bytes,
        cap_height: cap,
        initial_tree_height: height,
        initial_leaf_field_elements,
        fold_tree_heights,
        fold_leaf_extension_elements,
        scope: "Stock compact proof including public inputs; excludes application envelope and separately registered verifier data. This bounds bytes, not cryptographic security.",
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn binary_frontier_matches_exhaustive_small_capped_trees() -> Result<()> {
        for height in 0..=3 {
            let leaves = 1usize << height;
            for cap in 0..=height {
                let mut maxima = vec![0; leaves + 1];
                for subset in 0u64..1u64 << leaves {
                    let count = subset.count_ones() as usize;
                    let mut known = vec![false; 2 * leaves];
                    for index in 0..leaves {
                        if subset & (1u64 << index) != 0 {
                            for distance in 0..=height - cap {
                                known[(leaves + index) >> distance] = true;
                            }
                        }
                    }
                    let boundary = (1usize << (cap + 1)..2 * leaves)
                        .filter(|&index| !known[index] && known[index ^ 1])
                        .count();
                    maxima[count] = maxima[count].max(boundary);
                }
                for queries in 0..=leaves + 1 {
                    let exact = *maxima[..=queries.min(leaves)].iter().max().unwrap();
                    assert_eq!(maximum_frontier(height, cap, queries)?, exact);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn terminal_frontier_screen_matches_the_recorded_geometry() -> Result<()> {
        for (rate, queries, complete_reconstructed) in
            [(9, 9, 43_491), (10, 8, 40_650), (11, 7, 37_359)]
        {
            let authentication = 25
                * (4 * maximum_frontier(12 + rate, 0, queries)?
                    + maximum_frontier(9 + rate, 0, queries)?
                    + maximum_frontier(6 + rate, 0, queries)?);
            // This arithmetic test adds a separately labeled 269-byte envelope;
            // the production ledger and CompactBound never add that envelope.
            assert_eq!(
                4_722 + 1_866 * queries + authentication,
                complete_reconstructed
            );
        }
        assert!(maximum_frontier(3, 4, 1).is_err());
        assert!(power_of_two(usize::BITS as usize).is_err());
        Ok(())
    }
}
