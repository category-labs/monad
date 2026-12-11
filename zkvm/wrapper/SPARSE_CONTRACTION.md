# Sparse contraction of the second MulPerm group round

This experiment removes fixed-point work and shares partial products across
cells. It compares three kernels on the accepted wrapper's copy permutation:
the [full SIMD scan](KERNELS.md), identity plus a sparse SIMD scan, and
identity plus affine-moment contraction. All implementations remain behind
test or benchmark configuration; production dispatch is unchanged.

**The scalar contraction takes 1.065 seconds, versus 16.027 seconds for the
full SIMD scan: a 15.1x kernel improvement.** Including the fresh equality
table and other per-proof preparation, the costs are 3.161 and 18.128 seconds,
a 5.73x improvement. The equality table dominates the remaining online cost.

Three sequential challenge sets on one pinned Ryzen 9 7950X core gave:

| Method | Median kernel seconds | Median per-proof seconds |
|---|---:|---:|
| Full SIMD scan | 16.027 | 18.128 |
| Identity plus sparse SIMD | 6.154 | 8.393 |
| Identity plus scalar contraction | 1.065 | 3.161 |

Contraction calls took 1.0575, 1.0645, and 1.0690 seconds. All samples matched
every coefficient. The independent original scalar round took 179.699 seconds
on the first challenge set. The reusable contraction plan took 0.844 seconds
to prepare after move extraction and retained 309,188,772 bytes (294.9 MiB).
Mapping validation and move extraction/sorting are additional preprocessing
stages recorded below. These timings do not establish an end-to-end prover
speedup.

## Exact rearrangement

Let `sigma` be the fixed permutation on the 2^26 flattened cells. For the
second group round, write `e_x = eq(beta, x)` and let `F_T(y)` be the product
of the seven quadratic factors selected by destination `y`. The aggregate is

\[
A(T)=\sum_x e_xF_T(\sigma(x)).
\]

The move set `M = {x : sigma(x) != x}` is closed under the permutation.
Reindexing its identity contribution gives

\[
A(T)=A_{\mathrm{id}}(T)
 +\sum_{x\in M}(e_x-e_{\sigma(x)})F_T(\sigma(x)),
\qquad
A_{\mathrm{id}}(T)=\sum_x e_xF_T(x).
\]

Each factor of `F_T` uses a disjoint set of destination coordinates.
The equality weights factor over those coordinates, so `A_id` is a product
of seven small quadratics. It requires no scan over the flattened domain.
The actual permutation has 25,765,731 moved cells and 41,343,133 fixed cells.

For each bit position `b`, its factor is jointly affine in the four source
group bits `s_g`, with quadratic polynomial coefficients:

\[
Q_b(T;s)=C_b(T)+\sum_{g=0}^{3}D_{b,g}(T)s_g.
\]

The contraction sorts moved destinations by their transposed bit patterns.
For each pattern digit it collects five polynomial moments: the total and
one sum for each set bit. It multiplies those moments by `C_b` and `D_b,g`,
then passes the result to the next stage. The leaf stage collects scalar
weight differences; successive stages produce degrees 2, 4, ..., 14.
Each stage has fixed-size arrays and a concrete child function. Contraction
allocates no heap storage and constructs no seven-factor product per cell.

The plan validates bounds, uniqueness, and equality of source and destination
move sets. Each call validates the jointly affine factor identities on all
reachable patterns. Padded bits of the `[7,7,6,6]` shape are fixed to zero.
The existing group-equality factor and message compression are applied after
the aggregate, preserving every coefficient that the protocol transmits.

## Actual-index validation

The adapter's `export_permutation` executable compiles the accepted R1CS
through the existing lowering and Hypercat bridge. It checks the pinned
R1CS and relation hashes, the three active columns, and the moved-cell count.
The fourth column maps to itself. No witness is read or exported.

The `MPMAP001` file contains an 88-byte header followed by 2^26 little-endian
u32 destinations. Its SHA-256 is checked against the export receipt before
and after the experiment. The benchmark checks its header, bijection, active
column bounds, padding, and exact move count.

Three samples use this real index and different deterministic synthetic
challenge sets over GoldilocksQ2. They do not replay captured transcripts.
The first sample compares its compressed output with the original portable
`SecondSumcheckKernel`. Every sample compares all 15 aggregate coefficients
between full SIMD, sparse SIMD, and contraction.

The six focused release tests pass on Windows and Linux. They include
independent polynomial expansion, identity and nontrivial permutations,
padded widths through seven contraction stages, non-base values, zero
weights, and rejection of malformed moves and non-affine factors.

## Cost boundaries

Index parsing, destination ordering, pattern construction, and the contraction
plan are reusable preprocessing. Their timings and retained storage are
reported separately. Dense bitplanes are constructed only for the scalar
reference and are dropped before the fast kernels run.

Per-proof costs include the fresh equality table and factor preparation.
Sparse SIMD also includes identity evaluation, preparation of all moved-cell
weight differences, and its SIMD scan. Contraction includes identity
evaluation and computes weight differences inside its own timed call.
It does not need the sparse SIMD pattern or difference arrays.

The [raw records and summary](results/sparse-contraction/) preserve each
stage separately. Runs use one pinned CPU, execute sequentially, and hold
the existing Phase 3 host lock. These measurements cover one sumcheck round;
the experiment does not generate a new complete wrapper proof.

The follow-up [complete integration](CONTRACTION_INTEGRATION.md) selects
contraction, retains the portable fallback, and verifies two fresh complete
proofs with the accepted verifier. It measures the resulting end-to-end
latency separately from this isolated experiment.

## Separate protocol-level opportunity

The current native verifier already scans the moved-cell list to evaluate
the public index at the second sumcheck's terminal point. A different
protocol could use that linear work to compute the first sumcheck's group
evaluations directly, removing the entire second sumcheck.

For group `g`, bucket each moved pair `x -> y` by its source and destination
group words. Add `eq(beta,x)` to the destination bucket and subtract it from
the source bucket. Dot these buckets with the at-most-128 values
`eq(alpha_g,word)` and add the analytic identity value
`eq(alpha_g,beta_g)`. This computes the public group's evaluation at `beta`
exactly. The first terminal uses the product of these individual evaluations.

This is an unimplemented design possibility. It would retain linear public
index verification work and would need a separate solution for succinct L1
verification. Removing the second argument would also require a new protocol
identity, transcript and encoding, revised masking capacity and PCS claims,
and a new soundness/privacy analysis. The first masked gate/witness argument
and its authentication remain necessary. No measured speedup is claimed for
this protocol variant; the reported kernel experiment preserves the existing
protocol.
