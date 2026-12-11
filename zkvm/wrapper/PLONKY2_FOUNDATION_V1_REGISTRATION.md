# Builder correspondence: selectors, copy classes and masking rows

2026-12-08. This note proves three registration implications needed by the
[general first-layer theorem](PLONKY2_FOUNDATION_V1_GENERAL.md). The arguments
follow the pinned builder and permutation code for arbitrary permitted
trace size. They do not infer correctness from a generated proof or from
metadata checks. No backend code or protocol parameter is changed.

## 1. Scope and premises

Consider a successful ordinary `terminal_zk::Prover::build` using the pinned
source. It has the supported 135/37 wire configuration, no lookups and
quotient factor eight. Targets are well formed: each physical target names
an existing row and valid column when introduced, and each virtual target
has been allocated. Public targets are connected into the hash circuit.
Gate IDs distinguish gate semantics. For each gate, the declared degree
and constraint count are valid for the actual evaluation polynomial, its
constant indices are valid, and advertised extra constant wires enforce
the stated constant equality. These gate-specific premises need their own
proof for the actual application's gate set; arbitrary user-defined Gate
implementations are not certified by the builder.

For the honest masking claim, caller assignments and original generators
do not read or write future mask cells. The prover's independent field
samples are ideal uniform coins, as in F6. Field arithmetic, FFT/IFFT and
ordinary execution have their specified semantics. The trace subgroup H
has order n, with n<2^32, and 37<=(q-1)/n. These inequalities are compatible
with both the saved 8,192-row worked profile and the direct 524,288-row
trace; they do not certify the other F2 inequalities for either circuit.

The source paths below are relative to the backend root pinned by
[the manifest](results/plonky2-foundation-v1-source.json).

## 2. Selector and fixed-column lemma

**Claim.** On each trace row the combined gate equations vanish exactly
when that row's selected gate equations vanish. Its filtered degree is at
most nine. Interpolated selector and local-constant columns have degree
less than n and reproduce the builder's row data.

**Proof.** `plonky2/src/plonk/circuit_builder.rs::try_build_with_options`
sorts gate families by (degree, ID) and calls `selector_polynomials` with
maximum degree nine. Let k be the number of families and i the index of
the gate assigned to a row. Gate indices must be distinct in F and distinct
from u=2^32-1, the unused-selector value; this holds when k<2^32-1.

In the one-group case the selector evaluates to i and the filter of gate j
is the product of (l-i) over all family indices l!=j. This product is zero
if j!=i and is nonzero if j=i. Its degree as a polynomial in the selector
is k-1. The branch condition is max_gate_degree+k-1<=9, giving the degree
claim for every filtered constraint.

In the multiple-group case, the selector for the group containing i is i
and all other selectors are u. Gate j in group G has filter

    (u-S_G) * product_{l in G, l!=j}(l-S_G).

At a row in a different group its first factor is zero. At a row in the
same group but of a different gate, the corresponding factor in the
product is zero. For j=i every factor is nonzero. Thus, when the evaluator
sums filtered gate vectors slot by slot, only the selected gate contributes,
multiplied by a common nonzero scalar. Padding its vector by zero slots
preserves the equivalence of vanishing. The vector capacity is the maximum
declared constraint count, which is sufficient under the gate premises.

The greedy grouping loop admits a new gate of degree delta while the
previous group size z satisfies z+delta<9. After insertion its size is
z+1 and (z+1)+delta<=9. Degrees are sorted, so this remains true for every
member when the group is finalized. Each filter has degree |G|, establishing
the filtered degree bound. The high-degree guard ensures the loop advances.

`constant_polys` pads each row's local constant vector with zeros to the
maximum width and transposes. The builder prepends selector columns, and
the gate evaluator removes exactly that selector prefix before invoking
the local gate evaluation. There is no lookup prefix in this profile.
`PolynomialBatch::from_values` interpolates these n-element vectors by
IFFT. Since H contains n distinct points, each has a unique polynomial of
degree less than n with the specified row values. The derived-fixed
registration retains those exact coefficient vectors.

This proves selector and column construction, subject to the explicit
gate-degree/semantics premises. It does not establish those premises by
trusting `gate.degree()`.

## 3. Copy-class and label lemma

**Claim.** The sigma columns encode exactly one cycle on the routed cells
in each connected component of the builder's `connect` edges. Virtual
targets joining physical cells do not lose their equality constraint when
the permutation drops virtual vertices. The 37n labels are distinct.

**Proof.** `Target::index` gives each physical cell index row*135+column,
then indexes virtual targets after all physical cells. The well-formedness
premise makes these indices injective. `sigma_vecs` inserts vertices in
that order. Initially each `Forest` vertex is its own parent. Induct on
`Forest::merge` calls: finding roots and making one root the other's parent
merges exactly the two existing components, and creates no cycle in the
parent forest. Path compression changes the paths to roots but not the
components. Therefore `compress_paths` leaves equal representatives exactly
for vertices joined by the transitive closure of the copy edges.

`wire_partition` visits each routed physical cell once and groups it by
that representative. It omits virtual targets only after taking this
closure. Thus two routed cells joined through virtual targets remain in
the same group. A purely virtual component imposes no physical constraint;
it can be assigned one arbitrary value when extending a physical witness.
Every public target is connected to a routed hash input, so its projection
has a physical representative. `connect` rejects nonroutable physical
targets, excluding omitted required physical edges under the stated API
usage. `generate_copy` alone creates no edge and cannot establish this
premise for an application that relies on it.

`get_sigma_map` sends each cell in a group to the next cell in that group,
wrapping at its end. Disjoint groups cover the routed cells, so this is a
permutation with exactly those cycles; singleton groups are fixed points.
`get_sigma_polys` replaces each successor (r,j) by k_j*g^r in column-major
order. IFFT then supplies its unique degree-below-n polynomial.

For distinct labels, write a for the field multiplicative-group generator
and L=(q-1)/n. `field/src/cosets.rs` chooses k_j=a^j for 0<=j<37, after
checking 37<=L. The subgroup H is <a^L>. If k_j*g^r=k_l*g^v, then j-l is
a multiple of L modulo q-1, hence modulo L. But |j-l|<37<=L, so j=l.
Distinct powers of the order-n generator g then imply r=v. The n<2^32
premise makes the source's u32 subgroup-size conversion exact.

Consequently F3's permutation conclusion supplies precisely the builder's
routed copy equalities. Projecting values through connected virtual
targets is well defined. This proof does not assert that an application
called `connect` for every equality required by its intended relation.

## 4. Mask-isolation and sampling lemma

**Claim.** Under the honest-caller/generator premise, this build path supplies
F6's 32 ordinary independent rows and 240 independent adjacent row pairs,
with exactly the specified identity and two-cycle sigma structure.

**Proof.** `Prover::build` enables the separate terminal mask flag before
consuming the builder. In `try_build_with_options`, public-input hashing,
the public-input gate and constant assignments are completed before
`blind_and_pad`. The terminal branch in that function calls
`add_terminal_zk_mask_rows`, not the stock `blind` method.

The first loop appends 32 Noop rows and one RandomValueGenerator for each
of their 135 cells. The second loop appends 240 pairs of adjacent Noop
rows, one RandomValueGenerator for each of the 37 first-row routed cells,
and `connect(first_cell,second_cell)` for each such column. Existing
well-formed targets name earlier rows. NoopGate supplies no constraints,
extra constant wires or gate generators. Subsequent padding only appends
more Noop rows; subsequent preprocessing derives columns and generator
indices without introducing copy edges. Thus each ordinary routed cell
is isolated and each paired routed component consists of just its two
cells. The preceding lemma gives identity and two-cycle sigma labels.

RandomValueGenerator has no dependencies and samples one fresh F value.
The generator scheduler initially queues every generator and expires each
successful one. `PartitionWitness` stores one value per compressed
representative. Hence the first-row draw populates both cells of a pair
with the same value, without requiring a copy generator. Distinct ordinary
cells and distinct paired components get distinct independent draws.
The caller/generator premise prevents another assignment from fixing or
conditioning those draws. Unset unrouted paired cells become zero in
`full_witness`; F6 does not require random values for them.

The source does not enforce the caller/generator premise against forged
future wire targets, arbitrary custom generators or explicit mask-cell
assignments. Application provenance must establish that premise. The
proof concerns the supported honest prover, not arbitrary programs using
the public Rust types.

## 5. Consequence and next proof obligation

These three implications discharge the builder-algorithm part of the
selector, copy and mask requirements for every invocation satisfying the
listed premises. Combined with the [hash-wiring lemma](PLONKY2_FOUNDATION_V1_PI_BINDING.md),
they connect the algebraic public-input equality to the actual hash gadget.
They are source-level proofs with explicit loop invariants and field
identities; no small-instance experiment is used as their justification.

The [worked registration](PLONKY2_FOUNDATION_V1_WORKED_REGISTRATION.md)
discharges its gate-specific semantic/degree, target/generator provenance,
fixed-column and public-projection requirements for the saved F7 profile.
The direct ZisK compiler projection and both verifier API implications
are proved in their separate notes. The full application's foundation
registration and public packet/common-failure interface remain to be
integrated. These requirements are correspondence work, not optimization.
