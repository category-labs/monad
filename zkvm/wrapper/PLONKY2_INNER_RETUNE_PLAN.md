# Inner retune for the two recursive wrapper modes

The affine worktree changes the external terminal proof. Its
terminal circuit still checks the last child with the stock
in-circuit Poseidon verifier. Retuning the inner chain requires
new proof profiles and new parent circuits. Both modes retain the
concrete recursive-hash assumption and terminal-packet privacy.
The capacity mode additionally needs finite list and proximity
claims for its registered generators. The other mode uses
published finite proximity bounds.
[Conditional chain theorem](PLONKY2_CONDITIONAL_RECURSIVE_SECURITY.md)
· [Two security modes](PLONKY2_TWO_SECURITY_MODES.md).

## Shared change to three PLONK repetitions

The bridge manifest currently resolves Plonky2 from the sibling
`repo/plonky2` checkout. The revised terminal implementation lives in
`C:/Users/peter/.codex/worktrees/zisk-terminal-zk/plonky2`.
Pin the intended backend in the isolated build and preserve that source
and dependency mapping before measuring a retune. An unqualified bridge
build does not select the revised terminal backend.

Use three base-field permutation pairs and three base-field
quotient scalars at the five stock inner stages. Keep the
Goldilocks base field, quadratic proof extension, 80 routed
wires and eight factors per permutation chunk for the initial
retune. Both the native and in-circuit challengers must derive
all three permutation pairs after the wire cap and all three
quotient scalars after the accumulator cap. Independence under
the reference challenge distribution feeds the existing
concrete-hash avoidance games. The per-prefix coefficients
become $L_i(160n_i/q)^3$ for the permutation and
$L_i((J_i-1)/q)^3$ for the quotient. Here $J_i=G_i+33$
includes $G_i$ gate slots, three boundary equations and 30
chunk recurrences. Three repetitions do not improve the
existing DEEP coefficient unless the retune also changes the
DEEP check or the required list cap.

The existing no-lookup stock code is parameterized by
`CircuitConfig::num_challenges`. Apply a stage profile
override in bridge `compiler.rs::compile_r1cs` and adapt
`predict_leaf_rows` to that profile. Route the standard and
high-rate parent configs through the stage profiles in bridge
`main.rs` and `recursion.rs::high_rate_config`. Keep the terminal
backend's separate two-scalar configuration. Audit the following
paths before relying on the config override.

| Source | Affected functions and checks |
| --- | --- |
| `plonk/prover.rs` | `prove_with_partition_witness`, `all_wires_permutation_partial_products`, `wires_permutation_partial_products_and_zs`, `compute_quotient_polys`. Confirm challenge order and all three accumulators and quotients. |
| `plonk/get_challenges.rs` | The native `get_challenges` and the builder's `get_challenges`. Confirm the exact challenge vectors and their order with no lookup challenges. |
| `plonk/vanishing_poly.rs` | `eval_vanishing_poly`, `eval_vanishing_poly_base_batch`, `eval_vanishing_poly_circuit`. Each quotient uses the same ordered constraint list and its own scalar. |
| `plonk/circuit_data.rs`, `plonk/proof.rs` | `get_fri_instance`, `get_fri_instance_target`, `fri_zs_partial_products_polys`, `fri_zs_polys`, `fri_quotient_polys`, `OpeningSet::new` and native and target `to_fri_openings`. Check the ordered raw and shifted evaluation layout. |
| `plonk/verifier.rs`, `recursion/recursive_verifier.rs` | Native quotient verification, builder `verify_proof_with_challenges` and `add_virtual_proof_with_pis`. Check target allocation, all quotient identities, and native/recursive agreement on the intended child predicate. |
| `util/serialization/mod.rs`, bridge `accounting.rs` | `read_opening_set`, `write_opening_set`, initial FRI opening readers and writers, and `raw_breakdown`, `compact_breakdown`, `compact_upper_bound`. Reconcile exact widths after registration. |

The delta at the same geometry is ten base-field accumulator
columns and eight base-field quotient columns, plus 19
quadratic opening values including the shifted grand product.
For $t$ distinct initial queries this adds up to $144t+304$
bytes to that inner stage's proof before any framing change.
Those child bytes remain private inputs to the next stage.
The added in-circuit verifier arithmetic and targets can still
move the next stage across a padding boundary. The leaf's stock
mask allocation also depends on FRI queries, fold arities and
final coefficient count. Check
`circuit_builder.rs::num_blinding_gates`, `blinding_counts`
and `blind_and_pad`, including the bridge prediction. The
terminal privacy theorem does not require an independently
zero-knowledge leaf proof. Removing stock leaf hiding would
still be a separately registered choice.

### Source audit of three repetitions

The pinned prover, native verifier and recursive verifier squeeze
the beta vector and then the gamma vector after the wires cap.
Repetition \(j\) uses \((\beta_j,\gamma_j)\). The alpha vector
follows the accumulator cap. The Poseidon rate is eight, so the
six permutation scalars at three repetitions occupy one squeeze
block. The three alphas also fit one block. The accepted concrete
challenge hypothesis must cover each joint vector, including
partial exposure and adaptive selection.
[Pinned prover challenge order](https://github.com/0xPolygonZero/plonky2/blob/5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f/plonky2/src/plonk/prover.rs#L184-L259)
· [Native and recursive challenge helpers](https://github.com/0xPolygonZero/plonky2/blob/5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f/plonky2/src/plonk/get_challenges.rs)
· [Native and recursive duplex](https://github.com/0xPolygonZero/plonky2/blob/5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f/plonky2/src/iop/challenger.rs).

The accumulator oracle puts the three grand products first,
followed by three repetition-major blocks of nine partial
products. Each repetition has ten recurrences. The vanishing
list orders the boundary terms, the partial-product terms,
the empty lookup section and the gate terms. Native, base-field
prover and circuit evaluators reduce this same list at each
alpha. The quotient oracle holds three alpha-major blocks of
eight chunks. The recursive target allocator uses the child's
common data for local and shifted grand-product counts. The
shifted FRI batch opens the three grand products in repetition
order. Raw and compressed readers use common data for the
opening and initial-leaf widths. The stock layout needs no
additional repetition field in the proof. It does require
authenticating the new common data used to parse it.
[Accumulator and quotient construction](https://github.com/0xPolygonZero/plonky2/blob/5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f/plonky2/src/plonk/prover.rs#L212-L285)
· [Vanishing terms](https://github.com/0xPolygonZero/plonky2/blob/5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f/plonky2/src/plonk/vanishing_poly.rs)
· [Recursive verifier targets](https://github.com/0xPolygonZero/plonky2/blob/5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f/plonky2/src/recursion/recursive_verifier.rs)
· [Proof readers and serializers](https://github.com/0xPolygonZero/plonky2/blob/5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f/plonky2/src/util/serialization/mod.rs).

The default constructor selects two repetitions. Two-repetition
guards in `terminal_zk::Prover::from_masked_data`,
`terminal_zk::algebra::validate_common` and
`CircuitBuilder::add_terminal_zk_mask_rows` apply to the
terminal circuit's own prover config. The bridge's
`preflight::project` pins two for its measured terminal geometry.
The leaf predictor's equality guard against the default config
needs a profile-aware path. No two-repetition constraint was
found in the audited stock no-lookup proving, verification and
proof decoding paths.

Fix a candidate wire tuple before the permutation vectors.
For that same invalid tuple all three pairs must hit the union
of a zero denominator and accidental product equality.
Apply \((160n_i/q)^3\) before the union over wire candidates.
For the quotient test, fix a wire/accumulator tuple and one
violated row before any alpha. All three combinations must vanish
on that row. Bound this event by \(((G_i+32)/q)^3\) before the
union over the list fixed at the accumulator cap. Neither argument
allows the list or candidate to change between components of a
challenge.

At unchanged rows and frozen Johnson list caps the permutation
coefficient exponents are as follows, before budgets or hash losses.

| Stage | List cap | Two pairs | Three pairs |
| --- | ---: | ---: | ---: |
| Leaf | 67 | 69.290 | 106.968 |
| Standards 1 and 2 | 138 | 80.248 | 123.926 |
| Standard 3 | 150 | 82.127 | 126.805 |
| High rate | 241 | 81.443 | 126.121 |

The quotient coefficient changes from
\(L_i((G_i+21)/q)^2\) to \(L_i((G_i+32)/q)^3\),
with the registered \(G_i\) in each case. The stock FRI powers
batch curve degree increases by 19 with its opening count.
The existing query and work rules stay in force, so this retune
does not establish a 100-bit chain bound.

## What changing only the FRI schedule can certify

The current finite powers bound cannot certify a 100-bit
inner-chain coefficient by changing the rate, query count or
work threshold. For the three-repetition leaf, the stock
opening batch has 276 claims and curve degree \(E=275\).
Write \(n\ge 2^{19}\) for the leaf row count, \(N=2^r n\)
for its evaluation domain, \(q\) for the Goldilocks order,
and \(\rho=(n-1)/N\). The finite bound used in this ledger
has interpolation parameter \(m\ge 3\) for every permitted
agreement threshold. Dropping its other nonnegative terms
gives

\[
\frac{B(E,N,n,a)}{q^2}
 \ge \frac{2(3.5)^5 E N}{q^2\rho^{3/2}}.
\]

At \(n=2^{19}\) and the stock rate \(2^{-3}\), the right-hand
side is about \(2^{-83.36}\). Even formally setting \(r=0\)
in this lower estimate gives about \(2^{-90.86}\). Each
increase of one in \(r\) multiplies the estimate by
\(2^{5/2}\). Query count and work change the final trial term.
They do not reduce the coefficient charged when the batch
challenge is sampled. This is a limit of the present upper
bound on the exception probability. The calculation does
not establish a lower bound on the exception probability of
the actual batch or an attack on the protocol.
[Inner batch equation](PLONKY2_CONDITIONAL_RECURSIVE_SECURITY.md#stage-local-bad-predicates) · [Finite powers bound](PLONKY2_TERMINAL_KNOWLEDGE.md#per-round-bounds-before-commitment-compilation).

A tighter finite powers result for the actual divided
differences and fold words could preserve the stock prover
and verifier. With the bounds available here, the next
finite-bound design step is to screen the affine batch and
folds on the measured three-repetition geometry. Use the
integer interpolation inequalities in
`tools/plonky2_terminal_affine_screen.py::affine_bound`,
with the inner degree, list, and query equations below.
Check the last small fold domain explicitly. Shortening a
fold schedule can improve its agreement margin at the cost
of more terminal coefficients and a larger parent witness.
The resulting coefficient ledger must include the updated
DEEP and permutation terms and all five inner stages.

Keeping the frozen relaxed recursive index rule adds at most
\(2^{32}/q\) to the per-query acceptance bound, including
canonical modulo bias. Add it after the affine agreement
losses. This gives the reference trial coefficient
\((2^{64-b}/q)(a_{\mathrm{eff}}+2^{32}/q)^t\) for work
threshold \(b\), \(t\) queries, and effective agreement
threshold \(a_{\mathrm{eff}}\), under the joint fresh
work-and-query law. A canonical-index circuit would keep
only the modulo bias and would change the registered
verifier. Neither choice discharges the adaptive prefix and
nonce counts, cap awareness, or the concrete transcript
assumptions.
[Relaxed index proof](PLONKY2_CONDITIONAL_RECURSIVE_SECURITY.md#stage-local-bad-predicates) · [Concrete-hash assumptions](PLONKY2_CONDITIONAL_RECURSIVE_SECURITY.md#concrete-hash-instantiation-assumption).

## Capacity mode with independent coefficients

Keep the stock inner divided-difference opening relation
for a minimal change. Use a fresh extension coefficient per
opening claim after all claims are absorbed. The prover adds
the weighted divided-difference polynomials, and the verifier
evaluates the same sum from the authenticated raw row. This
keeps the tested strict degree $n$ and the extracted raw degree
at most $n$. It relies on agreement at more than $n$ points
to recover duplicate shifted claims consistently. The masked
terminal instead retains its raw and divided-difference terms
and coefficient one on the independent mask polynomial.

For each fold of arity $r$, decompose the parent fiber
interpolant into coefficients $c_0,\dots,c_{r-1}$. Derive
independent extension scalars after the parent FRI cap. For
example, fix coefficient one on $c_0$ and sample one scalar
for each remaining coefficient. The parent and native verifier
must use exactly the same vector and coefficient order. The
child word remains bounded by strict degree $d/r$ for a
parent of strict degree $d$ divisible by $r$. This changes
transcript arithmetic and interpolation evaluation and
requires no extra transmitted challenge fields.

Update `fri/oracle.rs::PolynomialBatch::prove_openings`,
the native and recursive `fri_challenges` in
`fri/challenges.rs`, and the native and target challenge
structs in `fri/proof.rs`. Change `fri/prover.rs::fri_committed_trees`,
`fri/verifier.rs::fri_combine_initial` and
`fri_verifier_query_round`, and the corresponding builder
functions in `fri/recursive_verifier.rs`. Replace or
generalize `PrecomputedReducedOpenings::from_os_and_alpha`
in both verifiers. The current `compute_evaluation` functions
evaluate a fiber at one extension point. For independent
coefficients they must evaluate the registered linear
functional of the fiber coefficients instead. The same
functional is needed for compressed reconstruction in
`plonk/get_challenges.rs::get_inferred_elements` and
`fri/proof.rs::CompressedFriProof::decompress`.

The proof still requires finite list caps for every relevant
raw prefix and finite bounds on designated-support exceptions
under the full independent coefficient vectors, over the
registered base cosets and quadratic extension. The
single-coefficient case restricts admissible budgets.
Independent coefficients do not establish a capacity
proximity theorem. The arithmetic changes are specified
here. The finite bounds and 40,000-byte fit remain open.

## Finite-bound mode with affine combiners

Retain the same three PLONK repetitions and integrate a
separately identified affine FRI profile. An inner batch may
use the stock divided differences as its words. Pad the
ordered claim list to a power of two. If its padded length is
$2^s$, the pairwise affine combiner adds at most $s$ to the
strict degree and loses at most $s$ agreement positions in
the reverse proof. All three scalars for a level are
shared across its pairs, with fresh values at each level.
For a fold of arity $2^b$, combine the fiber coefficient words
in $b$ levels, using the *child-domain coordinate* in each
affine multiplier. The child strict degree becomes $d/2^b+b$.
Choose an initial strict degree that leaves integral
intermediate fiber bounds with these additions. Registered
LDE domains remain powers of two. The coefficient count
need not be a power of two.

Use the same prover, challenger, native verifier, recursive
verifier and compressed reconstruction entry points listed
for independent coefficients. In addition, replace uses of
the power-of-two final length for the affine profile in
`fri/mod.rs::FriParams::final_poly_len`,
`fri/prover.rs::final_poly_coeff_len` and
`fri_committed_trees`, proof target allocation in
`fri/recursive_verifier.rs::add_virtual_fri_proof`, and
the raw and compressed FRI serializers. Store and validate
explicit coefficient counts and seed the transcript with the
registered degree schedule. The worktree's
`terminal_zk/affine.rs`, `fri.rs` and `codec.rs` provide
the native terminal equations. They do not supply the stock
inner recursive constraints.

Recompute the list bound, DEEP residual degrees, per-level
finite interpolation inequalities, and query weight threshold
for each actual domain and child degree. If a fold loses up
to $b$ child coordinates, its weight loss is at most
$b/|D_{i+1}|$. The loss is especially relevant on the last
small domain. Check `fri/recursive_verifier.rs::check_recursion_config`
before choosing wider fold blocks for a 37-routed-wire
parent. Apply the actual packing and routed-wire limits to
the new affine constraint implementation as well.
The published finite affine results still require parameter
checks. The terminal screen does not instantiate the inner
bounds. [Chiesa et al., *Affine Combiners for Reed–Solomon
Proximity Gaps*, Theorems 4.10, 5.1 and 5.2](https://arxiv.org/html/2611.15128v2).

## Registration and acceptance

In stock Plonky2 the circuit digest hashes the constants/sigmas
cap, domain-separator digest and degree bits. It does not
explicitly include the repetition count or the gate constraints.
The FRI transcript settings also do not include the repetition
count. The complete common-data bytes do encode it in the
circuit config. Authenticate the complete verifier artifact,
and pin and use that common data when allocating and checking
child proof targets. The intended opt-in bridge profile also
sets a domain separator, encoded as field elements from the
bytes of `monad-zisk-inner-plonk3-v1`, the stage-name byte
length, the stage's ASCII bytes, and repetition count three.
The names are `leaf`, `standard_i` and `high_rate`. The default
two-repetition profile stays unchanged. This separator is a
profile binding implemented in the bridge and exercised in the
[synthetic six-proof comparison](PLONKY2_INNER_RETUNE_RESULTS.md).
It does not establish the joint Poseidon vector law or replace
authentication of the complete common data.
[Stock digest construction](https://github.com/0xPolygonZero/plonky2/blob/5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f/plonky2/src/plonk/circuit_builder.rs#L1258-L1270).

Both the native and in-circuit challengers absorb the public-input
digest before the wires cap. The parent checks the child using
its registered public targets. The exact public-vector implication
still needs the concrete public-input digest binding or an exact
constraint for that relation. The repetition change supplies
neither. Pin the external statement mapping independently of
the proof's own claims.

Version the FRI generator, exact coefficient order, cap
height, expanded degrees, final coefficient count, rate,
work, query count and index rule. For a minimal retune keep
the stock relaxed recursive index bits and charge their loss.
If switching to exact canonical indices, change the
decomposition in `fri/recursive_verifier.rs::fri_verifier_query_round`
and its multiple-degree variant where used. Check the stock
`assert_noncanonical_indices_ok` guard if raising the rate
bits. The work-and-query bound must match the actual
shared or distinct challenge roles.

Bind the profile in both `FriConfig::observe` and
`observe_target` and in the corresponding `FriParams`
methods. Version `read_fri_config`, `write_fri_config`,
`read_fri_params` and `write_fri_params` or put the new
fields in an explicitly versioned wrapper that both
challengers consume. Pin the complete verifier bytes.
Rebuild leaf onward. Bridge `recursion.rs::recursive_builder`
allocates child proof targets using its common data and
embeds child verifier-only data. Every changed child
therefore changes its parent's registration and may change
its row count, selectors and constants tree. Keep the
source public-input mapping and retain exact target maps
for the conditional extraction theorem. Register new
terminal verifier data and packet package ID after the
last child changes. [Bridge recursive builder](plonky2_bridge/src/recursion.rs)
· [Submission envelope](plonky2_bridge/src/submission.rs).

The currently supported quantitative result for the frozen
inner geometry is the conditional 55.27-bit coefficient sum
before adaptive counts and instantiation losses. The
stronger affine terminal coefficient does not raise that
inner bound. The next implementation milestone is a
new three-repetition full-chain registration with measured
child proof widths and parent degree bits. Then price the
independent and affine FRI variants separately against the
terminal row and packet budgets.
