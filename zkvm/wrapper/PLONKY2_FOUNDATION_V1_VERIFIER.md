# Verifier correspondence for the affine, derived-fixed protocol

2026-12-08. This note connects both public verifier entry points in the
pinned `terminal_zk` backend to the acceptance predicate used in F3–F5.
It covers arbitrary proof inputs under a trusted well-formed registration,
not merely the saved honest packets. It changes no code or parameters.

All paths are relative to `plonky2/src/terminal_zk` in the backend pinned by
[the source manifest](results/plonky2-foundation-v1-source.json). Assume the
64-bit platform used by the preserved builds, specified field/hash/Rust
semantics, the foundation registration conditions, affine batching and
derived fixed columns. Hash idealization and failure probabilities are
those of F5–F6; the deterministic implications below do not require hash
collision resistance.

## 1. Acceptance predicate and entry points

For a registration C and external vector x, define V_math(C,x,p) to require:

1. Exactly the registered counts of public inputs, openings, FRI roots,
   queries and final coefficients; the expected initial/fold row widths.
2. The registered transcript schedule and bounded challenge samplers, a
   valid registered work index, and their derived query positions.
3. Fixed-column values obtained from C; authenticated private and fold rows
   under the packet's positioned roots, with the stated exact tree heights.
4. Both quotient identities for the gate/permutation residuals in F3.
5. Every initial batch-to-fold equality, every subsequent fold equality,
   and the final coefficient-polynomial evaluation at every query path.

These are the concrete algebraic checks underlying F4 acceptance, with
F5's transcript and authentication interface. Let V_struct be
`Verifier::verify`, and V_bytes be `Verifier::verify_bytes`. Successful
`Proof::from_bytes` is only decoding, not acceptance.

**Verifier theorem.** If V_struct(C,p,x) returns success, then
V_math(C,x,p) holds. If V_bytes(C,b,x) returns success, its deterministic
decoded proof p satisfies both V_struct(C,p,x) and V_math(C,x,p).

The theorem concerns successful returns. OOM, host termination and exposed
diagnostics are not silently converted into a security claim about service
availability or the prover's ZK failure interface.

## 2. Structured verification

`challenges` calls `prefix` and `finish_challenges` before any variable-width
opening slice is used by `verify_prepared`. The prefix checks parameters
and public arity, then absorbs registration digest, nonce, public vector
and wire root. It draws beta and gamma, absorbs the accumulator root,
draws the two base-field combination challenges, absorbs the quotient
root, and draws zeta outside H union D.

`finish_challenges` requires c+202 openings, s FRI roots, t queries, and
d_s final coefficients. It absorbs all openings before sampling the nine
affine batching triples and the final masking pair. For each FRI root it
absorbs that root before sampling the corresponding fold triples. It then
absorbs the final coefficients, verifies the work predicate and index bound,
absorbs the work index, and derives exactly t query positions. Group
coordinates and prefix encodings are those audited in F5. Thus subsequent
zip loops operate on equal-length collections, not attacker-selected
truncated lists.

In derived-fixed mode `validate_fixed` computes every fixed opening by
Horner evaluation of the immutable coefficient key and requires equality
to the proof's fixed-opening prefix. It sorts/deduplicates query indices,
evaluates each fixed column at the corresponding point, and restores the
original query order, including repetitions. Every supplied fixed row
must equal that result and have an empty path. There are at most t<=15
distinct indices, within the dispatch cases. No supplied fixed value is
accepted on the strength of metadata alone.

`verify_prepared` requires the packet public vector to equal x and to have
the registered arity. It evaluates the native H_m(x) and supplies that
digest to the gate equations. The opening slices are exactly the fixed
c+37 columns, 135 wires, ten accumulator coordinates, eighteen quotient
chunks and the final two shifted grand-product openings.

`algebra::eval_constraints` uses the same two-coordinate multiplication
law as F3: (a_0+a_1*theta)(b_0+b_1*theta), with theta^2 equal to the
registered quadratic nonresidue. Its product chunks have sizes 8,8,7,7,7.
The residual order is the two Z(1)=1 coordinates followed by the ten chunk
coordinates, followed by the filtered gate slots. `combine` Horner-combines
these residuals separately under the two base-field challenges. This is
precisely F3's polynomial combination, including both coordinates.

For each quotient, `reconstruct_quotient_with_overlap` starts at
T_7+zeta^(7h)*T_8 and takes seven Horner steps of size zeta^(n-h).
Expansion gives sum_{j=0}^7 zeta^(j(n-h))*T_j + zeta^(7n)*T_8.
The two required equalities are therefore exactly the registered residual
equalities C_l(zeta)=(zeta^n-1)T_l(zeta). No claim here substitutes honest
degree n-1 for the larger recovered degree used in F3.

## 3. Batch and fold checks

`fri::verify_queries` checks every initial width before batching and every
fold count/width before indexing it. Each authenticated initial path must
have height log2(N) and its index must be in range. `hash::verify` recomputes
the leaf with its full position context, then orders each sibling pair by
the index bit and hashes the parent with its level and position. Induction
on levels proves that successful return is the authentication predicate
used in F5. The derived fixed tree is skipped only after its values have
been reconstructed or checked by the private calling paths.

At an initial query, `batch_value` orders the raw columns as fixed, wires,
accumulators, quotient chunks. It excludes salts and takes the next two
quotient-tree coordinates as R(x). `affine::batch_value` follows these raw
values by all (f(x)-f(zeta))/(x-zeta) values and the two shifted Z-coordinate
differences. It pads with zeros to 512 words. The nine `reduce_values`
levels compute g+(u+nu*x)(f+theta*g) on adjacent pairs. The result is
R(x)+(u+nu*x)P(x) under the final independent pair, as in F1–F2.
The divisions are defined: x is in D, zeta is outside D, and g*D=D implies
g*zeta is outside D as well.

For a fold of arity r=2^b, write its current bit-reversed index as j*r+k
in a domain of size 2^L. Binary reversal gives

    rev_L(j*r+k) = rev_(L-b)(j) + 2^(L-b)*rev_b(k).

Therefore the block is one multiplicative r-point fiber, and multiplying
its k-th point by the inverse r-th root to power rev_b(k) recovers its
starting point. This is exactly the `start` calculation in
`affine::fold_value`. Reversing the block values into natural order and
applying the coset IFFT recovers its unique degree-below-r interpolation
coefficients. The affine reductions evaluate those coefficient words at
the child point y=x^r. This matches F1–F4's fold, not a powers-only FRI fold.

For each query the verifier requires that the fiber's k-th value equal
the previous batch/fold value, authenticates the entire fiber under that
round's root, computes the child value and updates index by shifting b
bits and point by taking the r-th power. Induction over rounds gives the
complete checked path. The last comparison evaluates exactly the d_s
transmitted coefficients by Horner at the resulting point. Since all t
paths are traversed, the native predicate is V_math, proving the first
part of the theorem.

## 4. Compact decoding cannot bypass these checks

The decoder's Reader checks bounds before taking bytes; all field elements
must use canonical u64 encodings, and extension values have exactly two
coordinates. Counts come from the trusted key, not packet length prefixes.
It checks public arity and the platform domain-width bound. It reads the
nonce, roots, transmitted openings, final coefficients and work, derives
the prefix, and fills the omitted fixed openings by evaluating C at zeta.
Only then does it complete the challenge transcript. Thus those derived
openings participate in exactly the same challenge computation as in
structured verification.

Groups are formed from transcript indices in sorted leaf order. Each is
nonempty and records every query assigned to that leaf. `read_frontier`
starts with one computed hash per opened leaf. At each level it reads a
sibling only when absent from the occupied nodes; after insertion every
occupied node has its sibling. Hashing each even/odd pair gives exactly
the next occupied parent set. This invariant makes the indexed sibling
lookups defined and the final root comparison the same one checked by
individual paths. The recorded levels reconstruct such a path for every
group. No collision assumption is needed for this deterministic fact.

For initial rows the decoder copies each decoded row/path to all queries
in its group and obtains fixed rows directly from C. For a folded row it
reads r-1 values and inserts the representative query's previously computed
value at the omitted position. It checks **every** query in that group
against its own expected position/value before extending its path. Thus
omission cannot discard the consistency test for another query sharing a
fiber. Induction over rounds supplies complete structured query objects.
The decoder finally rejects all trailing bytes.

`verify_bytes` then invokes `verify_prepared`, which checks the quotient
and final evaluations as well as all paths again. Re-running `challenges`
on this decoded object produces the identical prefix and challenges;
`validate_fixed` also succeeds because its rows/openings were constructed
from C. Hence the same object passes `verify`, proving the second part
of the verifier theorem.

This is not an assertion that every accepted structured proof has one
canonical encoding without hash assumptions. `to_bytes` also requires
duplicate-query consistency. Honest proofs have that property, and the
grouping/frontier invariants show their encode/decode round trip. For
soundness the implication from accepted bytes to V_math is sufficient.

## 5. Remaining implementation boundary

The two acceptance entry points are connected to the mathematical
predicate above. `from_bytes` is deliberately excluded as an acceptance
API: it does not on its own check the quotient and final identities.

The [packet boundary](PLONKY2_FOUNDATION_V1_PACKET_INTERFACE.md) maps normal
native errors to one public failure result. Its pathwise proof establishes
F6's interface for permitted invocations. Its observation restrictions
remain necessary; timing and resource failure remain outside the experiment.

The worked foundation registration is authenticated. Full ZisK registration,
its entry-point integration and the concrete numerical PI bound remain open.
Section 6 establishes the honest algorithm correspondence under the existing
entropy and caller premises. The [compiler projection](PLONKY2_FOUNDATION_V1_COMPILER.md)
is proved, but the preserved stock compiler entry point is not yet wired
to this prover. Neither successful byte verification nor this note alone
closes the implemented first-layer security claim.

## 6. Honest prover correspondence and its aborts

**Prover lemma.** For a satisfying assignment and the caller/masking
interface established by the builder and compiler lemmas, `Prover::prove`
followed by successful `Proof::to_bytes` has the packet distribution of
the honest F6 algorithm, under ideal private entropy and the external RO.
Its cryptographic failures are the denominator, bounded challenge-sampling,
and bounded work events already counted there. Publishing their detailed
Rust errors is not part of this distribution statement: the public failure
result must be the single symbol stipulated in Section 5.

**Proof.** `prove` samples the 256-bit nonce before witness generation and
after the caller supplies its witness. The masking generators produce the
32 independent ordinary rows and 240 shared pairs established by the
builder lemma. Interpolation of the resulting wire columns gives exactly
their degree-below-n polynomials. `polynomial_tree` evaluates these on D,
puts rows in bit-reversed order, and salts each leaf with four independent
uniform F elements. The wire root is absorbed before beta and gamma.

`algebra::accumulators` computes the same five numerator/denominator chunk
products as the verifier, rejects a zero denominator, and starts z=1.
Before each chunk update it writes the two coordinates of the current z
into the corresponding column. Induction over the row-major chunk order
gives Z and the four partial products of F3–F6. Copy consistency makes the
total numerator and denominator products equal, so the final z=1 assertion
cannot introduce another honest failure outside the denominator event.
The interpolated ten columns are salted and committed before the two
combination challenges.

For the quotient, the same combined residual vanishes on H. Its degree
is at most 9(n-1), so division by X^n-1 yields degree at most 8n-9.
`quotient_polynomials` evaluates that residual on a disjoint coset of size
8n and multiplies by the zero-polynomial inverse. Its next-row offset is
eight entries, which multiplies the evaluation point by the order-n
generator. The resulting 8n evaluations determine the quotient uniquely;
coset IFFT therefore returns the exact quotient, and its checked length
bound of 8n-8 cannot fail for a satisfying trace. This uses the matched
native/packed gate evaluations proved for the selected gate set.

For each quotient, let o_i be its nine offsets and M_i the eight newly
sampled degree-below-h masks. `quotient_chunks_with_masks` first splits
coefficients into the adjacent intervals [o_i,o_(i+1)), ending at 8n.
The interval lengths are n-h, except for the penultimate length 7h and
last length n. It then adds X^(o_(i+1)-o_i)*M_i to chunk i and subtracts
M_i from chunk i+1. Both contributions cancel after weighting the chunks
by X^o_i. The first seven mask insertions end at degree n-1; the last
ends below 8h<=n. Thus reconstruction and chunk degree bounds hold for
every mask value. The two quotients use distinct independent 8h-element
mask samples, exactly the kernels analyzed in F6.

The prover appends two independent length-d_0 F coefficient vectors.
Together they are a uniform R in K[X] of degree below d_0. They share the
salted quotient tree but are excluded from the DEEP openings. This tree
is absorbed before zeta. The actual opening order is the raw-column order
in Section 3, followed by both Z coordinates at g*zeta.

The affine prover forms exact polynomial divided differences by synthetic
division. Its openings were evaluated from those same polynomials, so the
remainder assertions hold. `combine_polynomials` implements the coefficient
identity g+(u+nu*X)(f+theta*g): the previous mixed coefficient contributes
the shifted nu term, including the appended leading coefficient. The
pending-level reducer consumes adjacent words in order, implementing the
same binary tree as `reduce_values`. The final two coefficient additions
give R+(u+nu*X)P. The F1 schedule accommodates the resulting degree.

At each FRI stage `fri::commit` evaluates the current polynomial on its
registered coset, groups its bit-reversed values into fibers, and absorbs
the fiber-tree root before drawing the fold triple vector. Splitting
coefficients by their exponent modulo the arity produces the coefficient
words whose fiber interpolation is proved in Section 3. Reducing these
words gives the matching child polynomial and prescribed strict degree.
Induction proves agreement of every honest queried path and the final
polynomial. FRI trees are unsalted as specified by F6.

The final coefficients precede grinding in the transcript. `grind` scans
indices from zero to 128*2^w-1 and returns the first successful index or
failure. It is neither an unbounded search nor a programmed work success.
The absorbed successful index determines the same query positions as in
the verifier. Initial and FRI rows/paths are read from the committed trees;
fixed rows come from the immutable coefficient key. Duplicate query groups
are therefore consistent and pass the encoder's extra checks.

For private randomness, field `rand_vec` uses independent `OsRng` sampling
in [0,q). `salt_rows` consumes disjoint eight-byte entropy words and rejects
words >=q, giving independent uniform salts under ideal entropy. Reverse
row expansion preserves unread field values and changes only their storage
positions. The code has no cryptographic salt-rejection cutoff. OS failures
and finite-memory execution are excluded by the existing experiment, not
assigned probability zero in a real deployment.

Consequently, outside denominator failure, all honest algebraic assertions
hold. The remaining cryptographic early returns are the bounded transcript
samplers and work search already modeled in F5–F6. This proves distribution
correspondence, including those failure events, with the stated public
failure-symbol boundary. It does not replace that boundary with the raw
Rust error interface or claim side-channel security.
