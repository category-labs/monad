# Avoiding work in first-sumcheck messages

Measured December 1, 2026. Both complete proofs passed the unchanged accepted
verifier and its rejection suite passed. Mean proving time fell from
**174.10 to 157.42 seconds**, saving **16.68 seconds per batch** (9.58%).
First-sumcheck message time fell from **47.09 to 29.31 seconds**.

| Complete wrapper measurement | Result |
|---|---:|
| Proof calls | 157.294 s / 157.545 s |
| Cold start to first written submission | 214.996 s |
| Cold process: setup, two proofs, writes, teardown | 374.64 s |
| Original verifier, verification alone | 3.613 s / 3.585 s |
| Original verifier, normal fresh process | 19.42 s |
| Submission sizes | 290,548 / 288,756 bytes |
| Peak prover RSS | 44,725,932 KiB (42.65 GiB) |

Cold prover-to-submission plus the separately measured normal cold verifier
process totals **234.42 seconds**. This sum is not a single orchestration
measurement. Timings exclude generating the underlying ZisK proof; its
verified witness is the input to this wrapper. Both calls ran sequentially
on one pinned Ryzen 9 7950X core with boost disabled and internal timers
enabled. No GPU or CPU sampler was used. Two calls are not benchmark medians.

The isolated actual-index comparison checked all 26 rounds. The original
permutation expansion took **25.086 seconds**. The balanced dense kernel took
**13.592 seconds**, and adding public identity skips reduced it to **8.446
seconds**. The combined speedup is **2.97x**. The cache skips **24,265,486 of
67,108,863 pair evaluations**, about 36.2%, across the rounds.

In complete proofs, the permutation component averaged **8.50 seconds**.
The unchanged gate component averaged **20.81 seconds**, accounting for the
rest of the 29.31-second first-message timer. The gate counter is nested;
do not add it to the first-message total. Previous profiles did not separate
these two components, so the isolated reference timing is not a measured
baseline for the gate component.

The cumulative speedup against the original 392.68-second run is **2.49x**.
The security ledger, mask policy, transcript and wire format are unchanged.
Fixed commitments use fresh randomness, so package identity and exact
authentication size can differ between runs.

The preceding complete run spent 47.09 seconds in first-sumcheck messages.
That timer includes both the permutation residual and gate composition.
This change optimizes the permutation component and measures gate composition
separately. The gate computation, masks, transcript and verifier are unchanged.

## Round polynomial

Fix a first-sumcheck round. Let `T` denote its variable and let `z` index the
remaining Boolean assignments. The four public product tables provide affine
polynomials `P_{g,z}(T)`, one for each group `g` in `{0,1,2,3}`. The public
equality table provides an affine polynomial `E_z(T)`.

Let `W_z(T)` be the witness polynomial written by the existing mask policy.
It is affine except in the first row-variable round, where it is quadratic.
The permutation component of the round polynomial is

\[
C(T)=\sum_z W_z(T)\left(\prod_{g=0}^{3}P_{g,z}(T)-E_z(T)\right).
\]

The gate policy adds its separate polynomial after the kernel computes `C`.
Skipping a zero permutation residual does not skip the gate computation.

## Identity-only pairs contribute zero

The public permutation is `sigma`, and the coordinate groups `J_g` partition
the flattened input bits. Before any folds, the group table is

\[
P_g(x)=\operatorname{eq}(\alpha_{J_g},\sigma(x)_{J_g})
\quad\text{for Boolean }x,
\]

where `alpha` is the transcript challenge. The full equality table represents
`eq(alpha,x)`. Call a live pair clean if every original Boolean cell represented
by either endpoint is fixed by `sigma`.

On the corresponding Boolean face, each group table equals
`eq(alpha_{J_g},x_{J_g})`. Its multilinear extension therefore agrees after
arbitrary bindings of the previous coordinates. Since the groups are disjoint,
the product of the four folded group polynomials is exactly `E_z(T)`.
The permutation residual is the zero polynomial for a clean pair. Its
contribution remains zero for every witness and every mask value.

Preprocessing marks a pair whenever a moved source cell projects to it.
At an active domain size `2^k`, a source projects to its lower `k-1` bits.
Each subsequent level is the bitwise OR of the preceding low and high halves.
The prover iterates only set bits. This cache depends solely on the public
permutation; neither its construction nor traversal inspects witness or mask
values. It adds **8,388,648 heap bytes** at the pinned domain size and is reused
across proofs. It is excluded from parameter hashing and proof encoding.

## Reduced arithmetic on the remaining pairs

The kernel multiplies the four affine factors in a balanced tree. For two
lines with coefficients `(a_0,a_1)` and `(b_0,b_1)`, it computes

\[
u_0=a_0b_0,\quad u_2=a_1b_1,\quad
u_1=(a_0+a_1)(b_0+b_1)-u_0-u_2.
\]

This gives their quadratic product with three field multiplications.
The two resulting quadratics are multiplied using six field multiplications.
Thus the four-factor product uses twelve multiplications, compared with
twenty in the source-level sequential expansion starting from one.

After subtracting `E_z` from coefficients zero and one, the kernel multiplies
by the witness polynomial. It selects the affine or quadratic path once per
round using public mask-schedule metadata. It computes only the transmitted
coefficients: degree zero and degrees two through five or six. The affine
path uses eight field multiplications; the quadratic path uses thirteen.
The intermediate residual coefficient of degree one is retained because it
contributes to higher transmitted coefficients.

All scratch arrays have fixed size. The convolution is explicitly unrolled;
there are no row-loop allocations or runtime callback wrappers. Binding and
terminal evaluation continue to use the existing tables and code. Higher
message slots remain zero until the existing gate policy adds its terms.
Operation counts describe the algebra, not a claim about compiler output.

## Validation and records

Focused tests compare the complete selected policy against the portable path
through successive folds. They cover nontrivial and identity permutations,
challenge endpoints, zero masks, the quadratic mask round, and gate addition.
The public support cache is checked against exhaustive small moved-cell subsets
and word-boundary cases. A separate test covers the ordinary degree-five
witness path.

The actual-index harness compares the original expansion, the balanced dense
kernel, and the kernel with public skips. It checks every coefficient in all
26 rounds using a deterministic synthetic witness and the production mask
schedule. It does not generate a proof or include the gate component.
The [records](results/first-message-full/) keep those timings separate from
the complete proof runs and acceptance by the original verifier.

All 28 focused MulPerm tests passed on Windows and Linux. The 22 adapter tests,
default-feature build check and adapter formatting check passed on Linux.
The changed Rust sources also passed local formatting checks. The original
verifier executable's hash was checked before and after the run. It accepted
both proofs using only public material and rejected changed statements,
program keys, proof mutations, malformed encodings and wrong registration.
Positive replay afterward succeeded, and the security ledger matches the
preceding accepted run byte for byte.

The local and remote source audits checked all 793 files in the original
profile base. The measured overlay contains 22 files, including the earlier
optimizations. This change adds three source/example files, modifies existing
kernel wiring and support preparation, and adds the gate profiling counter.
All work remains uncommitted on `rindal/zisk-wapper`.

Next, optimize the **20.81-second gate component**. Its composition scale is
common to every term and row but is currently applied repeatedly. The gate
terms also share an equality factor. Moving those common operations after
aggregation is a concrete opportunity to remove more work while retaining
the masked gate polynomial. This has not been implemented or measured here.
