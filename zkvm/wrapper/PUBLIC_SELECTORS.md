# Direct evaluation of public selectors

The subsequent [full integration](DIRECT_SELECTORS_INTEGRATION.md) is complete:
verified submissions measure 145.27 and 145.30 KiB. This document records the
preceding evaluator experiment and its integration design.

The direct evaluator is practical on the registered ZisK wrapper circuit:
**2.014 ms for all five selectors**, with **3.21 MiB** of retained program and
scratch. Compilation takes **1.171 seconds** after the public circuit is loaded.
The implementation and measurements below establish an evaluator, not a new
wrapper proof. The accepted proof protocol and its 178.60–179.26 KiB submissions
remain unchanged.

The next integration should remove the five fixed selectors from the WHIR
source batch and evaluate them directly in the outer gate check. Existing
selector openings and terminal values account for **33,424 bytes** in each
measured compact proof. Subtracting those fields gives **145.96–146.62 KiB**;
this is component accounting, not an emitted-proof measurement or size bound.

## What the evaluator computes

The compiled gate is

\[
q_M AB+q_L A+q_R B+q_O C+q_C-I=0.
\]

Its five selector tables are the exact public columns constructed by
`Bridge::compile`, including the erasure of terms whose wires are `UNUSED`
and the zero padding from 8,983,395 active rows to \(N=2^{24}\) rows.
The evaluator consumes these compiled tables, not the raw row coefficients.

For a table \(q_j:\{0,1\}^{24}\to\mathbb F\) and a point
\(r\in\mathbb E^{24}\), where \(\mathbb F\) is Goldilocks and
\(\mathbb E=\mathbb F[u]/(u^2-7)\), it returns

\[
\widetilde q_j(r)=
\sum_{b\in\{0,1\}^{24}}q_j(b)
\prod_{i=0}^{23}\bigl(b_i r_i+(1-b_i)(1-r_i)\bigr).
\]

Coordinate zero represents the least-significant row bit, matching Hypercat.
Compilation starts with constants and combines adjacent subtrees using
\(v=(1-r_i)v_0+r_i v_1\). It interns identical child pairs at the same
coordinate, shares them across columns, and removes a node when both children
are identical. The result is a flat, topologically ordered program. Equality
of hash-map keys is exact; internal hash collisions do not identify unequal
subtrees.

Induction on each subtree proves that its value is the multilinear extension
of its original Boolean table. Sharing an identical subtree preserves its
value. Removing identical children is valid because their interpolation is
independent of that coordinate. This establishes exact arithmetic evaluation,
including points with coordinates zero or one. It adds no cryptographic
assumption or probabilistic soundness error.

The implementation uses no allocation, hashing or division during evaluation.
It takes caller-owned scratch and returns all five evaluations together.
Compilation is a linear scan with temporary hash tables and one reusable row-ID
array. A configurable slot limit rejects insufficiently compressible inputs;
there is no implicit dense fallback. The current compiler still requires the
dense public tables during registration or verifier-key loading.

## Measured cost and validation

All measurements were sequential on Peach, pinned to CPU 0, using the same
accepted circuit and compact-values source base. The probe reads only public
R1CS and profile data. It checks the R1CS identity and compiled relation digest.

| Measurement | Result |
|---|---:|
| Distinct base-field constants | 1,901 |
| Shared interpolation operations | 75,643 |
| Dense interpolation operations for five columns | 83,886,075 |
| Retained program allocation | 2,129,940 B |
| Evaluation scratch | 1,240,704 B |
| Dense selector tables | 671,088,640 B |
| Graph compilation | 1.171 s |
| All five evaluations, median of 128 points | 2.014 ms |
| Dense reference, median of three points | 852.322 ms |

The roughly 423-fold timing ratio compares selector evaluation only. The
existing verifier authenticates claimed selector values through the PCS; it
does not currently pay the 852-ms dense evaluation cost. This result therefore
establishes the cost of direct evaluation, not a 423-fold wrapper speedup.
The measurements use deterministic, varying extension-field points. They are
not end-to-end verifier timings or an adversarial cache benchmark.

All five outputs matched the dense evaluator at three extension-field points.
Nine Boolean-row checks cover ordinary rows, power-of-two boundaries, the last
active row, first padding row and final domain row. Unit tests independently
evaluate the equality-basis formula, exercise sharing across columns, preserve
coordinate identity when child pairs repeat, and reject invalid shapes and
slot budgets. All 24 adapter library tests passed on the final Linux source.

The probe process, including public circuit construction, compilation and dense
cross-checks, took 7.69 seconds and peaked at 3,135,456 KiB RSS. This peak is not
the steady-state evaluator footprint. It includes the dense circuit structures.

## Where the protocol must change

The current `ZkHyperPlonk` prover transmits five `public_gate_evaluations` and
opens them alongside the three masked witness evaluations. The verifier uses
those claimed selector values in its deferred gate-terminal callback, then
authenticates them in the mixed PCS opening. The source groups are `[3, 5]`.

The proposed direct-selector mode should instead:

1. Compile the evaluator from the registered circuit and bind the mode and
   circuit identity into the verifier key and transcript before any challenge.
2. Evaluate all five selectors at the row point supplied to the deferred
   gate-terminal callback. Use these values in the gate expression, replacing
   the proof's claimed selector values. The prover can use the same evaluator
   for its terminal values; its gate sumcheck still includes the selector tables.
3. Supply only the three witness polynomials and their commitment to the PCS.
   Remove the five public claims. Keep the three witness private claims and
   both sumcheck-mask claims, including their existing masks and covectors.
4. Define a distinct outer protocol/encoding mode without the five terminal
   values. Size opening buffers for three sources, and register the new profile.
   The old verifier remains the baseline for old proofs, not a verifier for the
   changed protocol.
5. Recompute the complete soundness/privacy ledger and produce a full proof
   with public-only verification and rejection tests.

This is not an extension of the compact-value codec alone. The graph evaluates
selector MLEs; it does not reconstruct the Reed–Solomon codeword leaves used by
the old PCS. Removing their openings requires removing their claims and source
polynomials from the batch.

The private claim count stays five while the total claim count drops from ten
to five. Initially retaining the current conservative capacity/query schedule
would isolate the protocol change from parameter tuning. Actual allocation and
soundness APIs must distinguish fixed gate columns from PCS source columns;
simply changing `FIXED_COLUMNS` would incorrectly change the gate relation.

## Binding and security obligations

The evaluator must be verifier-owned and compiled from authenticated public
circuit data. A prover-supplied program or unchecked vector of terminal values
is not an acceptable replacement. The adapter already authenticates the public
package, checks the pinned R1CS and relation digests, and absorbs the package ID
into the transcript. Preserve these checks.

At the reusable Hypercat API level, `zk_parameter_id` currently binds selector
contents through the fixed commitments; it does not separately hash the dense
fixed tables. Removing those commitments requires an explicit replacement
binding, such as a canonical selector-table digest in the key, along with a
direct-selector mode tag. Do not rely on callers to supply an unverified
evaluator digest. Construction must derive the evaluator and binding from the
same registered circuit. If an evaluator cache is loaded, authenticate it or
rebuild/check it against that circuit before accepting proofs.

Given this binding and exact evaluation, the gate terminal uses the intended
public polynomial value, so it no longer needs a PCS soundness term for that
value. The remaining masked witness and sumcheck obligations are unchanged in
purpose. This local argument does not certify the modified end-to-end protocol:
its source schedule, transcript framing, claim indexing, privacy rank conditions
and error union still need implementation review and ledger validation. The
existing baseline remains the conditional approximately 100.6-bit interactive
soundness profile with its existing privacy and Fiat–Shamir qualifications.

Integration tests must reject a changed registered selector, changed evaluator
binding, wrong mode, reordered columns, changed witness/mask data and malformed
wire encodings. Exercise both the exact direct evaluations and the public-only
verification path. Do not accept an arbitrary callback as a trusted selector
oracle.

## Communication accounting and next milestone

| Existing component attributable to selectors | Bytes per measured proof |
|---|---:|
| Five first-switch source value arrays | 17,920 |
| Their shared Merkle authentication siblings | 15,424 |
| Five outer terminal evaluations | 80 |
| **Total identified payload** | **33,424** |

These commitments reside in the registered key, so removing their roots is not
an additional per-proof saving. Framing, new authentication paths and any other
PCS-size changes are not included in this subtraction. New Fiat–Shamir
challenges will change path sharing. The arithmetic remainders of 149,464 and
150,136 bytes still exceed 128 KiB by 18,392 and 19,064 bytes.

Next: integrate the direct-selector mode in Hypercat using this evaluator,
retain the conservative schedule initially, then generate and verify a complete
wrapper proof. Only that run can replace the projection with a measured size
and show its effects on preprocessing, proving and verification latency.

The prototype lives in
[`adapter/src/public_selectors.rs`](adapter/src/public_selectors.rs), with the
public-circuit probe in
[`adapter/src/bin/selector_probe.rs`](adapter/src/bin/selector_probe.rs).
[Reproducible records](results/public-selectors/README.md) pin sources, inputs,
binary, timings and byte accounting. No protocol changes, commits or pushes were
made in this experiment.
