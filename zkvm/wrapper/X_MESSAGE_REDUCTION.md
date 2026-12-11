# Avoiding work in flattened-variable messages

Measured December 1, 2026. Both complete proofs passed the unchanged accepted
verifier, including its rejection suite. Mean proving time fell from
**209.90 to 174.10 seconds**, saving **35.80 seconds per batch** (17.06%).
The targeted messages fell from **69.79 to 34.25 seconds**, a **2.04x speedup**.

| Complete wrapper measurement | Result |
|---|---:|
| Proof calls | 173.978 s / 174.220 s |
| Cold start to first written submission | 231.177 s |
| Cold process: setup, two proofs, writes, teardown | 407.50 s |
| Original verifier, verification alone | 3.617 s / 3.569 s |
| Original verifier, fresh process with normal verification | 19.42 s |
| Submission sizes | 289,876 / 290,356 bytes |
| Peak prover RSS | 44,717,572 KiB (42.65 GiB) |

Adding cold prover-to-submission time and the separately measured cold
verifier process gives **250.60 seconds**. This sum is not a single
orchestration measurement. The input ZisK witness already exists; timings
exclude generating the underlying ZisK proof. Both calls ran sequentially
on one pinned Ryzen 9 7950X core with boost disabled, internal timers enabled,
and no CPU sampler. These are individual calls, not benchmark medians.

Relative to the original 392.68-second baseline, the two integrated
optimizations together give a **2.26x speedup**. Proof format, security ledger
and persistent workspace requirements are unchanged. Fresh randomness can
change the exact proof size and package identity.

The complete wrapper previously spent 69.79 seconds computing the second
sumcheck's flattened-variable messages. Each row pair expanded seven affine
factors and multiplied the result by a row equality line. The optimized
Goldilocks-quadratic policy moves common factors outside the row loop and
expands only factors whose slope is nonzero.

## Exact polynomial transformation

Fix one flattened-variable round after both group variables have been bound.
All quantities below lie in the Goldilocks quadratic field. Let `z` index
the remaining Boolean coordinates, and let `T` denote the current variable.
The existing tables give affine polynomials

\[
\sigma_{b,z}(T)=u_{b,z}+v_{b,z}T,\qquad 0\le b<7.
\]

The bound alpha values `a_b` remain fixed throughout these rounds. Their
factors are

\[
\lambda_{b,z}(T)=(1-a_b)+(2a_b-1)\sigma_{b,z}(T).
\]

Let `beta` be the current equality coordinate. After previous bindings,
the equality table has the form

\[
E_z(T)=c_z\big((1-\beta)+(2\beta-1)T\big).
\]

Here `c_z` includes the group equality, all bound-coordinate contributions,
and the remaining Boolean equality weight. The round polynomial is

\[
R(T)=\sum_z E_z(T)\prod_{b=0}^{6}\lambda_{b,z}(T).
\]

For each `b`, define `s_b=2a_b-1`. If `s_b` is nonzero, define
`k_b=(1-a_b)/s_b`. Then

\[
\lambda_{b,z}(T)=s_b\big(u_{b,z}+k_b+v_{b,z}T\big).
\]

When `s_b=0`, the factor is the constant `1-a_b`. Let `B` contain the
indices with nonzero `s_b`, and define the common scale

\[
S=\prod_{b\in B}s_b\prod_{b\notin B}(1-a_b).
\]

The kernel also normalizes the equality line using a nonzero endpoint.
If `beta != 1`, it takes `w_z=E_z(0)` and
`L(T)=1+((2 beta-1)/(1-beta))T`. If `beta=1`, it takes `w_z=E_z(1)` and
`L(T)=T`. In both cases `E_z(T)=w_z L(T)`, even when `c_z=0`.
No inverse is evaluated at zero.

The kernel therefore computes

\[
A(T)=\sum_z w_z\prod_{b\in B}(u_{b,z}+k_b+v_{b,z}T),
\qquad R(T)=S L(T)A(T).
\]

Within each row, factors with `v_{b,z}=0` contribute to one scalar product.
Only nonconstant factors enter polynomial convolution. The implementation
uses fixed-size arrays and explicitly instantiated degrees through seven.
Normalization and final multiplication occur once per round. Tables remain
in their original representation, so binding and terminal evaluation use
the existing code.

`A` has degree at most seven, so `R` has degree at most eight. The wire
message omits the linear coefficient. The kernel still retains `A_1`, since
it contributes to `R_2`; it zeros all unused higher-degree message slots.
The flattened-variable folds proceed from the most significant coordinate
to the least significant coordinate.

This removes the two alpha-dependent field multiplications per factor per
row pair and the per-row equality-line convolution. Constant factors also
avoid scaling every polynomial coefficient individually. These are algebraic
operation savings; compiler optimization and memory traffic determine the
measured wall-time savings.

## Validation records

The focused tests compare all coefficients with the original expansion over
successive folds. They include beta endpoints, alpha equal to one-half, zero
equality prefixes, and a zero constant factor. The policy test checks actual
dispatch through every flattened-variable round.

The actual-index harness uses the checked 67,108,864-cell permutation and a
deterministic synthetic challenge set. It compares all 15 wire coefficients
in every one of the 26 rounds before folding the shared tables. This harness
does not generate a proof. Complete proof runs and original-verifier checks
are recorded separately in [results/x-message-full](results/x-message-full/).

All 26 actual-index messages matched, with total isolated reference and
candidate times of 66.276 and 34.352 seconds. The complete-proof profile is
the primary measurement because it includes actual transcript challenges
and production dispatch. It records 26 flattened-variable messages per proof.

All 24 focused MulPerm tests passed on Windows and Linux. The 22 adapter tests,
default-feature build check, and formatting check passed on Linux; the changed
Rust files also passed local formatting checks. The verifier executable's hash
was checked before and after verification. It accepted both proofs using only
public material and rejected changed statements, program keys, altered proofs,
malformed encodings and wrong registration. Positive replay afterward passed.
The security ledger matches the preceding accepted run byte for byte.

Local and remote audits checked all 793 baseline source files. Relative to
the preceding contraction overlay, this change modifies five files and adds
three files. The adapter, bindings, terminal evaluation and proof codec did
not change. All work remains uncommitted on `rindal/zisk-wapper`.

The follow-up [first-sumcheck reduction](FIRST_MESSAGE_REDUCTION.md) derives
the first sumcheck's permutation and mask expression, skips identity-only
pairs, and verifies two fresh complete proofs with the same accepted verifier.
