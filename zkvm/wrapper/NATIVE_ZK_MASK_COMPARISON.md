# Choosing the native-ZK mask construction

For a small-proof implementation, prioritize a prototype of the November
integrated-mask construction. Keep the existing implementation as the control.
Do not spend the next implementation phase merely adding coordinate tickets:
that leaves substantial native-ZK errors unaccounted for.

**Additional privacy finding:** the current private-linear handoff puts the
three terminal witness masks in publicly emitted high-degree coefficients of
its last reduction round. The [source-level derivation](PRIVATE_MASK_HANDOFF_LEAK.md)
shows how this exposes the unmasked terminal evaluations. The current control
must not be treated as a privacy-qualified baseline. Separating private
auxiliary data from sumcheck randomness is the first migration requirement.

This comparison identifies the full round-error expressions and the main
implementation boundaries. It does **not** finish a security proof for either
Hypercat instantiation. The cost model reproduces the current mask components
and prices one conservative repair. It does not assign a final size or a
100-bit security label to the new construction.

## 1. The existing construction needs more than tickets

Fix an interactive history and its committed oracles. Let `F` be the challenge
field, `Q=|F|`, and let agreement thresholds specify nearby codeword lists.
Use `L(v)` for the list bound on a `v`-column main code. Use `M(S)` for the joint
list bound on the live mask groups `S`. Write `a` for main agreement,
`beta(v)` for interleaved main MCA error, and `z_ood`, `z_batch` for the OOD
and batching zero-evader errors.

The February paper supplies the following errors. These are local RBR errors,
not an instruction to sum or maximize them without fixing the compiler.

| Transition | Required local error |
| --- | --- |
| Mask-combining epsilon | `L(A) M(S) / Q` |
| Scalar fold `j`, parent width `v`, child width `v/2` | `beta(v/2) + ell_zk L(v) M(S)/Q` |
| Code-switch OOD | `(L_destination M(new_switch_mask))^2 z_ood / 2` |
| Source queries | `a^t` |
| Constraint batching | `L_destination M(all_live_masks) z_batch` |
| Base-case gamma | `beta_main + beta_masks + L_main_pair M(carried_and_fresh_masks)/Q` |
| Base-case spot checks | Main and mask agreement powers, with the appropriate common-query or union analysis |

Sources: February Lemma 6.5, Theorem 9.10, and Theorem 10.2 of
[ePrint 2026/391](https://eprint.iacr.org/2026/391).
The exact snapshot and its hash are recorded with the earlier scalar audit.

The code has additional entry obligations: batching the outer private claims,
the 24-round private opening reduction, and its handoff to the first physical
fold. Those need an explicit candidate-witness invariant. They are not covered
by substituting the physical fold's width into Lemma 6.5.

### Actual transcript locations

| Code location | What is fixed before the next coin | Existing ticket |
| --- | --- | --- |
| `zk/verifier.rs`, private claim challenge | Source commitments, private mask root, claims and covectors | None at this challenge |
| `iop/sumcheck/masked.rs`, `COMBINING_CHALLENGE_LABEL` | Mask oracle and auxiliary target | None |
| Same module, `ROUND_CHALLENGE_LABEL` | Current scalar wire | First physical coordinate only; none in the private reduction |
| `zk/verifier.rs`, switch OOD sampling | Destination and switch-mask roots | None before OOD |
| `verify_first_source_openings` / later source openings | OOD answers | Query ticket |
| `whir-zk/round/constraint-challenge` | Authenticated query values | Earlier query ticket; joint coverage must be justified |
| `zk/base_case.rs`, `whir-zk/base-case/gamma` | Fresh roots and blind claim | None |
| Base-case spot-check derivation | Blinded message/seed reveals | Query ticket |

An earlier ticket can sometimes cover multiple coins when intervening replies
are fixed authenticated oracle values. That requires a joint bad-event proof.
A genuinely new prover wire permits new branches and cannot inherit a ticket
merely because it belongs to the same physical block.

### Heterogeneous mask lists

For separate groups with potentially different domains and agreement sets,

    M(S) <= product_{g in S} L_g

is a valid conservative bound: every joint candidate projects into each
individual list. No independence assumption is needed. Future constraints may
reduce this bound, but such a reduction needs a proof.

Applying the old capacity-list formula to the pinned geometry gives log2 mask
product bounds of `67.45, 129.91, 191.84, 253.34` at the four physical folds.
The initial epsilon formula then has only 12.90 bits; later formulas exceed
one and are vacuous. This is a failure of these bounds, not an attack or a
lower bound on true list sizes. The calculation retains the earlier capacity
and scalar-packing domain assumptions and uses dyadic padded lane widths.

Increasing AES difficulty alone cannot rescue these formulas. In the existing
classical ideal-cipher accounting, at total query budget `T=2^100`, the
per-query coefficient includes approximately `delta / 2^30`, independently
of the difficulty. A 100-bit coefficient therefore needs a usable raw
`delta` of roughly `2^-70` or smaller. This observation concerns that bound;
it is not a claim about an attack on AES or the proof system.

## 2. A conservative repair exists, but is large

One way to remove the mask list products is to analyze every mask within its
unique-decoding radius. For an RS code of length `n` and strict degree `d`, set

    a_mask = (1+(d-1)/n)/2 + 1/n.

Two candidates at this agreement would coincide on more than `d-1` positions,
so each list contains at most one codeword. This applies to a lane vector too:
one differing lane already has the RS distance. It does not eliminate MCA,
main-list factors, or the earlier ungrounded transitions.

The reproducible screen leaves the main layout fixed. It increases the mask
query budget and the corresponding privacy randomness together. It chooses
the smallest common query count making

    sum_g a_mask,g^t * 2^-26 <= 2^-104.

The result is **82 mask queries**, compared with seven in the pinned profile.
The extra margin is allocated only to this union, not to the complete proof.

| Quantity | Current layout | Unique-decoding mask screen |
| --- | ---: | ---: |
| Mask queries | 7 | 82 |
| Mask reveals + compact values + sibling digests | 49,974.79 B | 413,721.07 B |
| Submission subtotal | 127,857.51 B | 491,603.80 B / 480.08 KiB |

The latter subtotal precedes new epsilon/base-gamma tickets and the remaining
repairs. The model respects the separate fresh tree for group zero, the paired
trees for later groups, actual widths for coefficient reveals, padded widths
for leaf values, and the larger RS capacity needed for privacy randomness.
It also leaves the private-mask disclosure unchanged. It prices a soundness
fallback, not a secure complete wrapper.

This is a deliberately conservative fallback, **not an optimum or a lower
bound on repairs of the old design**. A common-domain/common-query mask layout
could permit a single joint list bound instead of a product. Mixed main-capacity
and mask-Johnson parameters are another possibility. Either needs a new
composition and query analysis; the present independent group layout does not
inherit those improvements automatically.

## 3. What November changes

In the November 16 revision, Construction 6.4 puts sumcheck masks in spare
coordinates of the main encoding. The message, mask, and remaining random
seed are one encoded object. After folding, the mask becomes constrained
auxiliary data; Construction 9.9 re-encodes that data and the folded seed with
fresh randomness for the next stage.

For a field instantiation with quadratic round polynomials, choose `d_s=3`.
Then there are `p=d_s-1=2` spare coordinates per column. For `k` fold bits,
sample `sigma_0,...,sigma_k` in `F^2` and define

    s_hat_e(X) = sum_{i=0}^k sigma_{i,e} product_{h=i+1}^k X_h,
    U(X) = s_hat_0(X) + s_hat_1(X) sum_h X_h.

The encoded mask of Boolean column `b` is
`(s_hat_0(b), s_hat_1(b))`. Folding those coordinates gives
`(s_hat_0(r), s_hat_1(r))`. Therefore the final mask contribution is a public
linear form on the folded encoded mask. It is carried privately rather than
opened through a separate mask tree. Lemma 6.2 supplies the transcript
surjectivity needed for masking; Definition 3.25 requires the remaining seed
to hide both message and mask under the allowed queries.

Theorems 9.12 and 10.2 require the following errors:

| Transition | November field instantiation |
| --- | --- |
| Epsilon | `L(A)/Q` |
| Scalar fold | `beta(v/2) + (d_s-1)L(v)/Q` |
| OOD | `L_destination^2 z_ood / 2` |
| Queries and constraint batching | `a^t + L_destination z_batch` |
| Base-case gamma | `beta_main + L_main_pair/Q` |
| Base-case spot checks | `a_terminal^t` |

Here the polynomial identity bound is `(d_s-1)/Q` for degree less than `d_s`.
These formulas still require correct degree/rate choices, per-prefix grinding
placement, and the Fiat-Shamir/commitment assumptions. They remove the mask
list products; they do not remove all list factors or all grinding.

For main length `ell_i`, auxiliary length `a_i`, seed length `r_i`, and fresh
OOD padding `r_ood,i`, the paper's next-stage layout obeys

    A_next * ell_next = ell_i,
    A_next * a_next = a_i + p_i + r_i + r_ood,i.

Padding and any zero restrictions must be included explicitly in our layout.
Using the old main-only message dimensions would omit carried data. Fresh
output of each code switch is part of the HVZK composition argument.

## 4. Two integration boundaries control the actual saving

### Extension-field masks and 8-byte sources

Our first source commitment stores three Goldilocks polynomials using 8-byte
symbols. Subsequent arithmetic and masks use the quadratic extension, with
16-byte symbols. A direct all-extension instantiation of the November theorem
is straightforward at this field boundary but doubles initial codeword bytes
from **3 GiB to 6 GiB** at the same geometry. Its first source openings gain
**9,983.99 bytes**, or about 9.75 KiB. This excludes scratch and trees.

Simply putting base-field masks into an extension-field sumcheck is not a
generic solution. For example, let `q=epsilon*c+u`, where `c,u` are in the base
field and `epsilon=epsilon_0+epsilon_1*z` has nonzero `epsilon_1`. The extension
coordinate of `q` reveals `c` as `q_1/epsilon_1`. Full extension-field masking
or a proved alternative is necessary.

This does not prove that doubling storage is unavoidable. Several independently
masked base sources could span extension masks under suitable batching, or a
specialized encoding could separate components. Such an adapter must establish
mask rank, exceptional-challenge handling, fresh inputs, and extraction.
The published theorem alone does not establish our mixed-field adapter.

### The outer private claims

The first mask group is not disposable PCS overhead. The wrapper puts **659
extension-field private outer values** into it. `zk_snark.rs` samples these
values, commits the private pool, runs the outer protocol, and then opens
private linear claims against that commitment. The general opening reduction
uses 24 rounds with 28 mask coefficients, contributing **10,368 wire bytes**.

There is a useful application-specific opportunity: the actual wrapper passes
one row point. Both mask-only anchor claims and the witness claims use point
index zero; `write_outer_claim_terms` assigns zero main weight to the anchors.
Thus the outer relation can be expressed as a linear constraint on main data
plus an auxiliary private vector. The November theorem supports such auxiliary
forms. This makes a dedicated common-point private interface worth designing.

The existing `fused_common_point` API does not do this: it accepts ordinary
evaluation claims, not these privately masked linear relations. A migration
must bind the private pool before its first outer use and preserve the exact
linear relation when batching sources. Sampling the pool before a combined
witness commitment is possible; equating that commitment with the old private
root is not. In particular, arbitrary auxiliary data in other batched sources
must not be allowed to cancel the intended private pool.

If all masks migrate, current mask authentication and coefficient reveals
offer **48.80 KiB of gross savings**. The direct extension-field opening cost
uses 9.75 KiB of that. Removing the private reduction could save another
10.125 KiB, but requires the new interface and proof. These are separate
structural deltas, not additive promises of a final proof size. New auxiliary
layout, rates, queries, commitment structure, and tickets remain to be priced.

## 5. Implementation choice and next milestone

Use the November construction for the next isolated native-PCS prototype.
Start over the extension field, with one committed main vector and explicit
auxiliary data. That is a direct theorem specialization and gives a reference
for later mixed-field optimization. Keep it separate from the current
registration until the outer interface and complete accounting are proved.

Reusable components include field arithmetic, FFT/RS kernels, Merkle trees,
transcript framing, AES ticket generation, and much of the fold arithmetic.
The new work is concrete:

1. Encode the structured masks and independent seeds; expose a typed main,
   auxiliary, mask, and seed layout.
2. Implement the new mask polynomial and carry its final covector through
   sumcheck. Add hooks for epsilon as well as each scalar challenge.
3. Re-encode the complete folded witness at code switches, including the seed
   and fresh OOD padding. Replace the growing mask-group state.
4. Implement the main-only terminal blind, including its gamma accounting.
5. Derive every RBR event from actual geometry; bind the entire ticket schedule
   into a new parameter ID and codec.
6. Design the private common-point outer handoff, then decide whether to retain
   8-byte sources through a separately proved adapter.

The next milestone should be a small **two-stage extension-field IOP** with
auxiliary data, independent prover/verifier replay, and a complete event ledger.
It should test mask-transcript rank and fresh-input requirements as well as
acceptance. A full wrapper proof-size target should follow that milestone.
The auxiliary data must include a separate private pool; it must not be reused
as the structured sumcheck mask. This boundary is required by the disclosure
found during the comparison.

## Reproduction and limits

Run `python zkvm/wrapper/tools/compare_native_zk_masks.py` and the matching
`test_native_zk_mask_comparison.py` unittest from the monad repository. Results
are in `results/native-zk-mask-comparison/comparison.json`. The cost model
reproduces the current mask total within `1e-5` bytes, and the Merkle-frontier
formula is checked against exhaustive small query tuples.

No production prover, verifier, parameter registration, or codec changed in
this comparison. No benchmark or full proof was run. The results support an
implementation direction, not a finished proof of the current or new wrapper.
