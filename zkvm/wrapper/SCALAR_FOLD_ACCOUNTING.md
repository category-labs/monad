# Scalar folding: ticket repair is insufficient for native ZK

The baseline needs a broader accounting repair before we choose new parameters.
Tickets before every scalar fold challenge address the late-message branching
identified in `BCHKS_MULTILINEAR_TRANSFER.md`. They do not cover the earlier
mask-combining challenge, and the coordinate-only calculation omits decoding
lists for the carried masks.

**No profile from this experiment is certified. No production ticket schedule
was changed.** The 124.95-KiB figure below is a partial byte projection, not a
100-bit proof target. Canopy remains shelved.

Follow-up: [the construction comparison](NATIVE_ZK_MASK_COMPARISON.md) prices
a conservative unique-decoding mask fallback and the November migration's
structural deltas. It also identifies a separate [private-mask disclosure](PRIVATE_MASK_HANDOFF_LEAK.md)
in the current outer handoff, which grinding cannot repair.

## The conditional scalar statement

Fix a transcript prefix immediately before one scalar challenge. In the ideal
commitment model this fixes the parent columns, masks, and sumcheck wire. Let
`C` be the column RS code, with length `n`, strict degree bound `d`, and rate
`rho=d/n`. Let `Q` be the challenge-field size. All degree calculations must
include the encoding randomness.

A physical block folds `A=2^s` columns. Before coordinate `j`, there are
`v=A/2^(j-1)` parent columns and `w=v/2` child columns. The child in each pair is
`(1-r)*low+r*high`, for a fresh uniform `r` in the interactive experiment.

Suppose scalar affine MCA for `C` has error `beta` at agreement `a`. For each
child pair, MCA holds except on a set of challenges of density at most `beta`.
A union bound over the `w` pairs gives interleaved MCA error at most `w*beta`.
On the complement, a common agreement set for the child vector lifts to that
same set for every parent column. Thus the conditional bound is valid after
each fixed history, even though the next sumcheck wire depends on prior coins.

This is a per-coordinate bound. The earlier `s*beta` tensor-product result
concerns a fixed block and an independently uniform challenge vector; it does
not justify discounting an adaptive block with only its first ticket.

For Johnson parameters the experiment uses BCHKS25 Theorem 4.6 with `M=1`,
followed by the invertible change `(1,r)` to `(1-r,r)`. For capacity parameters
it assumes a WHIR-style capacity MCA bound with constants one on the selected
RS domains. Ordinary correlated agreement alone is insufficient. The assumed
scalar expression is

    beta = d / ((a-rho) * rho^2 * Q).

These capacity parameters are an explicit hypothesis, not a BCHKS25 theorem.

## What the native-ZK theorem additionally requires

The implementation's separate mask oracles match the February 25 version of
[Zero-Knowledge IOPPs for Constrained Interleaved Codes](https://eprint.iacr.org/2026/391).
Its Lemma 6.5 analyzes the following chronology:

    mask commitments, auxiliary target
    epsilon
    wire_1, r_1, ..., wire_s, r_s

Let `L_j` bound the decoding list of the parent interleaved main code before
coordinate `j`. Let `L_masks` bound the joint decoding list of all carried and
new mask oracles used by this sumcheck. Let `ell_zk` be the mask message length
in the paper's bound. Lemma 6.5 requires the local errors

    epsilon:       L_1 * L_masks / Q
    coordinate j:  epsilon_mca(C^w) + ell_zk * L_j * L_masks / Q.

For a fixed prefix, enumerate the candidate main and mask witnesses. Each
false algebraic identity has only a bounded number of roots in the next coin.
The union over those candidate witnesses produces the list factors. A mask
commitment fixes an oracle; it does not make the oracle's nearby-codeword
decoding list a singleton.

The code currently samples `epsilon` before entering the per-round hook in
`hypercat/src/iop/sumcheck/masked.rs`. Adding a ticket in that hook, even for
every coordinate, leaves `epsilon` ungrounded. A later ticket cannot be
retroactively assigned to this earlier bad transition without a separate
argument.

Theorem 9.10 also contains list factors in the OOD and code-switch
zero-evader errors. The executable hiding ledger retains transparent proximity
terms and adds several degree-over-field terms. This experiment does not
establish that those terms dominate the native-ZK theorem's expressions.
The preceding private opening reduction requires its own accounting too.

Hypercat groups masks of different dimensions and lengths. Translating the
paper's common mask code to those groups requires a joint-list argument. A
product of individual group bounds is a possible conservative starting point;
we have not proved or costed a satisfactory complete replacement ledger.

The November 16 revision changes the construction. Its Construction 6.4 uses
spare coordinates in the main encoding for masks, and Lemma 6.6 no longer has
the separate `L_masks` factor. It still has an initial list-dependent
combination event. Applying that revision would require a protocol change;
its theorem cannot silently certify the existing separate-mask implementation.

## What the coordinate-only experiment measured

The exporter reads actual hiding geometry from Hypercat. It leaves the existing
candidate generator and query counts unchanged. The Python screen reprices
scalar MCA and main-list sumcheck terms, but substitutes `L_masks=1` and omits
the `epsilon` event. Its remaining hiding and compiler terms are inherited.
The output names these results **partial projections** and gives every result
`native_zk_theorem_review.certified = false`.

There is also a concrete rate mismatch. For the pinned initial column:

    message coefficients        1,048,576
    occupied coefficients       1,048,602
    codeword length             8,388,608
    old selected agreement      0.12500060959054207
    occupied rate               0.12500309944152832

The old agreement is below the occupied rate. The screen moves the inherited
slack above the occupied rate and reprices affected query terms. This is a
parameter-analysis correction, not a runtime protocol change. A completed
proof must identify the exact code used by the extractor, including any
required restrictions on padding coefficients.

For the partial capacity calculation, the parent-list bound is

    L_j <= v*d / (rho*(a-rho)).

This is a deliberately loose bound under the stated capacity list hypothesis
on a scalar RS packing. The packing maps columns `p_j` to
`g(Y)=sum_j Y^j*p_j(Y^v)`. A common good row lifts to `v` scalar positions when
the domain has the required distinct roots. Applying this argument requires
checking that domain condition; the screen is conditional on it. It does not
claim that this is the best interleaved list bound. For Johnson, the screen
uses the alphabet-independent bound `1/(a^2-rho)`.

Even granting `L_masks=1`, this selected bound assigns the pinned initial
`epsilon` event only **80.3543 bits** before grinding. The later blocks give
87.3900, 89.5972, and 92.2288 bits. None of their current epsilon challenges
has a ticket. These are values of an optimistic accounting formula, **not
attacks, lower bounds on adversarial success, or upper bounds on actual
security**. A sharper theorem could change them.

The byte projections for a coordinate-ticket-only change are retained for
reproducibility:

| Partial profile | Extra nonce payload | Expected total submission |
| --- | ---: | ---: |
| Pinned capacity | 96 B | 127,953.51 B / 124.9546 KiB |
| Smallest capacity in this grid | 96 B | 126,491.50 B / 123.5269 KiB |
| Smallest Johnson in this grid | 80 B | 288,592.28 B / 281.8284 KiB |

These totals include the old submission model plus additional nonce payloads.
They are not emitted-proof measurements. The proposed encoding would bind a
fixed schedule in the parameter ID, so it needs no per-coordinate length tags.
It has not been implemented. Extra tickets for epsilon or other events, query
retuning, and mask-layout changes are absent from these totals.

For the pinned partial profile, the coordinate difficulties would be
`24/23/22/21`, `19/18/17/16`, `20/19/18/17`, and `20/19/18/17`.
The arithmetic predicts fewer candidate evaluations than the old four
24-bit fold tickets. That comparison excludes the missing repairs and is not
a performance forecast. We withdraw the preliminary claim that this schedule
establishes 100-bit security.

## Grinding and validation boundary

Under a fresh, domain-separated transcript-keyed ideal-cipher experiment, a
ticket checked immediately after a wire can charge the subsequent scalar
event to that exact prefix. The earlier AES accounting supplies the conditional
query coefficient used in the partial screen. It does not supply missing
algebraic bounds. The coefficient is not a claim of failure probability
`2^-100` after `2^100` adversarial queries. No QROM claim is made.

The regression fixture uses the actual masked sumcheck replay and AES nonce
checker. Reusing the old ticket after changing the fourth wire is rejected
when each coordinate has its own ticket. The earlier first-ticket-only
fixture still demonstrates late-message branching. These tests exercise the
transcript condition; they do not prove knowledge soundness or run a full PCS
proof with the proposed schedule.

Validation completed: both conditioning tests, ten targeted STIR soundness
tests, the exporter framing test, and six Python accounting checks. The last
checks also ensure that the pinned optimistic profile fails the native-ZK
certification gate. No full proof or benchmark was run for this change.

## Next implementation decision

Before changing the codec, enumerate every random transition of the existing
native-ZK protocol against Lemma 6.5 and Theorem 9.10, including the private
opening reduction. Derive joint mask-list bounds and price tickets at the
correct prefixes. Compare that complete repair with the November revision's
integrated-mask construction. Only then select a profile and run a full proof
against the independent verifier. The coordinate-only screen is insufficient
to choose between those paths.
