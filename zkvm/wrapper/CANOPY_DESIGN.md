# Canopy feasibility and communication budget

Investigation date: 2026-12-02. The existing conditional full-rate assumption
remains the working assumption. This note changes no proof profile or default.

The [retuned standalone cap experiment](results/canopy-tuned/README.md)
is implemented and verified. Its best all-tree profile projects to
187.07 KiB, down from the original
prototype's 503.19 KiB, but still larger than the existing 124.20 KiB wrapper.
The complete-size figures for both cap experiments are projections from
verified standalone proofs, not integrated Zisk proof measurements.

With four retained Merkle levels above each leaf, the current geometry offers
**43.35 KiB of expected path savings**. A complete 100 KiB submission then
permits **18.49 KiB of additional protocol data**. That budget must cover every
cap commitment, opening, reduction, mask, and serialization change. It remains
a target for a different integration, not a result achieved here.

## Evidence and baseline

The authors' repository is
[randomshuffle/canopy-system](https://github.com/randomshuffle/canopy-system),
pinned here to commit `912805679047e1a53fb1df6ed3af2b31674c12db`.
The [WHIR experiment guide](https://github.com/randomshuffle/canopy-system/blob/912805679047e1a53fb1df6ed3af2b31674c12db/experiments/whir/README.md)
describes a construction that batches the Canopy claim with the first WHIR
transition's output. It uses GF(2^256), additive RS, and no proof of work.
Its timing harness composes verified components; it does **not** serialize a
complete Canopy–WHIR argument. Those results are not measurements of our
Goldilocks hiding wrapper.

The primary construction code is
[`src/canopy.rs`](https://github.com/randomshuffle/canopy-system/blob/912805679047e1a53fb1df6ed3af2b31674c12db/src/canopy.rs).
`verify_bottom_and_reduce` reconstructs cap entries and produces a committed
sum-evaluation claim. Its output still requires a WHIR proof. The integrated
size model lives in
[`src/paper_experiments.rs`](https://github.com/randomshuffle/canopy-system/blob/912805679047e1a53fb1df6ed3af2b31674c12db/src/paper_experiments.rs).
I inspected these sources. The paper PDF at ePrint 2026/2790 returned HTTP 403;
this is an implementation-based mapping, not a check of its complete theorem.

Our inputs are the accepted AES-profile wire audit and the matching existing
shape projection. The [budget script](tools/canopy_budget.py) records their
hashes and checks that the schedule agrees with the current ledger.

| Component | First accepted submission |
|---|---:|
| Merkle sibling digests | 58.3125 KiB |
| Opened field values | 22.9063 KiB |
| Terminal messages and randomness | 21.1563 KiB |
| PCS sumcheck messages | 10.8750 KiB |
| Everything else, including outer proof | 10.9531 KiB |
| Complete submission | 124.2031 KiB |

The second submission is 124.7031 KiB. The existing expected-size model gives
124.8609 KiB, including 58.9704 KiB of Merkle siblings. All projections below
use that expected baseline, not the smaller of two observed samples.

The baseline already deduplicates Merkle paths. The three source columns
share a tree; most carried/fresh masks also share a tree. These savings are
preserved and are not counted again.

## What the replacement proves

Fix a tree with N leaves and choose a bottom height h. Height zero denotes
the existing leaf hashes. Retaining h parent levels gives N/2^h cap digests.
Write their ordered vector as C. The prover encodes C into field elements,
commits to an RS encoding of that vector, and publishes the new cap commitment
at the original tree's commitment point.

After receiving leaf queries, the prover sends the existing leaf values and
only the sibling frontier below the cap. The verifier hashes these values
up h levels. It obtains claimed cap entries (i, c_i); those claims are not
authenticated until the cap protocol accepts.

For a Goldilocks implementation, split each 256-bit digest into four 63-bit
limbs and one 4-bit limb. Each limb is smaller than the Goldilocks prime.
The resulting map is injective and uses five base-field elements, or 40 bytes
in uncompressed field storage. Do not reduce four arbitrary u64 limbs modulo
the prime: that map is not injective. Five interleaved columns avoid padding
each digest to eight elements; a flat power-of-two message layout may not.

Let m_t be the encoded message for commitment t. Each reconstructed digest
provides five coordinate claims m_t[k] = a. Fix a canonical order of all such
claims. After absorbing the commitments, indices, claimed values, and bottom
paths, derive a fresh extension-field challenge gamma. The claims reduce to

    sum over e of gamma^e * m_{t_e}[k_e]
      = sum over e of gamma^e * a_e.

The cap protocol must prove this relation against the previously published
commitments, with the requisite code proximity/knowledge guarantees. The
claims refer to **message coordinates**. They are not automatically RS
codeword positions or polynomial evaluation claims. A sparse linear-form
interface avoids confusing these representations.

This is a candidate port interface, not a claim that the authors' theorem
already covers our five-limb encoding and hiding protocol. Neither the inner
proof nor the outer relation needs to evaluate BLAKE3 as an arithmetic circuit:
the verifier hashes the short bottom paths directly.

## Complete communication accounting

For q independent uniform leaf draws, deduplicated before serialization, the
expected number of siblings in bottom height h is

    F(N,q,h) = sum for l=0,...,h-1 of
      (N/2^l) * [(1 - 2^l/N)^q - (1 - 2^(l+1)/N)^q].

A sibling appears precisely when its subtree has no queried leaf and its
sibling subtree has at least one. This is the sampling model already used by
Hypercat's size projector. It is an expectation, not a worst-case byte bound
or an assertion that a ground transcript has exactly random-looking size.

For selected trees T, define B_cap as **all net added bytes beyond replacing
their root digests and truncating their paths**. It includes cap-proof query
values and authentication paths, OOD answers, sumcheck/reduction messages,
terminal data, hiding data, extra roots and nonces, and framing. It also
includes any changes to outer messages or query counts required by the new
schedule. Replacing a 32-byte root by another 32-byte root has zero net cost.
If the implementation retains both roots, B_cap includes the extra root.

    S_new = S_baseline
            - sum_T 32 * F(N_t,q_t,log2(N_t))
            + sum_T 32 * F(N_t,q_t,h_t)
            + B_cap.

The selected trees consist of four main-oracle trees, one fresh-main tree,
eight carried-mask trees, and the separate fresh tree for mask group zero.
Their query counts sum to 125. Their leaf-domain logarithms are recorded in
[budget.json](results/canopy-budget/budget.json).

| Bottom height, all 14 trees | Retained paths | Submission before B_cap | B_cap budget for 100 KiB |
|---|---:|---:|---:|
| 2 | 7.81 KiB | 73.70 KiB | 26.30 KiB |
| 3 | 11.72 KiB | 77.61 KiB | 22.39 KiB |
| 4 | 15.62 KiB | 81.51 KiB | 18.49 KiB |
| 6 | 23.43 KiB | 89.32 KiB | 10.68 KiB |
| 8 | 31.20 KiB | 97.09 KiB | 2.91 KiB |
| 10 | 38.87 KiB | 104.76 KiB | Impossible with nonnegative B_cap |

These are budgets, not completed Canopy proof-size estimates. For example,
at height four, hypothetical all-in B_cap values of 8, 16, 24, and 32 KiB give
89.51, 97.51, 105.51, and 113.51 KiB submissions. None of those cap costs has
been demonstrated. The construction is smaller than the baseline precisely
when B_cap is below 43.35 KiB at this height. For a 112 KiB target, its budget
is 30.49 KiB.

Applying height four only to the initial source tree removes 10.92 KiB before
cap costs. Applying it to the four main trees removes 22.77 KiB. Neither
reaches 100 KiB while preserving other components, even with free cap proofs.
The mask trees offer another 18.31 KiB of gross savings and cannot be ignored
in an aggressive size design.

Short paths imply larger caps. Across all trees, height four gives 1,081,344
cap digests. Five Goldilocks limbs require 41.25 MiB for unencoded messages;
rate-1/16 encodings alone would require 660 MiB. These are storage arithmetic,
not a selected cap rate or a memory benchmark. Height two quadruples those
figures, and height eight divides them by sixteen. The original source
codewords can retain their existing storage geometry, but total prover storage
will change.

## Transcript and hiding requirements

1. Replace each original root at its existing commitment point. A cap root
   published only after its leaf queries would not bind the oracle in time.
   Commitments made in different rounds cannot simply become one late root.
2. Preserve the original query schedule while evaluating the first candidate.
   Shortening paths need not expose additional original codeword rows.
3. Absorb every reconstructed cap claim before its aggregation challenge.
   A final batched proof may discharge claims accumulated over earlier rounds,
   but all referenced commitments must already be bound.
4. Prove coordinate consistency and proximity together. Proximity alone says
   nothing about whether the bottom paths reached the committed cap entries.
5. Establish hiding for the extra cap transcript. **Unopened cap digests are
   witness-derived data, not public inputs merely because they are hashes.**
   Plain WHIR linear combinations of these digests are not automatically
   covered by the current ZK argument. An inner hiding PCS is one route;
   a direct simulator for Canopy applied to the masked oracle is another.
   Both need composition analysis, including the replaced commitment phase.
6. Bind the cap heights, injective encoding, domains, batching order, and
   algorithm identity in a new parameter/profile ID. This is a new proof
   protocol requiring reproving, not a lossless codec for existing proofs.

The current ledger's conditional coefficient is 2^-100.4333279679. If its
terms remain unchanged, an added cap coefficient must be at most
2^-101.9464800683 to preserve a 100-bit combined coefficient. A sensible
initial cap budget is **104 bits in aggregate**, including cap batching and
all cap-proof algebraic errors. Union with the existing coefficient then
gives about 100.3164 bits. This arithmetic is conditional on an applicable
composition/Fiat–Shamir analysis; it does not supply that analysis. The
authentication and privacy ledgers must also be updated.

## Reuse and missing implementation

| Area | Existing foundation | Required work |
|---|---|---|
| Bottom paths | `hypercat/src/merkle.rs` has pruned multiproof generation and verification | Stop at a specified layer; return indexed reconstructed cap digests; enforce exact frontier consumption |
| Cap arithmetic | Goldilocks RS, quadratic challenges, grouped commitments | Injective digest encoding and canonical coordinate claims |
| Cap reduction | WHIR opening reductions and private-linear hiding machinery | Batch sparse coordinate claims over heterogeneous lengths and commitments; account for every message |
| Integration | `pcs/whir/zk/prover.rs`, `verifier.rs`, `base_case.rs` | Replace authentication points without delaying commitments; discharge pending cap claims |
| Wire and parameters | Existing canonical codecs and parameter IDs | New cap opening type, profile identity, byte accounting, and rejection tests |
| Hiding | Current masked WHIR protocol | Simulator/composition argument for cap commitments and their additional disclosures |

The source code does not currently expose a general cap vector commitment.
Merkle compression traits alone cannot provide this interface: verification
must return a pending algebraic claim rather than only a root comparison.
Use an explicit compile-time authentication policy and caller-owned storage;
do not add dynamic dispatch or callbacks inside tree/folding loops.

There are two useful cap-field candidates. Goldilocks permits possible
sharing with the existing recursive algebra, but uses five limbs per digest.
Hypercat's additive B128 code permits an exact two-element representation,
using 32 bytes per digest. A separate binary cap proof would communicate
with the Goldilocks proof through digest claims and transcript binding, with
no non-native arithmetic. It cannot directly share a Goldilocks sumcheck.
Moreover, `pcs/whir/binary_zk.rs` is explicitly crate-private pending leakage
and simulator checks. It is a foundation to evaluate, not ready hiding code
to assume in the size estimate.

## Next implementation decision

The original standalone prototype used 70 polynomials and fold arity 16.
Its initial cap openings transmitted 245 KiB of field values. That cost is
specific to that layout, not a lower bound for cap authentication.

The generalized experiment in `adapter/src/canopy_tuned/` searches fold
arities 4, 8, and 16; packed and column digest layouts; uniform and aligned
cap cuts; and selected prefixes of the original tree sequence. It also
retunes source and mask code rates and the terminal dimension. The search
scores the projected complete wrapper, including the bottom paths left
behind. See `results/canopy-tuned/README.md` for the measured proofs and
search limits.

This substantially reduces the separate cap proof, but no searched profile
beats the existing wrapper. The selected profiles favor small caps and
retain most of the original authentication paths. A cheap cap proof is not
sufficient if obtaining it consumes the path savings.

Do not integrate this separate-proof construction into the default wrapper.
The joint-continuation investigation is recorded in
`CANOPY_JOINT_DESIGN.md`. It tests the authors' executable Bolt batching
path and models one shared continuation. For the pinned first-source cut,
only 586.45 expected bytes remain for all join costs. An illustrative
dedicated pad commitment exceeds that budget. The experimental masked-join
kernel is tested but is not an integrated proof protocol. The follow-up in
`CANOPY_SHARED_MASK.md` establishes the local shared-mask lemma and combines
it with native four-element digests for a modeled 1,378.33-byte saving.
Next resolve the cap reduction and mixed-source continuation security bound;
one extra joint query would consume that entire saving.
The height-four budgets of
30.49 KiB for a 112 KiB submission and 18.49 KiB for 100 KiB remain useful
acceptance criteria for a construction using that cut.

Validation performed here: the budget formula passed exhaustive small-tree
enumeration, including duplicate queries. Its full-height total reproduces
the pinned expected authentication bytes to within 10^-6 bytes. The separate
prototype report records subsequent executable validation. The default proof
profile and production verifier remain unchanged.
