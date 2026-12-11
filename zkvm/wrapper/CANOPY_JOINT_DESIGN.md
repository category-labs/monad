# Canopy with a shared hiding WHIR continuation

## Finding and implementation status

Follow-up: `CANOPY_SHARED_MASK.md` resolves the local shared-pad interface and
models native four-element digests. Together they project a 1,378.33-byte
saving on the same outer schedule. The dedicated-pad results below remain the
comparison case; the full mixed-source composition is still unproved.

The authors provide an implementation at [randomshuffle/canopy-system](https://github.com/randomshuffle/canopy-system), pinned here to `912805679047e1a53fb1df6ed3af2b31674c12db`. Their Bolt path implements alignment and batching into one WHIR continuation. This supplies a concrete integration reference, rather than just a cost formula.

Our first matched-continuation model saves only 586.45 bytes before join costs. A separate commitment for a fresh cross-term pad costs about 2.9 KiB. This construction therefore fails the size gate under the tested schedules. The result does not rule out amortized masks, other cuts, or another joint schedule.

Hypercat now contains an experimental, crate-private two-source masked-join kernel in `hypercat/src/pcs/whir/zk/canopy_join.rs`. It preserves the carried mask relation and binds both source roots, public forms, targets, code geometry, and the new pad commitment before deriving its challenge. Five tests pass. It is not connected to the production prover or verifier. No integrated Canopy wrapper proof was generated in this study.

## What the reference implements

The relevant pinned sources are:

- [`src/canopy.rs`](https://github.com/randomshuffle/canopy-system/blob/912805679047e1a53fb1df6ed3af2b31674c12db/src/canopy.rs): truncated authentication and reduction to cap coordinate claims.
- [`src/bolt_batching.rs`](https://github.com/randomshuffle/canopy-system/blob/912805679047e1a53fb1df6ed3af2b31674c12db/src/bolt_batching.rs): source alignment, cross evaluations, and a shared WHIR continuation.
- [`experiments/whir/README.md`](https://github.com/randomshuffle/canopy-system/blob/912805679047e1a53fb1df6ed3af2b31674c12db/experiments/whir/README.md): experiment definitions and limits of the combined benchmark.
- [`src/whir.rs`](https://github.com/randomshuffle/canopy-system/blob/912805679047e1a53fb1df6ed3af2b31674c12db/src/whir.rs): WHIR bridge and batched proof-size estimator.

`verify_bottom_and_reduce` returns a committed sparse-evaluation instance. It does not discharge the cap claim. In the Bolt path, `reduce_prover` aligns source dimensions. It commits each destination oracle before querying the previous oracle. `prove_batch` sends off-diagonal evaluations between source vectors and public linear forms, then invokes one shared proof. The verifier retains each original source authentication obligation.

The WHIR timing harness is a different artifact. It combines separately verified components and estimates a shared tail; it does not serialize one integrated Canopy-WHIR proof. Its batching estimator also must not be identified with the executable Bolt cross-evaluation matrix.

The paper's WHIR experiment uses GF(2^256), additive RS codes, 32-byte fields, and no proof of work. Its example outer rate is 1/2; its aligned tail rate is 1/8. Its cap-height convention counts scalar-vector levels. With width-eight rows, height four is one parent level above the row hash. Our height numbers count levels above row hashes.

Our setting uses Goldilocks source values, quadratic-extension challenges, existing hiding masks, full-rate conditional soundness accounting, and grinding at 24/26 bits. The first three source polynomials already share one Merkle frontier. These differences affect both the removable bytes and the cost of authenticating the cap. Their reported relative reduction cannot be applied to our entire wrapper size.

The paper is [Vector Commit-and-Reduce Schemes, ePrint 2026/2790](https://eprint.iacr.org/2026/2790). The PDF could not be retrieved during this study. Conclusions here come from the pinned executable source and documentation, not a completed audit of the paper's theorem statements.

## A masked two-source join

We need to join an outer claim and a cap claim without revealing an additional unmasked witness functional. Let K be the challenge field. Fix vectors f0,f1 and public covectors q0,q1 in K^n. Their commitments and the covectors must be fixed before the join challenge.

Let u denote the contribution of all previously committed masks. The two public targets satisfy

```
y0 = <f0,q0> + u
y1 = <f1,q1>.
```

The prover samples a fresh independent r from K and commits to it with a hiding commitment. The prover then sends

```
c = <f0,q1> + <f1,q0> + r.
```

After receiving these commitments and c, the verifier samples beta from K. Define

```
F = f0 + beta*f1
Q = q0 + beta*q1
Y = y0 + beta*c + beta^2*y1.
```

The residual obligation is

```
Y = <F,Q> + u + beta*r.
```

Expanding the inner product proves this identity. The carried mask contribution u remains live with coefficient one. The new pad has coefficient beta. Removing either contribution changes the claimed relation.

The kernel computes c and the combined vectors without allocating memory. Four accumulators and explicit four-element loops support predictable streaming execution. The caller owns output storage. The transcript helper absorbs canonical form digests; the caller must reconstruct and validate those digests. Merely accepting supplied digests would not bind the actual forms used by the continuation.

### Local soundness statement

Fix f0,f1,q0,q1,u,r,y0,y1,c before sampling beta. Suppose at least one claimed diagonal relation is false. Subtract the right side of the residual obligation from its left side. The resulting polynomial is

```
(y0 - <f0,q0> - u)
 + X*(c - <f0,q1> - <f1,q0> - r)
 + X^2*(y1 - <f1,q1>).
```

This polynomial is nonzero and has degree at most two. Its probability of vanishing for beta sampled from K is at most 2/|K|.

This is a fixed-witness algebraic statement. It does not prove extraction from RS proximity commitments, bound adaptive choices among decoding lists, or justify Fiat-Shamir composition. Those obligations remain part of the integrated protocol's security analysis.

### Local privacy statement

Consider only the cross message c, with the other witness values fixed and without disclosures correlated with r. Translation by the fixed cross evaluation maps a uniform r to a uniform c. The cross message alone therefore has a witness-independent distribution.

This statement does not establish privacy conditioned on the pad commitment or later openings. A complete argument must use the hiding commitment's simulator and track all subsequent linear observations. Tests demonstrate the translation identity for two witnesses with the same diagonal targets; tests do not establish full-transcript ZK.

## Where the joint continuation would enter Hypercat

The first code switch is the useful initial boundary. `write_hiding_first_code_switch_commitments` commits the outer destination before old-source queries. The old-source bottom paths can then reconstruct cap entries and produce a pending cap claim. Join that claim with the destination relation before the next masked fold.

The first-source cap commitment must replace the original root at the original commitment phase. It cannot be chosen after learning the source queries. The cap and outer destination must use compatible RS domains, dimensions, interleaving, and padding.

The existing code has Base-field initial sources and an Ext-field destination. Joining a packed Base-field cap with the destination requires mixed-source encoding and authenticated linear combinations. Recommitting F alone is insufficient: later queries must check F against both pre-existing source commitments.

The integration must also:

1. Return indexed cap entries from canonical truncated multiproofs, rejecting surplus or missing frontier nodes.
2. Bind the digest encoding and cap-coordinate reduction before beta.
3. Carry every existing mask covector and authenticate the fresh pad.
4. Retain separate source openings at the first joint round, then use one continuation.
5. Add a new proof format and parameter identity, with explicit byte accounting and tamper tests.
6. Account for cap reduction, decoding-list choices, extra queries, masks, and Fiat-Shamir composition in the security ledger.

The reference's unmasked cross evaluations cannot be copied directly into this hiding path. The presence of ZK modules in its vendored WHIR library does not establish that its experiment bridge provides these guarantees.

## Communication screen

All numbers below are expected bytes, not measured integrated proof sizes. The baseline model includes the complete wrapper submission. The accepted baseline has expected size 127,857.51 bytes; its pinned measured proof is 127,184 bytes.

The first main source has message dimension 2^24, fold arity 16, 2^23 Merkle rows, and 26 queries. The next main source has dimension 2^20, 2^22 rows, and 13 queries. A packed cap uses eight Goldilocks slots per digest: five injective limbs and three padding slots. A cut six levels above row hashes gives 2^17 digests and a 2^20-element cap message.

| First packed-cap join component | Expected bytes |
|---|---:|
| Original first-source frontier removed | -14,507.95 |
| Truncated bottom frontier retained | 4,991.77 |
| Added cap source values | 1,664.00 |
| Added cap source frontier | 7,265.74 |
| Net authentication change | **-586.45** |

The model retains one outer continuation. It does not charge a second complete cap PCS. It also does not merge distinct source roots into a fictitious shared frontier. Holding query counts and geometry fixed is an optimistic assumption pending the new security analysis.

| Model | Expected bytes | KiB |
|---|---:|---:|
| Accepted outer baseline | 127,857.51 | 124.86 |
| Pinned outer schedule + cap, before join costs | 127,271.07 | 124.29 |
| Pinned outer schedule + cap + illustrative dedicated pad | 130,226.52 | 127.17 |
| Best screened outer schedule alone | 126,395.50 | 123.43 |
| Same retuned schedule + cap, before join costs | 125,809.06 | 122.86 |
| Same retuned schedule + cap + illustrative dedicated pad | 128,781.59 | 125.76 |

The dedicated-pad illustration includes its root, blinded scalar and randomness, paired projection values, a shared mask frontier, and the 16-byte cross message. It is not a lower bound or a calibrated new security profile. It may omit further integration costs.

The outer sweep considers fold arities 4/8/16, source log blowups 1..3, terminal logs 1..12, and mask log blowups 11..14. Grinding remains 24/26. The existing backend admits 29 profiles after its geometry and conditional 100-bit outer-security checks. All retain source storage at or below the accepted baseline. The new cap source and pad still add storage; this is not a bound on total prover memory.

The best row raises the mask log blowup to 14. Its reduction in the existing outer cost must be credited to that retuning, not to Canopy. Its reported 100.4343-bit coefficient covers the old outer protocol only. No composed Canopy security coefficient is claimed.

At the pinned schedule, later packed-cap alignment screens leave only 137.52 bytes at the second join and lose 1,651.27 bytes at the third join, before join machinery. Those later screens also omit the protocol needed to carry the pending cap relation until that boundary.

## Validation and next decision

On the pinned reference, eight cap tests and one full Bolt batching test pass in release mode under WSL. The batching test covers alignment-root, claim, and target binding. The reference results-manifest validator fails a README.md checksum, including from a clean `git archive`; published result provenance was therefore not fully validated. This failure is separate from the executable protocol tests.

Our five kernel tests cover correctness with carried masks, a degree-two error polynomial, same-target pad translation, transcript binding, and invalid dimensions. The pinned budget model reuses exhaustive small-tree frontier checks. The Rust sweep completed in release mode. Logs and machine-readable results live in `results/canopy-joint-study/`.

Do not integrate the dedicated-pad construction into the default prover. The follow-up in `CANOPY_SHARED_MASK.md` proves the local shared-mask lemma and costs its interface at 40 bytes. Native four-element digests increase the available saving. Next resolve the cap reduction and mixed-source continuation security accounting before production integration.

In parallel design terms, the outer-only mask-rate retuning is a separate candidate for a full proof and existing-verifier run. It should not be bundled into a claimed Canopy improvement. A complete integrated proof is justified only after the joint protocol has a positive, security-accounted communication budget.
