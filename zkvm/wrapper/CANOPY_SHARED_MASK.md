# Shared-mask join and four-element cap digests

## Result

A fresh cross-term pad can share the first code-switch mask's paired commitment. At the ideal-oracle, honest-verifier level, the extra coefficient preserves the mask's privacy under the query budget stated below. The existing capacity and conservative mask-code bound remain sufficient. This is a local extension lemma, not a complete Canopy-WHIR composition theorem.

The candidate adds 40 bytes including framing. With the current eight-slot cap representation, it saves 546.45 expected bytes. A digest defined natively in four Goldilocks elements increases that saving to 1,378.33 bytes. Both numbers compare against the same outer schedule and include the cap source's values and authentication frontier.

The saving is fragile. One additional query shared by the outer source and cap costs at least 1,402.37 bytes. The integrated decoding-list and Fiat-Shamir argument must therefore justify the current query schedule. No production parameter change or complete integrated proof is claimed here.

## The existing mask and the proposed extension

The first code-switch mask is committed before its OOD answers and source queries. Its message contains 26 folded source-randomness coefficients followed by two OOD pad coefficients. Its randomized RS encoding adds seven coefficients. It has width one, coefficient capacity 64, and 262,144 codeword rows at the pinned schedule.

The commitment pairs the carried mask with an independent fresh mask. The fresh mask is reserved for the terminal blind and has no earlier algebraic use. This is the structure documented in Hypercat's `docs/whir-zk-mask-pairing-proof.md`.

Let K be the quadratic Goldilocks extension. Let m=28 and q=7. Write the carried message as s in K^m. Append an independent scalar r sampled from K. Sample encoding randomness a in K^q independently, and define

```
P(X) = sum_{j=0}^{m-1} s_j X^j + r X^m
       + sum_{j=0}^{q-1} a_j X^(m+1+j).
```

Independently sample a fresh message t in K^(m+1) and fresh encoding randomness b in K^q. Define

```
T(X) = sum_{j=0}^{m} t_j X^j
       + sum_{j=0}^{q-1} b_j X^(m+1+j).
```

Commit the aligned pair of RS evaluations `(P,T)` at the existing first-switch commitment move. Both projections use the same nonzero evaluation domain and the same eventual query rows.

The original OOD and source-consistency equations use only the original prefix s. In particular, the OOD answer remains

```
f0(z) + z^n * sum_{j=0}^{m-1} s_j z^j.
```

It must not include `r*z^(n+m)`. Appending r to the old evaluation helper's full input without changing its slice would violate this protocol. The fresh t and b must remain unused until the terminal blind.

The extended polynomial has 29 message coefficients and seven encoding-randomness coefficients. Its occupied count is 36, versus 35 originally. Both fit the existing capacity of 64. The codeword length, paired leaf width, number of roots, mask query count, and number of mask groups remain unchanged.

## Join chronology and correctness

Fix source vectors f0 and f1, public covectors q0 and q1, and public targets y0 and y1. The first source is the existing outer destination; the second is the packed cap. Let u be the contribution of all carried masks, including the original prefix s. Assume the two relations

```
y0 = <f0,q0> + u
y1 = <f1,q1>.
```

The source commitments, the extended paired mask commitment, and the public forms are fixed before the join challenge. After the cap coordinate claims and old source constraints are fixed, the prover sends

```
chi = <f0,q1> + <f1,q0>
c   = chi + r.
```

The verifier then samples beta from K. The continuation receives

```
F = f0 + beta*f1
Q = q0 + beta*q1
Y = y0 + beta*c + beta^2*y1
Y = <F,Q> + u + beta*r.
```

The last equality follows by expanding the inner product. Extend the first-switch covector by the coordinate beta; preserve all its original coordinates. Its scale is one at this boundary. Later scaling applies to the whole extended covector, including the new coordinate.

The appended pad is fixed by the existing switch root. There is no separate pad root. The source roots, code identity, form digests, targets, cross message, mask-group identity and pad coordinate must be bound by the transcript or deterministically specified by its parameter identity. The experimental `PairStatement` uses `pad_root` to identify the existing paired switch root; it need not denote an additional commitment.

## Local soundness

Fix both source vectors, their forms, all masks, and the messages before beta is sampled. If either diagonal relation is false, the residual error is a nonzero polynomial of degree at most two in beta. Its probability of vanishing is at most `2/|K|`. Sharing the pad commitment does not change this polynomial: it changes only how the fixed scalar r is authenticated.

The mask-code check still uses the conservative rate bound `64/262144`. The number of mask events and queries is unchanged. Its existing bound therefore covers the new occupied count of 36. The original code-switch zero-evader equation still uses the original prefix and degree. The terminal blind remains a linear identity in its challenge.

This argument assumes that the committed sources and mask projections can be fixed as required by the underlying knowledge argument. It does not establish that premise for a new mixed-source Canopy continuation. In particular, choosing witnesses from decoding lists after beta is not covered by the elementary degree-two bound.

## Privacy lemma for the shared mask

Work in the ideal oracle-view model: the verifier sees handles to committed oracles and only the permitted row openings. Assume the following conditions.

1. Before c, the scalar r and encoding randomness a have not appeared in any algebraic message or oracle opening. The old mask prefix may depend on the witness and earlier transcript.
2. The fresh coefficients t and b are independent of the witness and all prior randomness. They have no early algebraic use or openings.
3. The continuation carries the extended mask relation through to the terminal check. Its public coefficients can depend on the preceding public transcript.
4. At termination, each projection is opened at the same set of at most q distinct nonzero points. Repeated queries do not add distinct observations.
5. The other components of the continuation satisfy their existing hiding premises. This lemma extends their mask interface; it does not establish those other components' privacy.

Under these conditions, adding the cross message and shared coefficient introduces no additional witness leakage into the algebraic honest-verifier view.

### Cross-message distribution

Condition on the old public prefix and any fixed valid witness. The value chi is fixed and r remains uniform. Consequently c is uniform. For a different witness with cross value chi', the bijection

```
r' = r + chi - chi'
```

preserves c. This is why a fresh independent coordinate is required. Reusing an old pad that is already constrained by the prefix does not satisfy the premise.

### Terminal coefficients and scalar claim

Let v denote the whole residual witness, including the extended mask message. Let L be the terminal public linear functional and Y its target, so `L(v)=Y`. Let w be the independent fresh message vector used to blind v. The terminal protocol sends `tau=L(w)`, samples gamma from K, and reveals `D=w+gamma*v`. It checks

```
L(D) = tau + gamma*Y.
```

If L is nonzero, tau is uniform. Conditioned on tau and gamma, D is uniform on the affine space defined by that equation. This distribution depends on v only through Y. If L is zero, both the valid target and tau are zero, and D is uniform without an affine constraint. Appending the r coordinate preserves this argument because its fresh counterpart t_m is independent.

The fresh coefficient t_m is not revealed by itself. The transmitted coefficient is `t_m+gamma*r`. Revealing r or t_m separately would invalidate the argument.

### Authenticated row values after the reveal

The verifier also receives the blinded encoding coefficients `d=b+gamma*a`. Conditioned on the message reveal, d, and the public linear target, a remains uniform: the bijection `b=d-gamma*a` preserves the uniform law. Encoding coefficients do not enter L.

For distinct nonzero query points x_1,...,x_k with k<=q, their dependence on a has matrix

```
V_ij = x_i^(m+1+j),   0 <= j < q.
```

The first k columns form a Vandermonde matrix multiplied by the invertible diagonal matrix with entries `x_i^(m+1)`. Thus V has row rank k. The opened P values are uniform over K^k for every fixed message, including every fixed r. Opening the same points in T adds no independent information: each T value equals the revealed blinded polynomial evaluated there minus gamma times the opened P value.

The argument permits query points selected after the revealed coefficients. Condition on that public prefix and each previously opened row; every new distinct nonzero row extends the independent evaluation constraints until the q-row budget is exhausted. The compact codec, which reconstructs one projection from the other and the reveal, exposes the same information.

Together these arguments establish the claimed local view law. They do not assert that visible Merkle roots are information-theoretically hiding. Compiling this oracle view requires the existing commitment simulation assumptions, appropriate domain separation, and a complete Canopy transcript argument. Fiat-Shamir security is not proved by this lemma.

## Four-element digest construction

Let `p=2^64-2^32+1`. Arbitrary 256-bit strings cannot be injected into four Goldilocks elements because `p^4 < 2^256`. The candidate changes the outer tree's hash output distribution instead of compressing arbitrary old digests.

For a node role and canonically framed payload, derive a BLAKE3 XOF stream under a dedicated protocol domain. Read four little-endian 64-bit words. Keep each word below p; replace rejected words with subsequent XOF words until all four are canonical. Output those four words as 32 bytes.

In the ideal-XOF model, each accepted word is exactly uniform in F_p, and the four accepted words are independent. For Q distinct framed inputs, a union bound gives digest-collision probability at most

```
Q*(Q-1) / (2*p^4).
```

This is a query-dependent primitive bound, not a claim that an entire Merkle system has a fixed `2^-128` failure probability. The output has approximately 255.9999999987 bits of entropy. The generic birthday exponent is approximately 127.9999999993. A concrete BLAKE3 assumption and the protocol's complete hash-query budget still apply.

Each candidate word is rejected with probability `(2^32-1)/2^64`. The expected additional XOF words per digest are approximately `9.3132e-10`. No rejection counter is transmitted. The experimental implementation has an explicit four-word fast path and a rejection fallback. It is a reference function, not an optimized production Merkle policy.

Only the tree nodes used as cap entries need this native digest format. For the first-source construction, every internal parent can use it while the original source-leaf compressor remains separately specified. Changing all unrelated trees is unnecessary. The new parameter identity must bind both hash roles and the exact encoding.

Four limbs permit 2^18 cap entries in the same 2^20-element cap message. The cut moves from six to five levels above row hashes. It saves another 831.88 expected bottom-frontier bytes while leaving the added cap codeword, source values and frontier sizes unchanged.

## Complete-submission cost model

The fixed join overhead is:

| Component | Change |
|---|---:|
| Masked cross scalar c | +16 bytes |
| One additional blinded mask coefficient | +16 bytes |
| One extra typed source-opening header | +65 bits |
| Existing mask roots, paired leaf values and frontier | 0 |
| Vector-count field widths and existing parameter-ID width | 0 |
| Net change including final byte padding | **+40 bytes** |

The existing framing has 2,642 bits and occupies 331 bytes. Adding 321 bits changes this to 2,963 bits, occupying 371 bytes. The additional source uses the codec's Base-field tag; widening those cap values to the extension field would add 1,664.00 expected bytes and erase the saving.

| Pinned first-source accounting | Eight slots per digest | Four native elements |
|---|---:|---:|
| Remove original frontier | -14,507.95 | -14,507.95 |
| Retain bottom frontier | +4,991.77 | +4,159.88 |
| Add cap source values | +1,664.00 | +1,664.00 |
| Add cap source frontier | +7,265.74 | +7,265.74 |
| Shared join and framing | +40.00 | +40.00 |
| **Net expected saving** | **546.45** | **1,378.33** |

The accepted outer schedule has expected complete size 127,857.51 bytes. The candidate four-element construction projects 126,479.19 bytes, or 123.515 KiB: about 1.08% smaller. This is a modeled complete submission, not an emitted proof size.

The broader sweep exports actual backend shapes for 29 admitted outer profiles. Its smallest four-element row is 125,017.18 bytes, or 122.087 KiB. The corresponding outer-only profile is 126,395.50 bytes. Therefore Canopy contributes the same 1,378.33-byte saving there; the separate outer retuning must not be attributed to Canopy.

These figures assume a new fixed profile that derives the cut height, pad location, cap forms and cap target without resending them. The cap commitment replaces the original source commitment at the original commitment move. Both source roots remain authenticated at the joint continuation. The model retains the existing outer tail and charges the added cap source; it never deletes that source's frontier by assuming a free common root.

### Security headroom and sensitivity

Using the existing conditional agreement convention `1.05*rho`, the cap's occupied rate is `(2^16+13)/2^22`. Thirteen queries and 26-bit grinding give an additional candidate event coefficient of approximately `2^-103.0812`. The fixed-witness pair join and a power-batched cap-coordinate check add much smaller algebraic terms.

If a correct composition needs one such cap event, the arithmetic union with the existing ledger is approximately 100.2198 bits. If it needs two, the corresponding arithmetic is approximately 100.0338 bits. These are headroom calculations only. They do not establish that one or two events suffice, or account for unproved decoding-list factors and compiler terms.

Increasing the joint query count from 13 to 14 adds at least 1,402.37 bytes: both source frontiers grow, and the new row carries 16 extension-field values plus 16 Base-field values. This excludes any downstream adjustments to mask coefficients and proofs. Even this minimum exceeds the four-element design's saving.

## Executable checks and decision

`results/canopy-shared-mask/` retains backend shapes, accounting output, test logs and source hashes. `tools/canopy_shared_mask.py` checks nine complete toy-field view distributions, including all 729 random tapes per witness. It also checks 112 Goldilocks evaluation-rank instances and negative controls for excess queries and pad disclosure. Exhaustive small-tree enumeration validates the inherited frontier formula.

Hypercat's experimental helpers test the capacity extension and covector coordinate. The paired-mask fixture uses the real Goldilocks RS encoder and existing paired Merkle verifier; modified openings reject. The digest reference tests canonical output, domain separation, rejection boundaries and the fast path. These checks support the local algebra and representation; they are not a replacement for a security proof.

The shared-mask cost obstacle is resolved at this boundary. Together with native four-element digests, the candidate has a positive but small communication budget. The next task is to prove the cap coordinate reduction and mixed-source continuation with the existing 13-query schedule, including list-decoding and Fiat-Shamir dependencies. Only then should the production prover and codec be integrated and the predicted saving checked on emitted complete proofs.
