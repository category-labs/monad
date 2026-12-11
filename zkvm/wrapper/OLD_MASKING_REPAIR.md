# A smaller repair to the old private-mask handoff

There is a plausible repair that retains the old WHIR layout and removes
10,368 bytes of sumcheck wires. All five outer claims use one evaluation point.
We can therefore propose a private common-point entry that skips the general
24-round opening reduction. The original private pool remains committed
auxiliary data; independent masks protect the first four-round WHIR sumcheck.

The existing masked sumcheck implements the required carry algebra. A small
probe using that implementation passes verifier replay and a fixed-challenge
privacy rank check. This is evidence for the entry design, not a proof of ZK
for the complete wrapper. The proposed entry is not wired into the production
PCS, and no repaired full proof has been emitted.

At the old query settings, retaining all other costs gives an expected
**114.74 KiB** submission. This is a structural cost projection before soundness
retuning. Neither the old 100-bit ledger nor a secure sub-128-KiB result is
established by this repair.

## 1. The relation at the opening boundary

Let F be the quadratic extension of Goldilocks. The prover has three committed
multilinear witness polynomials f_p, whose initial source symbols are in
Goldilocks, and a committed private pool a in F^659. The outer protocol produces
five claims. In the actual adapter they all use point index zero, with public
point r in F^24. Write their relations as

    y_i = sum_p w_i,p f_p(r) + <c_i, a>,    0 <= i < 5.

The weights w_i,p and covectors c_i are fixed by the outer transcript before
opening-claim batching. The two mask-only anchor claims have zero main weights.
The pool commitment must precede the first outer use of a. The source roots,
outer transcript, five claims, and their interpretation must be bound before
the verifier's batching challenge alpha is sampled.

Define

    b_p    = sum_i alpha^i w_i,p,
    lambda = sum_i alpha^i c_i,
    F_b(X) = sum_p b_p f_p(X),
    mu     = sum_i alpha^i y_i,
    S      = <lambda, a>.

The batched relation is

    mu = F_b(r) + S.

Only mu is public. Publishing either S or F_b(r) separately is not part of the
proposed interface. This distinction is essential: treating mu as an ordinary
unmasked opening would discard the private auxiliary relation.

## 2. Proposed transcript and carry invariant

Keep the old group-zero encoding: 24 lanes, 28 message coefficients per lane,
seven independent RS masking coefficients per lane, and padded storage width
32. Install a in its existing 659 message coordinates. Unused coordinates may
retain their independent padding, with zero private-claim covector. This group
is now auxiliary data only. Never pass its message coefficients to the
sumcheck mask argument.

After batching, initialize group zero's covector to lambda in the same physical
layout, its scale to one, and the prover's carried auxiliary value to S. Form
F_b by scanning each source once, as in the existing public common-point path.
Build the equality constraint H(X)=eq(r,X), so

    sum_{X in {0,1}^24} F_b(X) H(X) = F_b(r).

Enter the existing first WHIR fold, using group one for four fresh cubic masks
z_0,...,z_3. Their coefficients are uniform in F, independent of a and the outer
randomness. Preserve the existing commitment ordering: commit these masks and
the independent future terminal pads before their sumcheck messages and
challenges. The paired terminal pads remain unread until the base case.

The old odd-characteristic masked sumcheck takes private inputs
`initial_claim=F_b(r)` and `carried_auxiliary=S`; it absorbs only their sum mu.
It also sends the fresh-mask Boolean-sum target

    A_z = 2^3 sum_{j=0}^3 (z_j(0) + z_j(1)),

then samples epsilon and runs four scalar rounds. Let xi_j be the challenge
used in chronological round j. Let P_4 denote the ordinary partial-sumcheck
claim after those rounds. The returned public claim satisfies

    C_4 = epsilon P_4 + (epsilon/16) S + sum_{j=0}^3 z_j(xi_j).

This is exactly the invariant checked by the existing kernel. The group-zero
covector is scaled by epsilon/16. Group one's covector records the powers of
the four xi_j. The continuation carries both contributions in the joint claim.
For the full 24-variable instance, P_4 remains a residual on 20 variables; the
probe below uses a 4-variable instance so P_4 is already a scalar product.

The terminal opening must continue to authenticate one joint linear claim.
For the complete carried vector v and its public covector l, sample an
independent terminal pad b, commit it, send <l,b>, then sample gamma and reveal
b+gamma v. Verify

    <l, b+gamma v> = <l,b> + gamma C_final.

Do not split off an opening of S. The current base-case implementation already
uses one fresh claim across the main message and all mask groups, and blinds
their encoding seeds as well as their messages. Its authentication and
soundness analysis still need to be included in the complete repair.

## 3. Why this addresses the identified disclosure

The old general reduction installs private outer masks as its own sumcheck
mask coefficients. For degree h>=3, its emitted coefficient is a known nonzero
multiple of that mask coefficient, since the main round polynomial is quadratic.
The terminal witness masks land in such positions; see
[the source-level disclosure](PRIVATE_MASK_HANDOFF_LEAK.md).

The proposed entry never uses a as sumcheck randomness and emits none of those
24 reduction messages. High-degree coefficients in the first fold disclose
only fresh z_j coefficients. That removes the identified disclosure mechanism.
It does not establish that every later opening is private.

Changing assignment to addition in `install_private_masks` is not a complete
alternative. If the commitment contains a+z, its existing private covector
authenticates <lambda,a+z>, whereas the outer relation needs <lambda,a>.
The additional term needs an authenticated, privacy-preserving treatment.
Likewise, moving only the three terminal masks to lower degrees leaves the
other reused outer masks and their joint transcript unaccounted for.

A separate fresh mask commitment could protect the general opening reduction,
but it adds an authentication problem that this common-point application can
avoid. The public `FusedCommonPoint` mode cannot be selected unchanged: it has
no private-pool group and accepts ordinary opening claims.

## 4. Executed checks and their limits

The feature-gated Hypercat module
`hypercat/src/ml_plonk/hyper/native_zk_repair_probe.rs` calls the unchanged
`iop/sumcheck/masked.rs` prover and verifier. The product kernel has 16 main
values, four variables, quadratic round polynomials, one private auxiliary
scalar, and 16 independent cubic-mask coefficients. It checks the terminal
carry equation, both parties' covectors and challenges, and a subsequent
transcript squeeze. A separate test runs with the real BLAKE3 transcript.

`exploration/november-zk-iop/src/repair_tests.rs` constructs a small linear
observer model with 16 main values and eight private auxiliary coordinates.
It includes all 13 sumcheck field messages, the joint terminal fresh claim,
35 terminal blinded coordinates, and original/fresh RS evaluations at two
distinct nonzero query points for the auxiliary lane and four fresh-mask lanes.
It uses two independent RS seed coefficients per lane. For either chosen
query pair, the seed-evaluation map has full row rank by the Vandermonde
determinant. These seeds hide those queried lane values marginally; the rank
check tests their interaction with the rest of this local view.

For fixed challenges the view is linear, V(w,u)=M w+N u, where u contains
61 independently uniform random field elements. Two witnesses with the same
public joint claim have identical view distributions if their difference maps
into im(N). We checked all 23 basis directions of that claim's nullspace:

| Fixed challenge stream | rank(N) | rank after appending all witness directions |
| --- | ---: | ---: |
| variant 0 | 58 | 58 |
| variant 5 | 58 | 58 |

A negative control appends an exposed auxiliary coordinate; the rank increases
and the test detects the disclosure. This is a synthetic negative control,
not a decoder or attack on an emitted full proof.

These checks are exact linear algebra over F for two fixed challenge streams.
They do not quantify over all challenge choices, prove an online simulator,
or model hash commitments, the outer transcript, main-source query values,
subsequent code switches, adaptive queries, or Fiat-Shamir conditioning.
The terminal arithmetic and RS query equations in this test are a local model,
not calls to the old base-case PCS. The full exploration suite passes **26
tests**, including three added checks. No benchmark or full ZisK proof was run.

Reproduce from the hypercat repository with
`cargo test --release --manifest-path exploration/november-zk-iop/Cargo.toml -- --nocapture`.
The saved log and source manifest are in `results/old-masking-repair/` in the
monad repository.

## 5. Communication screen

The only counted saving is

    24 rounds * (28 coefficients - 1 omitted) * 16 bytes = 10,368 bytes.

All eight mask groups, their reveals, their query costs, roots, nonces, and
framing remain charged. The already-existing group-one masks supply the first
fold's randomness, so the candidate needs no extra commitment for this step.
Initial source symbols remain eight bytes and the initial source allocation
remains 3 GiB at the pinned geometry. Extension-field masks remain 16 bytes.

| Quantity | Bytes | KiB |
| --- | ---: | ---: |
| Old expected submission | 127,857.51 | 124.86 |
| Less general reduction wires | -10,368 | -10.125 |
| Projected submission, old remaining settings | 117,489.51 | 114.74 |
| Headroom below 128 KiB | 13,582.49 | 13.26 |

Subtracting the same wires from the two historical AES proof sizes gives
116,816 and 117,328 bytes, or 114.08 and 114.58 KiB. Those are historical-shape
deltas, not new proof measurements: changing the transcript changes Merkle path
sharing. We do not yet count removal of the old 16-byte auxiliary target or
other codec simplifications. Extra framing or tickets remain unpriced.

The previous conservative 82-mask-query unique-decoding screen, after the same
subtraction, is still 481,235.80 bytes (469.96 KiB), before other repairs. Thus
bypassing this reduction alone does not solve that soundness fallback's cost.
That fallback is not a lower bound: the accepted capacity assumptions remain
available, provided their joint-list and transcript conditions are justified.

Run `python zkvm/wrapper/tools/old_masking_repair.py` from the monad repository
to reproduce `results/old-masking-repair/cost.json` from the pinned comparison.

## 6. Integration work

This candidate needs a new private common-point opening mode, not a new field,
FFT, hash, or sumcheck kernel. The concrete integration points are:

1. Retain an auxiliary group zero in parameter/workspace construction while
   omitting the general reduction's wires. Bind the new mode and layout into
   a distinct parameter identity and codec.
2. Adapt `prepare_hiding_private_linear_reduction_mask` to precommit the pool
   without requiring a subsequent general reduction. Keep its early root
   binding and private-coordinate consistency checks.
3. Batch private claims into b_p, lambda, and mu. Initialize group-zero state
   with lambda and S. Construct the equality residual at the original r, then
   call `write_hiding_initial_fold_prepared` with group index one and the joint
   carry above. Main source weights must be b_p; the current
   `PrivateInitialWeights` general-reduction equality factor must not survive.
4. Add the matching public-only verifier entry. It knows mu and lambda, never
   S. Initialize the private covector and replay
   `verify_initial_fold_prepared` with group index one. Check all claims use the
   same point before selecting this mode, including mask-only anchors.
5. Preserve `record_mask_group` / `activate_mask_group` scaling and the joint
   terminal opening. Test intermediate invariants and reject malformed point,
   private-root, coefficient-layout, and mode combinations.

The arithmetic probe is exposed only through the existing
`experimental-native-zk` fixture feature. The production PCS and registration
are unchanged in this exploration.

## 7. Obligations before calling the wrapper secure

**Full privacy.** Extend the local analysis to the actual outer transcript,
source queries, every code switch, and terminal authentication. The simulator
must use independent fresh masks, preserve all jointly exposed linear forms,
and account for conditioning on adaptive challenges and queries. Each original
and fresh mask lane needs sufficient hidden seed dimension for its entire
query budget. The local two-query rank check is not this argument.

**Private claim batching.** Merkle binding fixes oracle words, not unique nearby
codewords. At a prefix where a challenge-independent set of candidate source
tuples and private-pool tuples has already been justified, let its respective
cardinalities be L_src and L_aux. For five claims, a nonzero error polynomial
in alpha has degree at most four. A local union-bound contribution is then at
most 4 L_src L_aux / |F|. Establishing that candidate-set premise is part of
the extraction proof; it cannot be assumed from commitment binding alone.

**Separate mask lists.** The first epsilon and later transitions still involve
the private pool and fresh masks. Moving the pool out of the sumcheck mask
argument does not remove its list factor. The independent mask code domains
and query schedules still need a joint analysis. A common-domain/common-query
layout might improve this, but no such transfer has been proved here.

**Grinding and compilation.** Keep AES grinding as an available primitive.
Credit each ticket only for events determined at its transcript prefix. The
existing ticket before the first scalar challenge does not automatically
protect all later adaptively generated round messages. OOD events, fresh-mask
pairing, base-case gamma, commitment hiding/binding, and Fiat-Shamir compilation
remain in the complete ledger. Removing 24 rounds removes their messages and
associated obligations; it does not validate the remaining ledger.

## 8. Next implementation milestone

Implement the private common-point mode behind an experimental registration
and run a small real outer proof through the complete old PCS continuation.
Extend the privacy check to that full algebraic view, including source queries,
and produce an event-by-event soundness ledger at the same geometry. This will
test whether the projected headroom can pay for the remaining repairs before
we invest in a full-size run. Keep the November construction as a reference;
its larger measured sizes do not rule out this smaller repair.
