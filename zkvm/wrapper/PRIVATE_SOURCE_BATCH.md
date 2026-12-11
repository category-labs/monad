# Affine source batching for private common-point claims

The repaired wrapper need not assume a separate capacity MCA theorem for the
power vector (1,alpha,alpha^2). Its two mask-only anchors and three witness
claims permit a batch with four independent challenge coordinates instead.
This changes neither the number of openings nor the proof payload.

## Interface and chronology

Fix the source and private-pool commitments, the complete outer transcript,
its common point r, and the five claim values. Order the claims as two
mask-only anchors followed by three witness claims. The witness claim for p
has main term f_p(r) and a public linear form on the private pool. The anchors
have zero main term. A general API must validate this structural restriction;
the construction below is specific to this wrapper interface.

After this prefix and its ticket, the verifier samples (u,v,b,c) from F^4 in
one challenge block. There is no prover message between those samples. Assign
claim weights

    (u, v, 1, b, c).

Combine the public values and private covectors with those same weights. The
main polynomial becomes

    F_batch = f_0 + b f_1 + c f_2.

The prover and verifier use these weights consistently in every source query
and in the private common-point entry. The scalars are transcript challenges,
so they add no serialized field elements. This proposal is separate from the
implemented entry's inherited alpha-power batching.

## Claim error

Fix any candidate source tuple and private pool from challenge-independent
candidate sets at the prefix. Let e_i be the error in claim i. If some e_i is
nonzero, the batch error is the nonzero affine polynomial

    u e_0 + v e_1 + e_2 + b e_3 + c e_4.

If a variable has nonzero coefficient, conditioning on all other coordinates
leaves exactly one bad value for that coordinate. If only e_2 is nonzero, the
error never vanishes. Thus a false candidate passes the batch with probability
at most 1/|F|. A union bound over L_src source tuples and L_aux private-pool
tuples gives L_src L_aux / |F|. Establishing those prefix candidate sets
remains an extraction obligation; commitments alone do not imply uniqueness.

## Source MCA using only affine MCA

Fix all source oracle words at the prefix. Each source has A columns on one
RS row domain. Interpret f_p in this paragraph as those column words, without
assuming that they are valid codewords. First form the intermediate word
g=f_0+b f_1, then form F_batch=g+c f_2.

Assume the selected scalar RS code has affine MCA error beta at agreement a.
The generators (1,x) and (1-x,x) differ by an invertible linear transformation,
so the same MCA premise applies. Apply it to each of A column pairs in the
first combination; their union has error at most A beta. Condition on b and
the prefix for the second combination. Its input words g and f_2 are fixed,
and c is fresh. Its column-wise union also has error at most A beta.

Outside these two bad events, take any common row set T of size at least a n
on which the final vector agrees with an interleaved codeword. Second-step
MCA implies that g and f_2 agree with codewords on T. First-step MCA then
implies the same for f_0 and f_1 on that very T. The first MCA event quantifies
over all T, so T may depend on c. The total source MCA error is at most
2 A beta. This is a conditional interactive statement at the fixed batch
prefix, under the stated affine MCA hypothesis.

Since both combination coordinates are sampled together before another prover
message, the existing ticket/challenge-pair argument may charge the union
event to this single prefix. This is not the invalid first-ticket treatment
of later adaptively generated sumcheck messages. The complete compiler still
must establish its other premises.

For A=16, the source-batching contribution is therefore bounded by

    32 beta + L_src L_aux / |F|,

before its grinding/compiler treatment. This avoids introducing a new
power-generator MCA assumption and improves the claim-polynomial factor from
four to one. The candidate list and scalar-packing domain requirements remain.

## Implementation boundary

Introduce an explicit fixed-size batch-weight object rather than overloading
the scalar alpha argument. Source combination, private covector accumulation,
verifier source weights, and all anchor checks must consume the same object.
Keep the existing generic alpha-power API for other modes. Bind the structured
batch mode and its four challenge labels into the new profile identity.
Tests must cover each anchor and witness claim independently, point/order
restrictions, actual source-query weights, and independent transcript replay.
