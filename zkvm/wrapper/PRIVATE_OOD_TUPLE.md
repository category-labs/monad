# Private OOD tuples for the repaired wrapper

The squared decoding-list factor in code switching need not force a large
proof. The existing switch already sends two private OOD answers. Sampling
their points as a single challenge block permits a product bound on collisions.
The current production loop instead absorbs each answer before sampling the
next point. The repaired mode must change that order before using this bound.

## The committed polynomial and the observer

Fix a transcript prefix containing the destination commitment and switch-mask
commitment. A candidate witness consists of the destination main message f,
the folded source encoding randomness r, and independent OOD padding s. Write
P(X) for the polynomial whose coefficients, in increasing order, concatenate
(f,r,s). Let D be its strict degree bound, including every padding coordinate.
Let Q be the size of the challenge field.

The verifier samples t distinct points x_1,...,x_t from an allowed subset
U of the field. U excludes zero and the switch domain, as required by the
existing sampler. The complete point vector is sampled before the prover
provides any answer. The prover then sends y_i=P(x_i) for all i. These answers
are subsequently included in the code-switch constraint batch; sampling points
and accepting arbitrary unauthenticated answers would not establish soundness.

## Collision bound

Fix two candidate coefficient vectors with different messages and let R be
the difference of their polynomials. Concatenation is injective, so R is
nonzero and has at most D-1 roots. The candidates and U are fixed before the
point block is sampled. If m=|U| and z is the number of roots of R in U, then

    Pr[R(x_i)=0 for all i] = (z)_t / (m)_t
                            <= ((D-1)/(m-t+1))^t,

where (a)_t=a(a-1)...(a-t+1). A zero numerator gives probability zero. For a
candidate list of size L, a union bound over distinct pairs gives

    epsilon_identification <= L(L-1)/2 * ((D-1)/(m-t+1))^t.

Here L may be a product of the destination list bound and the new switch-mask
list bound if those are the sets already justified by the extraction invariant.
Taking t=2 squares the small degree-over-field factor. It does not square L
again beyond the pair count, or remove any other transition's list factors.

This directly instantiates the tuple zero-evader interface in Lemma 9.1 and
Construction 9.7 of the pinned February paper. Its Theorem 9.6 allows arbitrary
t_ood. The local source is
`results/scalar-fold-accounting/sources/zk-iopp-2026-02.txt`.
The field is about 128 bits. For illustration, D<=2^21 and L<=2^48 give a
two-point identification term below approximately 2^-119; the same one-point
calculation is only about 2^-12. These are illustrative bounds, not the final
wrapper ledger.

## Privacy of the OOD answers

Suppose s contains at least t fresh field coefficients. Its last t coordinates
occupy consecutive exponents k,...,k+t-1 in P. For fixed distinct nonzero
points, the linear map from these coordinates to the answer vector has matrix

    M[i,j] = x_i^(k+j),    0 <= j < t.

Its determinant is the product of the nonzero factors x_i^k and the Vandermonde
determinant. Therefore the answer vector is uniform for fixed f,r and points.
This proves the local private zero-evader property. The later mask openings
must still hide the pads jointly with all other constraints. Their seed budget
and the complete transcript coupling are separate privacy obligations.

## Fiat-Shamir chronology and sampling failure

The required sequence is

    roots; optional OOD ticket; x_1,...,x_t; y_1,...,y_t;
    query/batching ticket and challenges; authenticated queries.

The old sequence x_1,y_1,x_2,y_2 lets a prover vary y_1 to obtain different x_2
queries without changing the roots or x_1. A block-average product bound is not
automatically a bound at each such adaptive prefix. Sampling the full vector
before answers makes the collision event depend on a single fixed root prefix.
It does not by itself supply the complete Fiat-Shamir compiler theorem.

The implementation rejection-samples at most 64 times per point. If at most B
field elements are forbidden on an attempt, its honest abort probability is
at most t(B/Q)^64. Conditioned on successful sampling, each selected point is
uniform over the remaining allowed set in the ideal-transcript experiment.
The implementation and its new parameter identity must bind this sampling and
absorption order. No extra field answers or nonce are required merely to
reorder the existing two-point challenge block.

## Validation

`tools/test_private_ood_tuple.py` exhaustively enumerates nonzero quadratic
polynomials over a small prime field. It checks pair-collision probabilities
against the bound, and checks the private-pad Vandermonde rank for every
allowed pair. This validates the finite-field calculation, not the hash-based
compiler. The experimental Rust mode separately requires prover/verifier
replay and a regression that changing an answer leaves the point block fixed.
