# Full Johnson parameters for the repaired wrapper

All main-code capacity hypotheses can be removed from the repaired
public-second protocol. Use a joint vector Johnson list at every main
boundary and the scalar list-correlated-agreement theorem of BCHKS25 at each
challenge prefix. This preserves the protocol and its extraction invariant;
it changes admissible agreements, query counts, seed counts and costs.

This is a positive mathematical transfer audit, not certification of an
unchanged capacity-tuned profile. It retains the explicit classical
programmable-oracle, ideal-cipher and randomness models of the existing
compiler. It introduces no capacity conjecture, curve assumption or new
multivariate-generator hypothesis. Concrete parameters must be repriced as
one complete ledger, including the feedback described below.

## 1. Joint lists on actual row domains

Write F for the Goldilocks quadratic field, Q=|F|, and B for Goldilocks.
At main stage i, let D_i be the actual nonzero RS row domain, n_i its size,
and d_i the strict occupied degree, including the encoding seeds. Every
parent lane belongs to RS_{<d_i}(D_i). For a fixed received vector word U
with v lanes, a candidate tuple agrees at a row only when every lane agrees
there. This is one common agreement set, not v independently chosen sets.

Two distinct candidate tuples agree with each other on at most d_i-1 rows:
choose any component in which their polynomials differ. The
alphabet-independent Johnson counting argument therefore gives

    L_i <= (a_i-rho_i)/(a_i^2-rho_i),   rho_i=(d_i-1)/n_i,

provided a_i^2>rho_i. Substituting d_i/n_i for rho_i is conservative; require
a_i>sqrt(d_i/n_i) when doing so. The bound has no factor v. It applies to
the complete initial 48-lane source tuple, the 16/8/4/2-lane intermediate
tuples, and the terminal two-lane main pair. Padding the initial tuple to
64 lanes with public zeros does not change its list.

Thus scalar packing into a lifted domain is unnecessary. The existing
64th-power cosets remain legal and may remain in the implementation, but
their lift property is no longer a mathematical premise. The theorem works
directly on each actual row domain, including a domain contained in B while
the code and challenges are over F. Different main stages need not share a
domain. The live mask roots still need their single common mask domain and
shared query tuple, as in the repaired protocol.

## 2. Prefix-local affine lifts

For strict degree d>1, domain size n and agreement a, define

    r=(d-1)/n,  m=max(3, ceil(sqrt(r)/(a-sqrt(r)))),  t=m+1/2,
    beta(d,n,a) = [(2t^5+3t(1-a)r)n/(3r^(3/2)) + t/sqrt(r)]/Q.

[BCHKS25, Theorem 4.6](https://eprint.iacr.org/2025/2055), with generator
degree one, bounds the exceptional scalar set by Q*beta. Outside that set,
every codeword agreeing with u_0+z*u_1 on any set S of size at least an
lifts to codewords for both parent words on that same S. The theorem's
quantification over every such S is necessary for backward extraction.

The implementation's fold `(1-z)u_0+z*u_1` is `u_0+z*(u_1-u_0)`.
Apply the theorem to those two fixed words and recover the second parent by
addition. At a prefix with v parent lanes, union over v/2 scalar pairs.
All words are fixed by prior roots and prior coins before this scalar is
sampled. Intermediate prover wires may depend on previous coins; the next
wire and its own ticket are bound before the next scalar. Consequently the
conditional MCA contribution is `(v/2)*beta_i` at that prefix. No block-level
tensor estimate or retroactive grinding discount is needed.

Combine this lift with the existing degree-three masked sumcheck transition.
For each fixed main candidate and joint mask candidate, a false predecessor
identity can become true only at three scalar roots. With M bounding the
joint mask list, the per-scalar contribution is

    (v/2)*beta_i + 3*L_i*M/Q.

The list term does not decrease by v/16: that factor belonged to the old
width-dependent capacity list formula. The same L_i is a valid bound for
every current width. The pre-fold epsilon contribution is L_i*M/Q.

## 3. Initial source batching and the outer relation

The fixed source consists of three polynomials, each with 16 B-valued lanes.
Four independent coins give claim weights `(u,v,1,b,c)`, with the second
anchor identically zero in public-second mode. The main word is
`f_0+b*f_1+c*f_2`. For each of the 16 lane positions, apply affine MCA first
to `(f_0,f_1)` at b and then to `(f_0+b*f_1,f_2)` at c. Condition on b for
the second call. The first call is universal over agreement sets, including
the set subsequently selected by c. The two calls therefore recover all
three source lanes on one common set, with total error 32*beta_0.

The five-claim affine error test has at most 1/Q error for each nonzero
candidate error vector. Its candidate tuple lies in the fixed 48-lane source
list and the fixed mask list. Thus the complete initial batching contribution
is `32*beta_0+L_0*M/Q`; no product of three independent source lists occurs.

For the full-size outer relation, substitute this same source list L_0 in
the candidate-aware outer ledger: `27*L_0/Q` for the initial identity block,
`L_0*M/Q` for first epsilon, and `7*L_0*M/Q` for each of 26 first coordinates.
Public group batching contributes 2/Q. With both zero checks enforced, the
public second sumcheck contributes `(1+28*15)/Q`, without a mask-list factor.
The leading one is the retained epsilon2=0 event. Every first-coordinate
event retains its actual separate ticket; the public second events remain
charged even though their privacy masks are removed.

After backward source recovery, the agreeing source values and row points
are in B. Since a_0*n_0>d_0-1, interpolation on d_0 agreeing rows proves that
each recovered degree-<d_0 polynomial has B coefficients. Reading its message
prefix therefore yields a base-field witness, not an enlarged extension-field
witness relation. Canonical source decoding is part of this conclusion.

## 4. Switches, OOD tuples and source queries

After a source fold, let the main message prefix have length mu and the
folded source seed prefix have length s. Then d_source=mu+s. The next
dynamic mask message contains `(R || P)`, where R has s coefficients and P
has two. The actual OOD polynomial is

    H(X)=M(X)+X^mu R(X)+X^(mu+s)P(X).

Its strict degree is d_source+2. Concatenation makes the map from `(M,R,P)`
to H injective. Different complete candidates with the same projected tuple
need not be distinguished; they impose the same source-link constraints.
This is the exact layout used by `evaluate_coefficient_slices` and
`fill_switch_mask_covector` in `pcs/whir/zk.rs`.

The new destination and dynamic roots precede the entire two-point OOD
tuple, and both accepted points precede either answer. A pair of distinct
projected candidates collides on both points with probability at most
`[(d_source+2)/(Q-E-2)]^2`, using a conservative count E of the forbidden
domain union. `StirRoundDomain::forbids_ood` excludes the current, natural
folded and next domains. With arity 16, a safe count is

    E <= 16*n_source + n_source + 16*n_destination.

Zero and the preceding accepted point are covered by the final two in the
denominator. Subtracting only the next domain is insufficient, though the
numerical difference is tiny over F. The rejection sampler's finite-attempt
failure causes rejection, not acceptance outside the bound.

There are at most K=L_destination*M complete candidates fixed at this
prefix. Charge `K^2/2` times the two-point collision bound. Outside this
event, the projected tuple matching the chosen answers is unique before
source queries are sampled. Its predecessor polynomial is `M+X^mu R`; the
OOD pad is excluded from in-domain source checks. A predecessor agreeing
on less than fraction a_source passes q_source independent row draws with
probability at most `a_source^q_source`.

The actual query schedule masks independent 64-bit words into a power-of-two
domain, then maps each to its arity-16 row. This is exact uniform row
sampling with replacement. Sorting and deduplicating authentication paths
does not change the acceptance event. With G=A, a leaf exposes exactly that
row; additional adjacent rows are not silently sampled or revealed.

The subsequent constraint batching contributes conservatively
`(q_source+2)*L_destination*M/Q`, at its own ticketed prefix. Projecting the
joint dynamic mask candidate to earlier roots preserves its common mask
agreement set. This retains the same prior mask witness through the switch.

## 5. Terminal linkage and extraction

For the uncompressed terminal, gamma contributes

    beta_main + sum_mask_lanes beta_mask + L_final*M/Q.

Here L_final bounds the joint main carried/fresh pair; it is the same
width-independent Johnson formula. The mask list bounds the complete paired
vector on its common row set. The final main and mask query failures add;
one shared ticket is valid when both tuples follow the same fixed prefix.

The optional transparent terminal-mask compression retains its separate
three lane-sumcheck transitions. Use its common enlarged mask code and
charge `(v/2)*beta_mask+2*M/Q` at widths 8,4,2, plus the corresponding
common-degree gamma terms. It does not modify main degrees or main lists.

Backward extraction starts from the final supplied coefficient polynomial,
scans the fixed row words for its agreement set, and interpolates each
parent on that same set. Since an>d-1, the interpolant is unique; MCA proves
it has the required degree and agreements. At a switch, the recovered
destination message and dynamic seed prefix determine the predecessor.
No efficient Johnson list-decoding algorithm is required: lists enter the
failure analysis, while the concrete terminal candidate drives extraction.
The source tuple and projected static mask tuple are retained together when
checking all outer relations. No capacity claim remains in these steps.

## 6. Privacy and retuning obligations

The old main agreements are below the Johnson threshold and cannot be kept.
Changing q_i also changes the occupied degrees:

    source seeds_i = q_i+2,
    main d_i = message_rows_i + q_i+2,
    dynamic message_i+1 = q_i+4,
    each mask lane's own seeds = q_mask+2.

Recompute every main list/MCA error, OOD degree, dynamic mask degree, joint
mask list and terminal reveal from those values. A changed dyadic encoding
capacity or domain must also be reflected in the exact byte model and profile
identity. The FFT allocation is not the mathematical degree unless all of
its coefficients are allowed by the verifier's terminal projections.

The privacy proof continues to use the full aggregate query budgets, two
spare seed coefficients per lane, scalar fresh-main leaves, and addressed
hash inputs. Increased query counts are safe only with the corresponding
seed increases. The two-point OOD pad remains sufficient: its scaled
Vandermonde matrix is invertible at distinct nonzero points, irrespective
of the source seed length s. Seed translations preserve its joint weighted
auxiliary; unused terminal pads preserve the final Z. Public terminal
compression must use the new operational transcript and the augmented
full-Z simulation argument, not postprocess an old completed proof.

This audit found no extra mathematical hypothesis needed for full Johnson
parameters. The remaining tasks are numerical retuning, parameter/profile
conformance, and a proof run under the selected geometry. The fixed-word
Merkle compiler and the full Fiat--Shamir/AES event accounting remain required
cryptographic interfaces; replacing capacity bounds does not remove them.
