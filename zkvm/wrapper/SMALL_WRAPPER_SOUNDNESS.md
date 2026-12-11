# Shared mask rows and a small conditional wrapper

**Superseded numerical profile:** the assembled audit found that the inherited
outer bound omitted selection from the initial source and mask lists. The
mathematical mask-layout arguments below remain useful; the 29-ticket and
112.33-KiB screen is historical. Use [SMALL_WRAPPER_THEOREM.md](SMALL_WRAPPER_THEOREM.md)
and the current `results/small-wrapper-masks/ledger.json` for the corrected
57-ticket, 113.44-KiB target. The corrected profile also uses the addressed
compiler's tighter per-query privacy bound.

The separate-mask list product can be avoided by a concrete protocol change.
Place every live mask code on one row domain and check all mask coordinates at
one shared query tuple. The resulting candidate list is an interleaved-code
list, whose Johnson bound depends on distance rather than the number of lanes.
Packing the static masks together also reduces authentication paths enough to
pay for the additional queries.

The candidate below has an expected submission of **112.33 KiB**, including
1 KiB reserved for codec changes. Its priced events have a combined conditional
query coefficient of **102.41 bits** with an optimized ticket schedule. These
are design targets, not measured proofs or a completed security theorem. The
remaining composition obligations are stated at the end.

## 1. One common agreement set removes the mask-list product

Let C_g be an RS code on a common domain D of size n, with strict degree d_g.
A mask oracle contains w_g lanes from C_g. Let C be their product code, viewed
as a word over the alphabet F^(sum_g w_g). Its symbols are complete rows,
not individual lane values. Write rho=max_g(d_g-1)/n. Two distinct codewords
of C agree on at most rho*n rows, since a lane where they differ has that bound.

Fix a received vector word v. A candidate agrees with v when **every lane**
agrees at that row. For agreement a with a^2>rho, the following bound holds:

    L_C(v,a) <= (a-rho)/(a^2-rho).

To prove it, take L distinct candidates and let t_x count their matches with v
at row x. Then

    T := sum_x t_x >= L a n,
    sum_x t_x(t_x-1) <= L(L-1) rho n.

Cauchy-Schwarz gives T^2/n-T <= L(L-1)rho*n. If La>=1/2, the left side is
increasing for T>=Lan, and substitution yields L(a^2-rho)<=a-rho. If La<1/2,
use L<1/(2a)<=(a-rho)/(a^2-rho). The last inequality follows from
a^2+rho(1-2a)>=0 for 0<=rho<a^2 and 0<a<=1.

The executable screen substitutes d_max/n for rho, which is conservative.
It also applies the bound to the concatenation of carried and fresh mask lanes.
The number of lanes still does not appear in the Johnson expression.

This bound requires a changed verifier. Separate query tuples and separate
agreement sets do not imply joint agreement. The terminal verifier must derive
one tuple after all blinded reveals and use it for every carried/fresh mask
pair. If the vector of row equations is correct on fraction theta of D, its
chance of passing q independent row samples is theta^q. There is one mask
query event, not a product of independent discounts for different roots.

For a fixed prefix, concatenating additional committed lanes can only restrict
the projected candidate set. A joint candidate for all live roots projects to
a candidate for each earlier subset, on its same agreement set. This is the
local fact needed by the extraction invariant. A full round-by-round state
proof must still show how it composes with the main-source candidates.

## 2. Pack static masks, retain dynamic source-seed masks

There are 659 private outer values and four blocks of 16 fresh sumcheck mask
coefficients. All **723** values can be sampled before the outer transcript.
Their roles remain distinct: the 659 outer values never become sumcheck masks.
The 64 fresh coefficients are independent and remain unread until their rounds.

Pack these values into four lanes of 181 message coordinates each. One padding
coordinate completes the rectangle. Commit their randomized RS encodings and
independent terminal pads in one paired root. Logical sumcheck coefficients
are coordinate projections of this message; the packing does not change the
degree-three round polynomials or their degree-three soundness bound.

Three further roots remain dynamic. Their messages include folded source
randomness and OOD pads. The folded randomness depends on previous challenges,
so these messages cannot be precommitted before the outer protocol. Replacing
them by commitments to all original source seeds would require many more
revealed coordinates and a new linkage proof. That alternative is not used.

For the selected layout, all four roots use 65,536 RS rows. They contain:

| Root | Lanes | Message coefficients per lane | Seed coefficients per lane |
| --- | ---: | ---: | ---: |
| Static outer pool and sumcheck masks | 4 | 181 | 22 |
| First dynamic switch | 1 | 30 | 22 |
| Second dynamic switch | 1 | 17 | 22 |
| Third dynamic switch | 1 | 13 | 22 |

The message counts include two OOD pads per switch and the proposed source
entropy reserves. The actual strict degrees are 203, 52, 39, and 35. A dyadic
FFT capacity of 256 is a computational choice, not the declared code degree.
Both the implementation and proof must enforce the declared coefficient layout.

At agreement a=1/16 and q=20 common queries, the joint list bound is 73.453.
The largest strict degree gives rho=203/65,536. Two extra independent seed
coefficients per lane remain beyond the query budget; their use for hash
commitment privacy is a separate computational argument.

At the terminal gamma challenge, apply the scalar affine MCA bound to each
carried/fresh lane pair, using that lane's own strict degree. Sum these seven
bounds. BCHKS25's Johnson expression gives approximately 82.494 raw bits for
this union. The expression need not be monotone in degree near the radius;
using the largest degree for every lane without checking is not justified.

## 3. Four batching coins avoid a new power-generator assumption

The five outer claims consist of two mask-only anchors and three witness
claims. After their roots, claims, point, and covectors are fixed, derive four
independent coins (u,v,beta,gamma) together, after one ticket. Give the claims
weights (u,v,1,beta,gamma), in that order. There is no prover message between
these coins.

The main polynomial is

    F_b = f_0 + beta f_1 + gamma f_2.

This has two affine combinations. First combine f_0 and f_1 at beta. Condition
on beta, then combine the resulting fixed word with f_2 at independent gamma.
The change from coefficients (1-r,r) to (1,r) is invertible. For each of 16
source lanes, the existing scalar affine MCA hypothesis therefore gives a
union of two errors. One ticket covers the joint four-coin move because all
prover-controlled inputs are fixed at its prefix.

For any fixed nonzero vector of five claim errors e, the batched error is

    u e_0 + v e_1 + e_2 + beta e_3 + gamma e_4.

It vanishes with probability at most 1/|F|. If any random coefficient is
nonzero, condition on the other three coins and solve one nonconstant affine
equation. Otherwise e_2 is nonzero and vanishing is impossible. A union over
fixed candidate source tuples and pool tuples costs L_src*L_mask/|F|.

The local initial contribution used in the ledger is consequently

    32 beta_source + L_src L_mask / |F|.

This does not inherit the old alpha-power transcript unchanged. The private
claim batching API and registration must implement these four weights.

## 4. Make the capacity list packing domains explicit

The accepted main-code assumption supplies a capacity list bound for scalar
RS codes. For v lanes, packing

    g(Y) = sum_{j=0}^{v-1} Y^j p_j(Y^v)

maps a common good row to v scalar good points, provided the row domain has
the required lifts. Choose every main coset shift as a 64th power in Goldilocks.
Then every width v in {1,2,4,8,16,64} has an explicit lifted coset. At the
largest domain, 64*2^23=2^29 roots fit within Goldilocks' 2^32 root subgroup.

For example, a row coset s^64 H_n lifts to s^(64/v) H_(vn). The v-th power map
covers each row exactly v times. The packed polynomial has strict degree vd,
and the received scalar word is defined by the same packing of its row values.
The codeword map is injective. Thus the assumed scalar list bound transfers as

    L_main(v) <= v n / (a-d/n).

The three initial arity-16 sources use padded joint width 64 for initial claim
batching. After that batching, width 16 suffices. Existing arbitrary coset
constants must not be assumed to satisfy this premise; the new registration
must choose and check the powered cosets.

## 5. Candidate event ledger

The challenge field is the quadratic Goldilocks extension. The candidate uses
the following actual main-code degrees and agreement thresholds:

| Stage | Rows | Strict degree | Agreement | Source queries |
| --- | ---: | ---: | ---: | ---: |
| 0 | 2^23 | 1,048,604 | degree/rows + 0.0001 | 26 |
| 1 | 2^22 | 65,551 | 0.016 | 13 |
| 2 | 2^21 | 4,107 | 0.0021 | 9 |
| 3 | 2^20 | 266 | 0.0006 | 8 |

Initial sources have query_count+2 base-field seeds per lane; extension-field
destinations have query_count+2 extension-field seeds. The final fresh-main
tree uses one scalar position per leaf. This avoids exposing neighboring fresh
positions that can be combined with the public blinded polynomial to disclose
additional carried positions.

Let M denote the joint mask bound above, L_i(v) the main list bound, and beta_i
the assumed scalar capacity MCA error. The model prices these transitions:

| Transition | Raw contribution |
| --- | --- |
| Initial four-coin move | 32 beta_0 + L_0(64) M / Q |
| Epsilon at stage i | L_i(16) M / Q |
| Scalar fold with parent width v | (v/2) beta_i + 3 L_i(v) M / Q |
| Two-point OOD tuple | (L_destination(16) M)^2 / 2 * (D/(Q-domain_size-2))^2 |
| Constraint batching | (source_queries+2) L_destination(16) M / Q |
| Main spot checks | a_i^(source_queries_i) |
| Terminal gamma | beta_main + beta_masks + L_final(2) M / Q |
| Common mask spot checks | (1/16)^20 |

Here D conservatively bounds the concatenated destination message, folded
source randomness, and OOD padding. The two OOD points must be derived together
before either answer is absorbed. Sequential answer-dependent point sampling
does not inherit this tuple bound without another argument.

Tickets follow each scalar wire and precede each epsilon, initial batching,
constraint batching, terminal gamma, and query move. The final main and mask
queries share one ticket. There are 29 nonce slots, versus eight in the old
profile. OOD tuple errors are charged without a ticket.

At total oracle budget T=2^100, the model transfers each ticketed raw error
delta with the existing classical ideal-cipher coefficient

    delta * (2^(-g) + T/(4*2^128)) / (1-T/2^128).

It then adds all priced events rather than selecting their maximum. It also
reserves the existing outer-relation contribution, the AES key-collision
coefficient, and a conservative binding/compiler allowance of 2^-126.

The conditional indexed-hash privacy contribution is
2*(3*2^16+2^20)/2^128, approximately 2^-106.752. This requires the proposed
indexed hash construction and the companion hidden-row entropy argument;
it is not a statement about the current unmodified hash tree.

| Ticket schedule | Priced combined coefficient | Expected AES candidate tests |
| --- | ---: | ---: |
| Uniform difficulty 30 | 104.380 bits | 29*2^30 |
| Optimized target 101 | 101.495 bits | 1,132,462,080 |
| Optimized target 102 | 102.412 bits | 2,315,255,808 |
| Optimized target 103 | 103.264 bits | 4,898,947,072 |

These are query coefficients, not failure probabilities of those sizes against
a 2^100-query adversary. The optimized target-102 difficulties range from 24
to 28. They are numerical schedules, not benchmark timings. The optimizer
groups events sharing a ticket and minimizes the continuous sum of expected
ticket trials, then rounds each difficulty upward.

## 6. Complete size projection and rejected alternatives

| Component or change | Expected bytes |
| --- | ---: |
| Old non-mask costs after removing the general reduction | 67,514.73 |
| New mask coefficient and seed reveals | 15,008 |
| Common-row mask values | 2,239.68 |
| Four mask authentication frontiers | 27,711.54 |
| Final query increase and scalar fresh-main leaves | 1,312.58 |
| Additional nonce slots | 168 |
| Additional final source seed reveal | 48 |
| Unallocated codec reserve | 1,024 |
| Total | **115,026.53 bytes / 112.33 KiB** |

This leaves 15.67 KiB below 128 KiB. The model retains old root and framing
charges rather than crediting every eliminated root. The 1 KiB reserve is not
a measured codec cost. All authentication values are expectations under the
declared independent row sampling. Initial source storage remains unchanged.

Keeping eight separately authenticated mask roots, even with a shared domain,
costs about 145 KiB in the screened candidates. Unique-decoding mask parameters
cost much more. Packing every dynamic source seed into the static root has a
different large message cost and needs linkage analysis; it is unnecessary
for the candidate above. Precommitting the dynamic folded values themselves
would violate transcript chronology.

## 7. Remaining proof and implementation work

The list bound, four-coin zero test, source-domain lift, and local common-query
test are explicit arguments. The numerical model is not a replacement for the
complete protocol proof. The main unresolved composition task is to write the
round-by-round state function using joint common-row mask candidates, including
dynamic roots and the terminal paired-pad transformation. That state function
must preserve the main-source relations, not only mask proximity.

The accepted main capacity hypotheses remain assumptions. Their invocation
must use actual randomized subcodes and the checked lifted domains. The
new static commitment must preserve fresh masks and unread terminal pads under
all preceding transcript conditioning. The indexed-hash privacy/compiler
argument must cover all opened values and programmed/hash-query events.

The implementation must then bind the four-coin move, common mask domain,
common query tuple, actual degrees, scalar leaves, seed reserves, OOD tuple
sampling, and each ticket position into one new profile. A small full proof
and a full-view privacy regression should precede a full-size proof.

Run `python zkvm/wrapper/tools/small_wrapper_masks.py` for the cost screen and
conditional event ledger. Run `python -m unittest discover -s zkvm/wrapper/tools
-p test_small_wrapper_masks.py -v` for four checks. They include exhaustive
small RS lists and exhaustive four-coin zero tests, plus a counterexample to
inferring joint agreement from separate agreement. Outputs are under
`results/small-wrapper-masks/`. No benchmark or repaired full proof was run.
