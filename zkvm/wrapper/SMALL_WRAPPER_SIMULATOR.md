# Constructive simulation and removal of public masking

The second MulPerm sumcheck can run with its masks fixed to zero. Its
polynomial is a function of the public permutation index and the public
transcript prefix; its messages reveal no additional witness information.
The change removes 448 private coefficients from the full-size outer pool.
The concrete first variant retains the existing message format and combining
challenge, but requires its auxiliary target and terminal mask residual to
be zero. A later variant could use an ordinary unscaled sumcheck.

This report examines that change and gives an online simulator for the
private common-point continuation. It does not modify the frozen v2 protocol.
The simulator uses a programmable random oracle for addressed Merkle nodes,
ordinary ideal transcript outputs, and independent ideal random tapes. These
are its models, not consequences of collision resistance alone.

## 1. The second sumcheck is a public computation

Let F be the Goldilocks quadratic field. Let x denote the flattened row/slot
variables and g the group variables of the public permutation index. The
first transcript determines alpha, its terminal point beta, and the public
masked flattened witness value. The group evaluations P_g(beta) are public
index-product evaluations. After those values are absorbed, the transcript
determines the group-combination point eta.

For within-group position t, define A_t(g) to interpolate the corresponding
coordinate of alpha across the public groups, and Sigma_t(x,g) to interpolate
the public permutation-index bit at that position. Missing positions use
zero for both quantities. Write

    eqbit(a,b) = 1-a-b+2ab.

The second kernel evaluates

    H(x,g) = eq(beta,x) eq(eta,g)
             product_t eqbit(A_t(g), Sigma_t(x,g)).

At Boolean g, the product is the appropriate public partial permutation
product. Its Boolean sum is

    C2 = sum_g eq(eta,g) P_g(beta),

which is exactly the public second claim. At the final point (gamma_x,gamma_g)
the verifier evaluates the displayed expression from public index evaluations.
There is no witness polynomial, witness-mask coefficient, first mask
coefficient, or second mask coefficient in H.

The source-level dependency check is concrete:

- `mulperm.rs::prove_mulperm_with_witness_mask` overwrites the complete
  witness-bearing first-table segment with `eq(beta,.)` before creating
  `SecondSumcheckKernel`. The other first-stage product tables were public
  index products even before this overwrite.
- `SecondSumcheckKernel` receives the index, alpha, beta, eta and scratch. It
  receives neither witness columns nor gate-mask buffers.
- `materialize_bound_x_tables` regenerates the x-tables from public index
  bitplanes and public group weights. The optimized group-message paths use
  those same public quantities.
- `second_terminal_evaluation` uses only the public index shape, alpha,
  beta, eta, gamma and public index evaluations.

The masked flattened witness value affects eta through the transcript. That
value is already part of the simulated public prefix. Dependence on a public
value does not require a fresh privacy mask. More strongly, for every fixed
prefix, random-oracle table and ordinary-sumcheck challenge sequence, the
entire second-sumcheck transcript is deterministically computable from that
prefix and the public index. This includes the existing masked format when
all its masks are zero. A simulator can run the same computation. Its
running time may be linear in the explicit public index; this is a
polynomial-time simulation claim, not a cheap-verifier claim.

### Required verification change

The proposed concrete `PUBLIC_SECOND` mode retains the existing sumcheck
codec and challenge epsilon2, fixes all second masks to zero, and requires

    second_auxiliary_target = 0,
    second_terminal_running_claim - epsilon2 * H(gamma_x,gamma_g) = 0.

Both checks belong to outer verification. The mode is bound into the key and
checked at key/workspace boundaries. The second private-pool span is omitted.
The public main polynomial remains multiplied by epsilon2 in this variant.
For epsilon2!=0, the terminal check is equivalent to the ordinary check.
For epsilon2=0, it cannot detect an incorrect second claim; soundness must
charge an additional 1/|F| at that challenge prefix. Privacy needs neither an
abort nor inversion on this branch. Honest second claims are correct for every
epsilon2 and the simulator computes the same zero-scaled messages.

A later ordinary unscaled variant would instead require

    terminal_running_claim = H(gamma_x,gamma_g).

The frozen masked policy returns the residual difference as a private
mask-only anchor, which the PCS proves later. Merely deleting the masks or
zeroing their covector while retaining that deferred acceptance rule is not
the specified change. The public-second variant must enforce the two zero
conditions above; it must not discard a nonzero second residual.

For an incremental implementation, retain five private-claim positions but
make the second anchor the public identity `0=0` after those checks: no source
term, value zero, and zero covector over the remaining private pool. The first anchor and three
masked witness claims remain unchanged. The four-coin weights `(u,v,1,b,c)`
still work; v multiplies a known-zero claim. Removing that dummy slot later
requires a corresponding typed batch-layout change, not another privacy idea.

In the full-size relation, the first masks use 26*(7+1)=208 coefficients and
the witness masks use three. The private pool becomes 211 instead of 659.
Four-lane alignment then gives 212 private/padding coordinates plus 64 fresh
PCS coefficients: 276 coordinates, or 69 message coefficients per lane.
With the unchanged 22 encoding seeds, the static strict degree becomes 91.
The direct saving in its terminal coefficient reveal is 448*16=7,168 bytes,
before changing mask domains or codec fields. The conservative variant keeps
the second auxiliary field in the codec as a checked zero and keeps its
epsilon challenge. The second-sumcheck wires still have the same degree bound;
removing masking does not remove their soundness check.

## 2. Observer, simulator state and primitive interfaces

The simulator receives the registered public circuit/index, instance, public
parameter identity and protocol mode. It receives no witness or private mask
pool. The observer may query the transcript, tree-key and addressed-node
oracles before a proof, between its public messages, and after completion.
The prover's honest ticket-search algorithm is part of the simulated
execution. The simulator uses that algorithm and the ordinary transcript
oracle; it does not program challenges or choose another nonce distribution.

The simulator keeps:

1. The exact public transcript state, stage counters, and public verifier
   residuals, including all challenge-dependent covectors.
2. A fresh proof nonce and tree records keyed by parameter ID, nonce, role,
   tree index, kind, depth and node position. A record stores an assigned
   random digest and, if materialized, its canonical hash input.
3. A row-answer dictionary for each original main or mask code. Its entries
   are indexed by actual RS rows and lanes; repeated requests reuse answers.
4. The three simulated masked witness evaluations, held internally from the
   first terminal onward and emitted in the actual protocol order.
5. At the terminal stage only, the complete blinded coefficient vector Z,
   the public joint covector l, fresh claim d and challenge gamma.

It need not keep a guessed witness or solve for a single concrete private
pool. The proof of its distribution couples its outputs to such a pool for
each satisfying witness separately. That coupling is not an extra simulator
input. The procedures below use only uniform samples, public arithmetic,
one public linear equation at the terminal step, and hash-table programming.

## 3. Simultaneously simulating the five delayed claims

The first masked sumcheck has a public initial claim zero for every satisfying
witness and every witness-oracle mask. Let it have m rounds and degree bound
D, with independent degree-D masks z_j. For

    U(X) = sum_j z_j(X_j),

the real prover sends its Boolean sum A and D compressed coefficients per
round, omitting the linear coefficient. The running claim reconstructs that
coefficient. For any fixed history, the next compressed wire is uniform in
F^D. One way to verify this is to write

    U(X) = kappa + sum_j sum_{h=1}^D b_{j,h} X_j^h.

The map from `(kappa,b)` to A and all compressed mask wires is bijective for
every challenge sequence: round j reveals the h>=1 coefficients with
nonzero factor `2^(m-1-j)`, and A recovers kappa. The original m constant
coefficients have an equal-size `|F|^(m-1)` fiber. Adding the real main
polynomial translates the wires without changing that distribution.

This supplies an executable procedure. Sample A uniformly, absorb it, run
the prescribed ticket/challenge step, and sample each compressed wire
uniformly in F^D. Reconstruct the omitted coefficient from the public running
claim, obtain the next actual transcript challenge, and update that claim.
Do not divide by the combining challenge epsilon: the procedure also covers
epsilon=0. For a carried auxiliary value, treat it as a constant main term
whose Boolean sum is that auxiliary value; only their public joint sum is
used by the simulator.

At the first terminal point r, let h=r_l(1-r_l). If h=0, follow the real
public abort rule. Otherwise sample `(y0,y1,y2)` uniformly in F^3. Compute
the flattened witness evaluation from the public slot weights and these
values. Compute the public permutation-group evaluations from the index.
Emit these quantities in protocol order; keep the individual yi internally
until their prescribed outer message. Run the frozen random-masked second
sumcheck by the same sampler. In public-second mode, emit its auxiliary target
zero and run the existing masked kernel with zero masks by direct public
computation, obtaining epsilon2 from the actual transcript.

The first mask-only anchor is derived, not sampled:

    mu1 = first_masked_residual - epsilon1 * public_expected_terminal(y).

The v2 second anchor is derived in the same way. In public-second mode it is
zero after the scaled terminal equality and zero-target checks. All covectors are computed
by verifier replay on this very transcript. The witness claims are

    yi = fi(r) + h ci.

These five relations are consistent simultaneously. The needed adaptive
counting argument takes place in the ideal-handle game, before accounting for
oracle guesses at hidden encodings. Fix the public prefix, the observer's
random tape, and the transcript/cipher oracle functions. Let t be a possible
complete first-sumcheck field transcript. Its epsilon, round points, ticket
searches and observer oracle calls are then determined by its successive
public prefixes. Do not condition separately on a challenge vector sampled
independently of those messages.

For each fixed oracle-mask vector c and satisfying witness, subtract the
ordinary main-polynomial wires, evaluated at the points determined by t.
The preceding bijection recovers exactly one reduced additive mask
`(kappa,b)` and exactly `|F|^(m-1)` original mask vectors. Every recovered
vector reproduces t adaptively: induction over the public prefixes gives
the same next oracle inputs, ticket, challenge and transmitted wire. Thus
every possible t has the same number of mask preimages for every c, even
though its terminal point r depends on earlier mask messages. The root
handles and unqueried future tapes do not affect this count. An oracle hit
on their hidden payload is accounted for separately in Section 6.

For h!=0 and each prescribed y, the equations
`ci=(yi-fi(r))/h` select exactly one c. Consequently each pair `(t,y)` has
the same `|F|^(m-1)` first-mask preimages, independently of the witness.
In the real experiment its probability is
`|F|^(-(mD+1+3))`, conditional on the fixed public prefix and oracle functions,
for each nonaborting t. This is exactly the online sampler's probability.
The mask vector in this fiber also gives the derived first anchor, since
the reconstructed terminal sumcheck identity is exact. In v2, independent
second masks contribute their own constant-size adaptive fiber. In
public-second mode the second transcript is the deterministic public
computation already described. This supplies one joint coupling, including
the nonlinear first gate terminal, without asserting independence merely
from a fixed-challenge rank calculation.

Challenge-dependent covectors cause no circularity here. For a fixed
simulated public view they are fixed, and the pool supplied by the coupling
satisfies all five relations for those exact covectors. The simulator neither
chooses each anchor independently nor samples the pool independently after
the transcript. Both of those alternatives would be unjustified.

The future 64 PCS coefficients are independent of this complete outer view.
Their coordinates are disjoint from the outer pool, no outer computation reads
them, and the static code is not opened during the outer protocol. In the
ideal handle game the static root reveals nothing about them. In the actual
addressed-RO game the first-hit bound below accounts for premature information
through that root.

## 4. PCS field-message simulator

After the public claim schedule and its ticket, obtain `(u,v,b,c)` from the
actual transcript. Use `(u,v,1,b,c)` consistently to form the public combined
value and covector. Copy the early static root into its logical alias slots.
The private common-point entry emits no separate main or auxiliary value.

Run each masked PCS fold by the uniform-wire procedure above. Its main
polynomial and carried auxiliary may have arbitrary joint distributions;
the new stage's mask coefficients are independent of the entire preceding
view. Obtain its terminal residual and mask covectors by ordinary verifier
replay. No main-polynomial evaluation is needed by the simulator.

At each switch, issue the destination and dynamic paired-mask handles. Obtain
the entire legal two-point OOD tuple before emitting either answer. Sample
the two OOD answers uniformly in F. The real two-coefficient independent pad
has an invertible evaluation matrix at these distinct nonzero points, so its
answers have exactly this joint distribution, even after fixing the source
encoding randomness and message. Derive the source query rows at their actual
prefix. For each new original source row, sample its independent lanes in
the source field; reuse a stored answer for a duplicate row. Run constraint
batching and the next masked fold from these public values.

The query sampler's justification uses the encoding

    E(X)=M(X)+X^m R(X).

For k distinct nonzero queried rows, the k-by-s seed matrix has full row rank
whenever s>=k. In the protocol s is the complete aggregate budget plus two.
An OOD answer does not consume an additional source-seed dimension: its
independent pad can absorb any change to R. The next dynamic mask has its own
independent encoding seeds. Future masked folds reveal no further value of R
beyond their already public query/OOD constraints.

At the base case, combine all logical covectors into one physical covector l
on the final main message and four physical mask containers. The containers
have seven lanes: four static lanes and three dynamic single lanes. Append zero
coordinates for their encoding seeds. Let C be the public residual claim.
The original latent coefficient vector V satisfies `l V=C`. The real terminal
pad B is uniform and independent of the preceding field view. The pad's
precommitted static coordinates remain unread until this stage; logical
static aliases refer to the same physical pad coordinates.

Issue the fresh-main handle. Sample d uniformly in the image of l: uniformly
in F when l!=0 and zero otherwise. Absorb d, run the actual gamma ticket and
challenge, then sample Z uniformly subject to

    l Z = d + gamma C.

An explicit sampler chooses every coordinate except one nonzero pivot of l
uniformly, then solves for that pivot. When l=0, valid histories have C=0 and
Z is unconstrained. The current code samples the static terminal pad even at
the alignment coordinate, so that coordinate of Z is uniform; only the
original static coordinate is fixed to zero. High polynomial padding outside
the declared coefficient ranges remains zero.

For every fixed V in its conditional distribution, `Z=B+gamma V` has exactly
the sampled affine-space distribution. Therefore revealing Z does not change
the conditional distribution of V. Derive the terminal query rows in the
actual transcript order. Sample original main/mask rows using their remaining
interpolation freedom, and compute fresh values from

    E_B(x) = E_Z(x) - gamma E_V(x).

For the final original main tree, `E_V(x)` here means the public multilinear
fold of its 16 authenticated lane values. The fresh-main tree has one element
per row. Both sides of each paired mask tree use the same row. This operation
does not ask for neighboring rows or a second independent query set.

## 5. Hidden-leaf entropy and adaptive queries

Fix the complete simulated field view, all ordinary transcript/cipher oracle
answers, and its adaptively selected query sets. For one original code lane
with exposed row set S, the seed translations preserving those values are

    delta R(X) = product_{x in S}(X-x) U(X).

At least two coefficients of U remain. At any unqueried nonzero point y,
varying its constant coefficient changes `E(y)` through the nonzero factor
`y^m product_{x in S}(y-x)`. Thus it spans the entire lane field.

For an old source lane, let delta R_f be the induced change to its folded
source seed polynomial, with s seed coefficients and a message prefix of
length m. The actual OOD polynomial is

    M(X) + X^m R_f(X) + X^(m+s) P(X).

The two pad coefficients follow all s folded seeds in the concatenated
coefficient layout. Translate the two-coefficient pad P by the unique delta P
making both OOD answers unchanged. If t_1,t_2 are the complete distinct
nonzero OOD tuple, this means

    t_j^m [delta R_f(t_j) + t_j^s delta P(t_j)] = 0,  j=1,2.

The matrix for delta P is a Vandermonde matrix with nonzero row scales
`t_j^(m+s)`, so it is invertible. In-domain query constraints contain only
M and R_f; the OOD pad is excluded from those constraints.

At every authenticated source row x, the complete lane-preserving seed
translation also gives `x^m delta R_f(x)=0`. The actual switch auxiliary
covector is the same public weighted sum of these OOD and query terms.
Therefore its total change is

    sum_j a_j t_j^m [delta R_f(t_j)+t_j^s delta P(t_j)]
      + sum_x b_x x^m delta R_f(x) = 0.

This is a joint cancellation: the folded-seed and OOD-pad contributions may
each change. No claim that they vanish separately is needed. The destination
main message and its constraint answers stay fixed. The preceding carried
auxiliary stays fixed, so the outgoing main-plus-auxiliary claim is also
unchanged. This matches `write_hiding_code_switch_fold`, which checks that
sum against the batched public answers.

The changed folded seeds and OOD pads are message coordinates of the next
dynamic container. Translate that container's own independent encoding
seeds to cancel their change on every exposed dynamic row. Its k-by-s
evaluation matrix is surjective, so choose a fixed linear right inverse
after fixing the row set. Subsequent stage sumcheck masks can stay fixed:
their main polynomials and carried joint auxiliary did not change. These
fresh masks occupy independent coordinates, including when precommitted
in the static container. Finally translate terminal pads by
`-gamma delta V`, preserving Z. The terminal fresh claim also stays fixed
because the joint invariant gives `l delta V=0`. Applying the opposite
translation reverses every step. These are measure-preserving bijections
on independent uniform tapes, proving entropy after the whole field view.

Static and dynamic containers' own encoding seeds never enter outer or
sumcheck messages. Their directions therefore survive even when their
message coordinates are correlated with the outer transcript. For a paired
leaf, the original projection is uniform and the fresh projection is an
affine function of it and Z. Count its entropy once, not twice.

The narrow dynamic leaf has one F coordinate. The static leaf has four.
Later main leaves have sixteen F lanes. The initial source has 48 independent
base-field lanes; any two already supply `|B|^2=|F|` possibilities. A single
base coordinate must not be credited with extension-field entropy.

For gamma!=0 the fresh-main leaf is an invertible affine function of the
folded original main value. A nonzero fold weight exists because the weights
sum to one. For gamma=0 the final coefficients expose the fresh-only main
tree completely. Before that exposure, its fresh encoding seeds are uniform
and independent of d, since l is zero on them. Materialize and program the
entire fresh-only tree before emitting Z on this branch. A binary tree with
N leaves has 2N-1 addressed nodes; polynomial evaluation costs at most
O(N log N) field operations with the existing FFT domain. The profile's N is
bounded polynomially by the explicit public index size, so this exceptional
branch is polynomial work in that input, not enumeration of the field.
Honest ticket-search work is additional and identical to the real algorithm;
its fixed concrete difficulty is not being replaced by an asymptotic claim
that arbitrarily growing grinding difficulty is polynomial.

Programming is completed before the observer learns Z. Any conflict must
therefore come from a previous external query guessing one of these inputs
while the relevant fresh seed or child label was still hidden. The same
per-address first-hit bound in Section 6 applies; constructing N leaves
does not grant one external query N different addresses. After publication,
all deterministic public queries use the materialized table. Paired mask
leaves still contain the hidden original projection and stay lazy. No
gamma=0 abort or inversion is necessary.

## 6. Addressed Merkle simulation and its failure bound

At commitment, assign a fresh random root label under its unique address.
When an opening is needed, obtain its field payload from Section 4, allocate
path/sibling labels, and program each addressed leaf/internal input to its
assigned label. Repeated nodes and openings reuse their records. An already
public payload is handled consistently with the public hash computation.

An external oracle query receives an ordinary random-oracle answer. If a
later programming operation meets that same input with a different required
answer, fail. This is a prior hit on an honest hidden input. In the ideal
simulation the random labels and the external oracle record are independent
of the residual seed directions established above. Each external query names
one node, so its hidden-leaf success probability is at most 1/|F|. There is
no free test across every leaf. An unresolved internal input includes an
unknown independent 256-bit child label and costs at most 2^-256 per query.

For external leaf, internal and pre-instance query counts Q_l,Q_n,Q_pre,

    Adv <= epsilon_rng + epsilon_identity
           + Q_l/|F| + (Q_n+Q_pre)/2^256.

The identity term includes honest proof-nonce and derived tree-key collisions.
The ideal online field simulation contributes zero distance, including the
real public abort rules. No bound on the posterior after a failed real guess
is assumed: compare the ideal and real executions until their first
programming conflict. Digest collisions do not by themselves cause a privacy
abort when the simulator dictionary is keyed by address.

This is a classical programmable-ROM argument. It does not cover quantum
queries, leaking internal prover randomness, opening the same commitment
beyond its aggregate budget, or secret-dependent retry/abort policies. Its
runtime includes honest grinding and, on gamma=0, materializing the public
fresh-main tree. It is not a claim that simulation is cheaper than proving.

## 7. Public compression of the terminal Z vector

The complete Z vector is already available to the simulator at the terminal
stage. It can run an ordinary transparent lane-sumcheck or compression
protocol on Z, using the new protocol's actual transcript and challenges,
then emit a folded coefficient polynomial instead of all coordinates. It
can also transmit both original and fresh queried values: these are
deterministic from Z, gamma and the original queried values.

This is not literally postprocessing a finished v2 Fiat--Shamir proof. A
changed transcript changes the terminal query rows. The appropriate proof
uses an augmented audit view: reveal Z to the observer out of band, without
absorbing that full vector into the new operational transcript. Run the new
compression protocol and its random-oracle calls, then answer its chosen row
queries. Sections 4--6 already allow those rows to depend on the complete
public view and oracle record. Dropping the out-of-band Z from that view is
ordinary postprocessing.

This transfer requires the new protocol to use only Z, public data and fresh
public randomness before querying the original encodings. Its complete
distinct-row exposure must remain within every original seed budget. It must
not query an additional independent row set, reveal extra leaf neighbors, or
read original private messages during the ostensibly public lane proof.
Additional commitments to functions of Z can be constructed honestly by the
simulator; they require no hidden-input programming argument. Soundness of
the folded polynomial and its linkage to the original/fresh roots is a
separate obligation.

The concrete proposal in `TERMINAL_MASK_COMPRESSION.md` satisfies this privacy
interface: its degree-two lane polynomial reads only Z and the public dense
covectors, its three scalar challenges follow their complete wires, and its
single common mask query tuple follows the folded coefficient reveal. There
are four paired mask roots containing seven physical lanes; the eighth lane
is the public zero word. Enlarging a soundness candidate's unused seed tail
does not change the honest distribution or the privacy coupling.

For the proposed extraction, the relevant invariant is one common agreement
set through every backward lane fold. On that set, coordinate-wise scalar
MCA lifts each pair, while the predecessor vector list is bounded once by
the product-code Johnson bound. Applying that invariant again at gamma
links the decoded original/fresh tuple to the existing joint claim. This
review found no mismatch between that invariant and the proposed chronology;
it remains the stated conditional MCA argument, not an independently proved
new decoding theorem. An implementation must preserve the order and query
budget specified above.

## 8. What this audit establishes

The concrete checks above found no counterexample to the simulator for the
stated indexed profile and exposure budget. They also justify removing the
second outer masks and allow public terminal-Z compression under the stated
chronology. The second-SC removal does not rely on a new privacy assumption.
The terminal compression uses the stronger adaptive-view lemma, not an
assumption that the old noninteractive query rows remain unchanged.

This is an explicit simulator and manual coupling proof, not a machine-checked
proof or an implementation of the simulator. A future executable simulator
should replay the existing public verifier arithmetic for all covectors and
use the procedures in Sections 2--6; it should never reconstruct or guess the
private witness as an intermediate step. Implementations of the proposed
changes must still preserve those interfaces and exposure counts.

The isolated algebraic regression `tools/simulator_coupling_model.py` passes
100 adaptively generated transcripts over F_101, each coupled to three
satisfying witnesses through a nonlinear first main polynomial and one
five-claim private pool. It checks the common terminal blind, adaptive query
rows after public Z compression, gamma=0 seed translations, and cancellation
of the joint switch auxiliary with dynamic-row preservation. A separate
exhaustive F_5 case enumerates 15,625 first-mask tapes for each of five oracle
masks. All 3,125 adaptive transcripts have exactly five preimages for each
oracle mask; each of the 9,375 nonaborting transcript/y pairs also has five
preimages. These checks exercise the algebra and adaptive fiber count. They
are neither a backend proof nor cryptographic security evidence by experiment.

The December 3 notation correction explicitly places the OOD pad after the
folded-source seed prefix, matching `evaluate_coefficient_slices` and
`fill_switch_mask_covector`. The scaled Vandermonde remains invertible. This
correction changes neither the protocol nor its degree, size or error costs.
