# Compressing the public blinded mask vector

The terminal mask reveal can be replaced by a transparent lane sumcheck.
This reduces the proposed pool 211 wrapper to a deterministic complete-submission
bound of **104,520 bytes (102.0703125 KiB)**. Its expected size is 101,044.74
bytes. The conditional event coefficient is 104.8800 bits at uniform
difficulty 30, slightly above the frozen v2 coefficient of 104.7807 bits.

The construction below is a proposal. The frozen v2 backend and ledger are
unchanged. Its inputs are the existing paired mask roots, the existing gamma
challenge, and the existing public joint linear claim. It adds no curve,
capacity assumption on masks, or new hiding commitment.

## 1. What can be compressed

For each physical mask lane i, let v_i be its carried coefficient vector and
b_i its fresh pad. Both are committed before gamma. The existing terminal
protocol publishes every coefficient of

    z_i = b_i + gamma v_i.

The verifier checks one public linear relation on these vectors. That relation
already includes all logical mask projections and the main terminal term.
Consequently, the verifier needs a proof of this relation, not necessarily
every z_i coefficient. The current privacy argument permits the entire z_i
vectors to be public. A transparent proof computed from those vectors needs
no additional zero-knowledge masks.

For the recommended pool 211 geometry, there are seven physical lanes: four
static lanes and three dynamic lanes. Their message lengths are 69,31,17,13;
the static length applies to each of its four lanes. Each honest lane has 20
seed coefficients, for strict degrees 89,51,37,33. Set D=89 and pad the honest
coefficient vectors to D. Add an eighth, identically zero virtual lane.

Let lambda_i in F^D be the coefficient covector for lane i. Combine the
private-pool covector and all four logical sumcheck covectors into the static
lanes using the fixed packing map. Dynamic covectors occupy their respective
message prefixes. All encoding-seed coordinates and the eighth lane have
zero covector entries. After the unchanged main blinded vector is revealed,
the public required mask claim is

    mu_mask = fresh_claim + gamma * old_joint_claim
              - <lambda_main, z_main>.

The statement to prove is sum_i <lambda_i,z_i>=mu_mask.

## 2. Three transparent rounds

Interpret the eight lanes as a three-variable multilinear table, separately
for each coefficient position. Let z(X,k) and lambda(X,k) denote these tables.
The prover runs ordinary sumcheck, only over the three lane variables, for

    P(X) = sum_{k=0}^{D-1} z(X,k) lambda(X,k).

Each round polynomial has degree at most two. Transmit its constant and
quadratic coefficients. The running endpoint claim determines its linear
coefficient. After that wire and its own ticket, sample the scalar challenge.
The prover and verifier fold z and lambda with the same multilinear weights.

After three rounds, reveal the D coefficients of z_r. The verifier checks
the residual equality <lambda_r,z_r>. The existing final query ticket then
precedes the main query tuple and common mask tuple. At each mask row x,
authenticate every carried and fresh lane under the existing paired roots,
and check

    z_r(x) = sum_i eq(r,i) * (b_i(x) + gamma v_i(x)).

Both carried and fresh values must now be transmitted. The verifier cannot
reconstruct each fresh value from the single folded polynomial. This extra
communication is included in every cost below. No new Merkle root is needed.

## 3. Common degree is sufficient

Soundness may interpret every mask lane as a candidate in RS_D, even when its
honest encoder has a smaller occupied degree. A dynamic lane's coefficients
after its message prefix are only encoding nuisance coordinates. No outer,
sumcheck, OOD, or switch relation reads them. Enlarging those coordinates does
not enlarge the external witness relation. Honest proving continues to use
exactly q+2 independent seed coefficients and high zero padding.

This enlargement is specific to mask encoding seeds. It does not enlarge a
dynamic message prefix containing folded source seeds or OOD pads, and it
does not enlarge the main witness-code degrees. Their declared projections
and lengths remain unchanged.

The product-code distance is controlled by D. Thus the existing common-row
Johnson bound remains applicable, with no multiplicative lane-count factor:

    M <= (a-D/n)/(a^2-D/n).

All lane-wise affine-MCA calls now use the Johnson error beta_D for that same
RS_D code. This replaces the heterogeneous sum of errors; the model does not
keep the smaller old errors after enlarging the code.

Specifically, use [BCHKS25, Theorem 4.6](https://eprint.iacr.org/2025/2055)
with its generator-degree parameter M=1 and reduced rate (D-1)/n. This M is
not the list bound denoted M above. The invertible affine transformation
(1,r) -> (1-r,r), documented in `BCHKS_MULTILINEAR_TRANSFER.md`, gives the
scalar fold used here. Apply that scalar theorem conditionally at each new
prefix. No whole-block grinding discount is used.

## 4. Extraction and event accounting

At the first new round, the virtual row words b_i+gamma v_i are fixed by the
previous commitments and gamma. The new challenge follows the complete wire.
The terminal query either gives agreement at least a, or succeeds on a bad
word with probability at most a^q.

Outside affine-MCA bad events, interpolate the folded row word backward on
its common agreement set. Every recovered lane lies in RS_D. At a round with
v parent lanes, the error contribution is

    (v/2) beta_D + 2 M/|F|.

The first term covers scalar MCA for each pair. The second term covers a false
degree-two sumcheck wire for any fixed predecessor candidate. Johnson bounds
that entire vector list by M; there is no independent logical-mask list.
For three rounds, v is 8,4,2. Charging the dummy-zero pair as an ordinary pair
is conservative. Each round gets its own ticket.
The candidate for the eighth lane is necessarily zero: it agrees with its
public zero row word on more than D points, and has degree below D.

Retain the resulting seven-lane tuple and apply gamma MCA on its common set.
The gamma contribution becomes

    beta_main + 7 beta_D + L_main_pair * M/|F|.

The carried/fresh pairs are fixed before gamma. The candidate bound M applies
to their complete fourteen-component product code. Outside this event, the
decoded carried tuple has the required original linear claim. The existing
backward PCS and outer extraction then applies to that same tuple.

There is no requirement that each lane retain its smaller honest degree.
The enlarged seed coordinates are discarded by the message projections.
Therefore no extra random padding-check challenge or unpriced high-degree
constraint is needed.

## 5. Privacy and concrete cost

Use an augmented view of the new experiment that reveals all z_i out of band
after gamma. Do not absorb that fictitious reveal into the operational
transcript. The existing field simulator generates those vectors online;
it then computes the new ordinary sumcheck messages and runs the actual new
challenge/ticket sequence. Final query rows may depend adaptively on that
sequence. This is not literal postprocessing of a completed old Fiat–Shamir
proof, whose challenges would have different prefixes.
The extra fresh query values satisfy b_i(x)=z_i(x)-gamma v_i(x), so they were
already determined by the old public vector and carried query values.

For adaptive transcript queries, use the same full-view seed translation as
the existing compiler. It fixes every z_i, every exposed carried row, and
therefore every new round wire, final folded coefficient, and fresh row.
The new transcript is compatible with that coupling. Honest seed budgets
remain q+2; the minimum hidden leaf still has one extension-field direction.
The compiler retains its domain/addressing and randomness assumptions.

Use n=65,536, q=18, a=3/64, and twenty honest seeds per lane. Then D=89 and
M=2983/55. There are sixty ticket slots: the existing 57 and three new scalars.
The second public MulPerm sumcheck retains its existing epsilon with zero
masks; its ungrounded contribution is (1+28*15)/|F|, without M.

| Complete-submission component | Maximum bytes |
| --- | ---: |
| Fixed bytes and main authentication inherited from v2 | 71,800 |
| Four mask authentication paths and both sides' values | 31,168 |
| One folded mask coefficient vector | 1,424 |
| Six sumcheck field elements | 96 |
| Three additional ticket nonces | 24 |
| Two new fixed-width vector counts | 8 |
| Total | 104,520 |

The proposed codec retains all existing empty mask-vector slots and the second
outer auxiliary field. It adds a counted wire vector and counted folded
coefficient vector. The three ticket slots are parameter-derived. This prices
an explicit wire schema; the implementation must bind a new version and
validate exactly these counts. It must not accidentally retain the old mask
coefficient payload or omit the newly necessary fresh query values.

The same complete event ledger gives 104.88003917 coefficient bits for uniform
difficulty 30. Its optional target 102 schedule reaches 102.38338894 bits with
2,780,823,552 expected AES tests. These are query-bound coefficients and
analytical work estimates, not attack probabilities or benchmark measurements.

## 6. Implementation and proof gates

The fixed packing projections must be combined into one physical covector,
including existing scale factors and the main-term subtraction. The four
paired roots, containing seven lanes, must supply one common row tuple on the
same evaluation domain;
the current multiplicative mask policy prepares every domain with shift one.
The padded eighth lane must be a fixed public zero word.

The verifier must bind every new wire before its scalar ticket/challenge,
check the final coefficient vector length D, evaluate that degree-D polynomial,
and authenticate both paired values. The gamma and lane-fold ledgers must
use the common enlarged code, not the shorter honest encoding degrees.

These are new implementation obligations. The algebraic transfer above uses
the existing Johnson MCA bound; it introduces no extra masking theorem or
mask capacity conjecture. Independent review and an emitted full proof remain
necessary before describing an implementation as conformant.
