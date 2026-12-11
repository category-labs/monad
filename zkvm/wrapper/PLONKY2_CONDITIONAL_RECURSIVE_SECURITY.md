# Conditional security of the recursive Plonky2 wrapper

The wrapper uses a masked terminal proof to certify the existing
recursive verifier. The terminal proof has a classical programmable
random-oracle analysis. To descend through the five earlier
Poseidon stages, this note uses an additional concrete-hash
idealization. The assumptions concern cap preimages and challenges
at individual prefixes. They leave the recursive arithmetic
unchanged and do not supply a child proof extractor by assumption.

Under this idealization the current inner parameters have about
55.27 bits in the sum of the finite public-coin coefficients before
adaptive budgets and hash losses. An affine terminal profile with
a 100-bit coefficient does not change that inner bound. These are
exponents of upper bounds on extraction failure. They do not give
attack costs. [Terminal knowledge theorem](PLONKY2_TERMINAL_KNOWLEDGE.md)
· [Frozen recursive verifier audit](PLONKY2_RECURSIVE_SOUNDNESS_AUDIT.md).

## Relation and experiment

Fix the registered source program and input mapping, the proof
profiles, the exact verifier data and the source-to-leaf target
map. The output witness is a satisfying assignment for the registered
extended R1CS, with its fixed program words and flag. The theorem
uses the compiler's correspondence between satisfying Plonky2
assignments and satisfying source assignments. It does not identify
that source relation with a broader ZisK or application semantics.

Number the stock Poseidon stages $0$ through $4$ and the masked
terminal stage $5$. For $0\le i\le4$, interpret acceptance as the
child verification relation enforced by stage $i+1$. Its input
contains the typed child proof and the query decomposition bits
selected by the circuit. A software verifier for this relation
recomputes the actual Poseidon transcript, checks the Plonky2
equations and verifies each query chosen by those constrained bits.
This is the predicate required for descent. The frozen native
compressed verifier alone uses a different index rule.

The registration includes the deterministic projections from a
parent assignment to its child proof, child query decompositions
and public-input targets. These projections use the parent builder
target map and copy equivalences. The leaf projection uses the source
wire map. The registration must establish that the satisfying
gate-and-copy assignment enforces the typed child verification
predicate and the source relation at the leaf. The recursive
verifier pins the child's key and registers the same child public
targets in the same order. The public-input gate binds their digest.
If a projected vector differs from the declared one while its
digest agrees, return the two vectors as a Poseidon collision.
Use $\epsilon_{\mathrm{PI}}$ for the resulting binding advantage
across the descent. The terminal parser also compares its packet's
public vector to the expected statement mapping. That comparison
does not remove the internal digest binding game.

The proof producer receives the registration and allowed advice,
uses the public concrete Poseidon program and accesses one tagged
terminal random oracle. A single execution includes any
preprocessing that generates oracle-dependent advice, the
submitted terminal proof, verification and extraction. Later
stage producers in the proof may run the earlier extractors and
use their outputs as auxiliary input. The budgets cover that
computation. They also cover failed trials and any virtual calls
needed by the extraction analysis. Either charge the computation
of advice to a uniform work bound, or define the independently
sampled registration parameters that precede no such advice.
The fixed unkeyed Poseidon registration here uses the former
formulation. The experiment doesn't replace any value inside a
Poseidon gate by an independent oracle answer.

## Concrete-hash instantiation assumption

For each Poseidon stage specify a time budget $T_i$ and a class
of producers with the auxiliary input and higher-stage extraction
access just described. The assumption consists of two parts.

1. **Cap awareness.** There is an efficient extraction interface
   for the producer's computation through a cap occurrence in
   the relevant challenge prefix. It assigns the cap's 16
   registered subtrees explicit vectors in their registered
   order, using fixed dummy values when necessary. The assigned
   vectors are fixed at that occurrence and reused in extensions
   of it. Use the registered fixed word for the preprocessed
   constants and sigmas. With probability at least
   $1-\eta_i(T_i,Q_i)$, every later successful authentication
   on a charged continuation agrees with its assigned vector.
   This covers early or speculative cap occurrences and the
   shared Poseidon use across stages. The extractor's access
   must allow the higher-stage reduction to invoke it. A trace
   of conventional library calls alone does not constrain
   adversarial computations.
2. **Challenge avoidance on decoded prefixes.** For each round
   $r$, fix the bad predicate below and its uniform-public-coin
   coefficient $p_{i,r}$. Let $U_{i,r}$ bound the distinct
   relevant concrete prefixes or work trials. The probability
   that the producer exposes any charged prefix satisfying
   the bad predicate under the actual concrete challenge is
   at most $U_{i,r}p_{i,r}+\gamma_{i,r}(T_i,Q_i)$.
   In the final group the predicate tests both work and the
   vector of admitted queries for one final prefix and nonce.
   The bound applies to selection after inspecting parts of
   that response, to reuse of the same concrete permutation
   elsewhere, and to candidates selected by higher-stage
   extraction. Count evaluations or charge precomputation that
   reaches a selected prefix without an explicit API call.
   The round predicates below are defined before proof
   acceptance and without using knowledge soundness of a stage.

The $gamma$ terms include any deviation from the assumed
public-coin law due to the shared overwrite duplex, transcript
aliasing or related calls. In particular, direct
conditioned-uniformity of the concrete Poseidon output is not
an independence fact used in the proof. The cap terms are an
explicit preimage-awareness hypothesis. Collision resistance
alone does not supply the committed vectors. There are no proved
concrete numerical values for these error functions in this
registration. An ideal independent-function example of the
assumption has $\gamma=0$ and an awareness error bounded by
the collision and late-preimage counts for positioned trees.
That example has the terminal-style oracle interface. It is
not a bound for the stock Poseidon implementation.
[Published straightline PCD idealization, §2.3](https://eprint.iacr.org/2023/1646)
· [Recursive model options](PLONKY2_RECURSIVE_MODEL_OPTIONS.md).

## Stage-local bad predicates

Let $F$ be Goldilocks, $q=|F|$, $K/F$ its quadratic extension,
and $Q=q^2$. In a stock stage the trace subgroup has size $n$
and the disjoint LDE coset has size $N$. At a common agreement
threshold $a$, let $A=\lceil aN\rceil>n$ and
$\rho=n/N$. A prefix list contains every degree-at-most-$n$
tuple agreeing with the fixed committed words at at least
$A$ common positions. With $a_*=A/N$,

$$
\Lambda=\left\lfloor\frac{a_* -\rho}{a_*^2-\rho}\right\rfloor
$$

bounds each list when $a_*^2>\rho$. Distinct tuples agree at
at most $n$ points. Counting shared-support multiplicities
and applying Cauchy–Schwarz gives the bound. Projection to
earlier words preserves agreement. The fixed columns are the
registered polynomials, since they are already known and
uniqueness holds on more than $n$ matching points. Salts
on the stock hiding leaf are authenticated as part of each
leaf payload and are excluded from evaluation words.

The stock challenger absorbs FRI settings, circuit digest,
public-input digest and the wires cap. It draws two base-field
permutation challenge pairs, absorbs the accumulator cap,
and draws two base-field quotient-combination challenges.
The quotient cap precedes the extension point $\zeta$.
Opening claims precede the FRI batch challenge. Each FRI
cap precedes its fold challenge. The final polynomial and
work nonce precede the work response and all query challenges.
[Pinned PLONK challenger](https://github.com/0xPolygonZero/plonky2/blob/5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f/plonky2/src/plonk/get_challenges.rs)
· [Pinned FRI challenger](https://github.com/0xPolygonZero/plonky2/blob/5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f/plonky2/src/fri/challenges.rs).

**Permutation.** For each of the two challenge pairs, the
80 routed columns are partitioned into ten chunks of eight.
Write $P_0=Z$, $P_{10}(X)=Z(gX)$ and $P_j$ for the nine
partial products. For one chunk the verifier checks that the
current $P_j$ times its product of identity factors equals
the next $P_{j+1}$ times its product of sigma factors. The
boundary term enforces $Z(1)=1$. With nonzero denominators
these equations telescope across the trace. For a fixed wire
tuple that violates a copy, the total products differ as
polynomials in the two challenges because distinct identity
labels identify their factors. For one pair, the union of
zero denominators and accidental total-product equality has
probability at most $160n/q$. The bad event requires both
pairs to hit their union for the same invalid wire candidate.
Thus the permutation coefficient is
$p_{\mathrm{perm}}=\Lambda(160n/q)^2$ under independent
uniform base-field pairs.

**Quotient and DEEP checks.** The two quotient scalars combine
the same ordered list of $J_i$ scalar equations. There are
two boundary equations and 20 chunk recurrences, in addition
to the gate slots, and no lookup constraints. Write
$J_i=22+G_i$ where $G_i$ is the registered gate-constraint slot
count. Choose a violated row of a fixed candidate with an
unsatisfied equation. Both powers combinations can vanish
on this row with probability at most $((J_i-1)/q)^2$. Thus
$p_{\mathrm{quot}}=\Lambda((J_i-1)/q)^2$. The verifier
reconstructs each quotient from eight chunks spaced by $n$.
The degree-at-most-$n$ decoding slack gives degree at most
$9n$ for each residual $C-(X^n-1)T$. This uses the registered
selector and gate degree bound. If either residual is
nonzero, fix one before $\zeta$. Charge its roots, and charge
all $\zeta\in H\cup D$ conservatively rather than relying
on the verifier's inverse checks at those points. The
coefficient is $p_{\mathrm{deep}}=(9n\Lambda+n+N)/Q$.
[Pinned vanishing equations](https://github.com/0xPolygonZero/plonky2/blob/5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f/plonky2/src/plonk/vanishing_poly.rs)
· [Stock degree slack](PLONKY2_MASKED_OPENING_SOUNDNESS.md).

**Opening batch and folds.** Let $e_i$ be the number of
opening claims. The stock batch uses one divided difference
per claim, at powers with contiguous, distinct exponents.
The second opening batch shifts the preceding powers by
its length. There are no raw-word terms. On a joint agreement
support obtained from the designated-set proximity theorem,
a degree-less-than-$n$ representative $U$ of a divided
difference determines the raw representative
$V=v+(X-z)U$ of degree at most $n$. If the same raw word opens
twice, its two derived representatives coincide because they
agree on more than $n$ points. For base-field raw words, the
coefficientwise Frobenius conjugate agrees at those points and
equals $V$. This gives compatibility with the claimed values,
including the two shifted grand-product evaluations, without
imposing the stricter repaired terminal degree rule.

For a FRI prefix, define the weight of an agreement set as
the fraction of original positions whose preceding checks
pass and whose paths reach the set. Let $B(E,v,d,a)$ be the
finite designated-set bound in the terminal note for a
curve of degree $E$ and a strict code degree $d$ on $v$
points. If no compatible raw tuple exists, the exceptional
batch scalar coefficient is $B(e_i-1,N,n,a)/Q$ for a transition
to weight at least $a$. For each fold, let $v,d$ be the
child domain size and child strict code degree. The fold
coefficient is $B(2^b-1,v,d,a)/Q$ for arity $2^b$. The
fold proof uses the designated child support, removes
zero-weight entries, and lifts simultaneous representatives
of all fiber coefficients. The preimage weight is at least
the child weight. This holds at the final polynomial,
which the typed relation fixes to the registered length.
[Pinned batch and query algebra](https://github.com/0xPolygonZero/plonky2/blob/5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f/plonky2/src/fri/verifier.rs)
· [Finite designated-set result, Theorem 4.6](https://www.math.toronto.edu/swastik/rs-proximity-gaps-2025.pdf).

**Work and recursive queries.** If the final prefix still
has agreement weight below $a$, fewer than $aN$ initial
positions can pass all links. Let $u\in F$ be a query
challenge with canonical integer representative in $[0,q)$.
The recursive $64$-bit decomposition can also represent
$u+q$ when $u<2^{32}-1$. The frozen domains all have
$N<2^{32}$, so the alternate index equals the canonical
index plus one modulo $N$. The same choice is carried
through the whole path. Canonical reduction modulo $N$
costs at most $1/q$ in acceptance probability. The
noncanonical option adds at most $(2^{32}-1)/q$. If
$t_i$ query challenges and the work response were all
fresh and independent after fixing the prefix and nonce,
the work-and-query exception coefficient would be

$$
p_{\mathrm{trial}}
  =\frac{2^{48}}{q}\left(a+\frac{2^{32}}{q}\right)^{t_i}.
$$

The work exponent is 16 at every stock stage. The work
constraint corresponds to membership in $[0,2^{48})$,
so it has no alternate integer encoding. Even if the
prover coordinates index choices across queries, each
challenge must individually have an admitted passing index.
This gives the product in the reference experiment.
In the concrete experiment the joint product is covered
only by the final-group challenge assumption.
[Recursive low-bits and work checks](PLONKY2_RECURSIVE_SOUNDNESS_AUDIT.md).

## Extraction and composition

Run the terminal log extractor on a terminal acceptance.
Project its satisfying assignment to the typed high-rate
child proof and the constrained index choices. At stage $i$,
use the cap-awareness interface and take the joint decoding
list through the quotient cap. Enumerate the compatible
tuples and return one satisfying the registered gate, copy
and public-input constraints. Reed–Solomon list decoding in
the open Johnson regime suffices. The extractor can build
the joint list by intersecting supports and discarding
small intersections, so it need not enumerate a full
Cartesian product. Its cost is polynomial in the explicit
oracle domains, stage logs and producer runtimes.

An accepting proof has a satisfying decoded tuple outside
the cap and round exceptions. Indeed, a compatible tuple
outside the algebraic exceptions has vanishing residuals
and hence satisfies the registered equations. If there is
no compatible tuple, the FRI path argument either exhibits
a bad transition or stays below $a$ through the final
polynomial, in which case work and the admitted query
vector exhibit the final event. Iterate extraction and
projection through stage zero in the same execution.
The oracle and Poseidon answers are never reprogrammed
during this descent.

Let $\epsilon_5$ be the terminal ROM bound for the actual
registered profile, including its Merkle and adaptive
challenge budget terms. Then the conditional chain bound is

$$
\Pr[\text{terminal acceptance and failed source extraction}]
\le \epsilon_5+\epsilon_{\mathrm{PI}}+
 \sum_{i=0}^{4}\left[
 \eta_i(T_i,Q_i)+\sum_r
 \left(U_{i,r}p_{i,r}+\gamma_{i,r}(T_i,Q_i)\right)
 \right].
$$

Use first failure along the descent for the union bound.
This needs no independence between different stages.
Pin the registration and all arithmetization and
projection data used by each reduction. Substituting a
concrete terminal hash for its external tagged oracle is
the separate ordinary ROM instantiation step. Keep that
heuristic out of the claimed Poseidon losses.

The worktree affine verifier derives 29 extension challenges at
one batch prefix, from nine equal-degree triples and two mask
parameters. An arity-$2^b$ fold derives $3b$ extension challenges
at its own prefix. The code appends each group's answers after
deriving all coordinates, with no intervening prover message.
The degree schedule matches the initial slack and integral child
bounds of the parameter screen. The verifier checks the exact
final coefficient length and authenticates the full reconstructed
fold blocks. With at most eight rejection draws per coordinate
and eight DEEP candidates, the affine field rounds use at most
$8(80+6\sum_i b_i)$ raw calls. This includes the sequential
permutation-pair addressing and the two quotient scalars.
It excludes work, query and authentication calls. The source
correspondence does not certify a selected profile's row fit,
packet size or performance.

## Concrete parameter ceiling of the current analysis

The table gives negative base-2 logarithms of per-group
coefficients for the actual frozen inner geometry. All stock
folds are arity 16 and all caps have height four. The
rightmost column sums the five tabulated contributions
within each row. The $J_i$-dependent quotient coefficient,
cap and instantiation losses and adaptive group counts are
additional. Rounding here reports the estimates rather
than the certified integer bit count.

| Stage | $n$ | Rate bits | Queries | Folds | Claims $e_i$ | $a$ | $\Lambda$ | Permutation | DEEP | Batch | All folds | Work and query | Sum |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Leaf | 524,288 | 3 | 28 | 4 | 257 | .3584 | 67 | 69.29 | 99.74 | 61.50 | 69.51 | 57.45 | 57.36 |
| Standard 1 | 8,192 | 3 | 28 | 2 | 259 | .3559 | 138 | 80.25 | 104.71 | 62.32 | 71.34 | 57.73 | 57.67 |
| Standard 2 | 8,192 | 3 | 28 | 2 | 258 | .3559 | 138 | 80.25 | 104.71 | 62.33 | 71.34 | 57.73 | 57.67 |
| Standard 3 | 4,096 | 3 | 28 | 2 | 258 | .3557 | 150 | 82.13 | 105.59 | 62.77 | 72.73 | 57.76 | 57.71 |
| High rate | 4,096 | 7 | 12 | 2 | 258 | .0903 | 241 | 81.44 | 104.83 | 61.80 | 70.37 | 57.63 | 57.55 |

Their coefficient sum, before the additions above, has exponent
55.2674. For example, a single common cap on the total number
of oracle groups would multiply that sum by the cap as a
conservative bound. Neither the terminal coefficient nor a
hash assumption implies a capacity-level query estimate.

At the limiting Johnson threshold, keeping 16 work bits
requires more than 56 queries at rate $2^{-3}$ and more
than 24 at rate $2^{-7}$ to leave a positive margin for
the other terms in a 100-bit coefficient. Increasing queries
alone leaves the permutation, batch and fold terms in the
table. One minimally disruptive proof-system retune would
keep quadratic Goldilocks and the recursive architecture,
raise the number of both base-field permutation and quotient
repetitions, and use stronger finite affine proximity
combiners with resized query schedules. For example,
three independent base-field permutation pairs would give
$\Lambda(160n/q)^3$ at the leaf, whereas the current
two-pair coefficient is about $2^{-69.29}$. This change by
itself gives no new whole-chain level. Reallocating DEEP
and query slack at a larger agreement threshold may avoid
an extension field change. The thresholds, arity schedule,
quotient and batch widths, inner verification circuits and
public packet all need a new registered parameter calculation.

## Terminal privacy and the source statement

The zero-knowledge experiment concerns the terminal packet.
The witness may be any satisfying assignment for the fixed
terminal relation, including a proof of an earlier stage.
The simulator never has to generate a child proof accepted
under both concrete and idealized Poseidon. It uses a fresh
tagged programmable terminal oracle, salts the three initial
commitments in its simulated transcript, and evaluates the
published verification and codec rules on the simulated
terminal values. The concrete-hash assumption above
is used for extraction. The privacy simulator requires no
Poseidon programming.

For a terminal affine profile with at most 15 queries, the
wire and accumulator condition counts are $t+2$ and
$2t+4$. The overlap parameter is $t+2$. The affine batch
retains coefficient one on the independent extension mask
$R$. Translation by the other terms preserves its uniform
degree-bounded law. Each changed fold deterministically
operates on that aggregate with fresh terminal challenges.
Consequently the transcript simulator extends to the affine
profile when the registered degree schedule, role encoding,
bounded rejection and masking implementation match these
conditions. At 15 queries the scalar accumulator term is
below $2^{-386}$, and the conservative masking analysis
gives algebraic error below $37n/Q+2^{-139}$ for the masking
and denominator abort. The nonce and salt query terms,
codec checks and finite search failures remain as in the
terminal experiment. This statement concerns an honestly
generated packet and its external observer. It adds no
publication of any child hash tape.
[Terminal transcript simulation](PLONKY2_FULL_TRANSCRIPT_ZK.md)
· [Affine parameters and masks](PLONKY2_TERMINAL_KNOWLEDGE.md).

The present recursive chain thus has a conditional extraction
bound for the registered source relation and a terminal-packet
privacy argument in the stated model. The next step for a
100-bit chain target is to register and price the inner retune.
The frozen child keys and their verifier circuits remain
fixed until such a registration is built and audited.
