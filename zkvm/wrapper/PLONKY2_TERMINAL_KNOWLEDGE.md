# Knowledge extraction for the masked terminal proof

The proposed terminal verifier accepts a proof of an ordinary circuit
relation. Its assignment contains a child proof and the computation of
the registered, concrete Poseidon child verifier. This note bounds
failure to extract such an assignment in the classical random-oracle
model for the terminal hash. The extractor operates on one execution and
uses the authenticated openings to connect the packet to the
public-coin analysis. [Protocol and hash encoding](PLONKY2_FULL_TRANSCRIPT_ZK.md)
· [Terminal circuit geometry](PLONKY2_TERMINAL_GEOMETRY.md).

## Verifier and experiment

Fix a terminal registration, including the child verifier, gate
semantics, public-input placement, fixed columns, and canonical
transcript and packet encodings. Write `R_term(x,w)` for the
registered circuit relation on public input `x` and assignment `w`.
The bound extracts a satisfying gate-and-copy assignment with the
registered public-input check. The registration must specify the
deterministic projection to a child proof and its verifier constraints.
In the worktree, the public-input gate checks the Poseidon digest of
the external vector $x$. If the extracted child proof has public
inputs $x'\ne x$, satisfaction gives a collision
$\operatorname{Poseidon}(x')=\operatorname{Poseidon}(x)$ at the fixed
registered length. Exact-input extraction adds the collision-finding
advantage of the algorithm that returns $(x,x')$ in this case.
Comparison of the packet's public inputs against the application's
expected inputs binds the transcript. The gate check binds the
witness to the digest of those inputs.

Let $F$ be Goldilocks, $q=|F|$, $K/F$ its quadratic extension, and
$Q=q^2$. Let $H$ be the trace subgroup of order $n$ and $D$ the
disjoint evaluation coset of size $N=2048n$. The generator $g$ of $H$
permutes $D$. The profile uses seven initial queries, 24 work bits
and two folds with arities $(r_0,r_1)=(8,8)$ or $(16,8)$ according to
whether $n=4096$ or $8192$. Put $D_0=D$, $D_{i+1}=D_i^{r_i}$ and
$n_0=n$, $n_{i+1}=n_i/r_i$. The verifier checks a canonical polynomial
of degree less than $n_2$ at the end of FRI.

Each cap has height zero and contains one root. The external oracle
returns 256 independent bits for each distinct input. Hash inputs
identify the profile, role, tree, node position, and canonical
payload wherever applicable. Per-proof inputs include the proof's
256-bit nonce. An initial private leaf contains its whole row and
four field salts. A FRI leaf contains its whole fold block. The
verifier authenticates the full payload even when the codec derives
one entry from the query equation. Internal nodes authenticate both
ordered 25-byte child digests. The fixed selector and sigma commitment
is generated from the registered polynomials in its own namespace.
All digest comparisons use the first 200 bits of the oracle response.

The six field-challenge rounds are the permutation pair, the two
quotient scalars, the DEEP point, the batch scalar and two fold
scalars. A round's inputs bind its full protocol prefix, including
statement, circuit, nonce, all preceding messages and the current
prover message. Prior verifier challenges can be encoded explicitly
or recovered from the earlier prefixes by the verifier. Coordinate
and rejection roles derive uniform field samples by rejection of
independent uniform blocks. The DEEP candidate is further rejected
on $H\cup D$. With bounded rejection, exhaustion causes rejection.
The distribution of each complete round is uniform on its specified
challenge space conditional on producing a challenge. Scratch
draws, including any queried out-of-order rejection counters, remain
accessible through their raw oracle inputs.

After the final polynomial, the work input and the seven query inputs
bind the same full prefix and a trial index $j<L$. Distinct query roles
give independent uniform positions in $D$, by reading exactly
$\log_2 N$ bits. The work response passes when its first 24 bits
are zero. The verifier checks the range and success of the submitted
index. The honest prover may stop at its first success. Earlier
trials require no verification.

The adversary receives the registration and oracle-independent
auxiliary information. It accesses the oracle adaptively and submits
$(x,\pi)$. The verifier checks the proof using that same oracle.
The adversary may choose the proof nonce. The soundness experiment
places no entropy requirement on that choice.
Any computation producing oracle-dependent auxiliary input must run
with access through the experiment's oracle log. The extractor sees
the log, including registration calls and the final verifier calls.
The experiment counts all such calls across all statements, nonces,
prefixes and trials, even those that never appear in a proof.

## Per-round bounds before commitment compilation

Use a common agreement threshold $a$ such that $aN>n$ and
$a>\sqrt{(n_i-1)/|D_i|}$ at every domain. For a Reed–Solomon code of
strict degree bound $d$ on $v$ points, put $\rho=(d-1)/v$ and
$m=\max(3,\lceil\sqrt\rho/(a-\sqrt\rho)\rceil)$. Define

$$
B(E,v,d,a)=
\left\lceil E\left[
 \frac{2(m+1/2)^5+3(m+1/2)(1-a)\rho^3}{\rho^{3/2}}v
 +\frac{m+1/2}{\sqrt\rho}
\right]\right\rceil.
$$

For fixed coefficient words $u_0,\ldots,u_E$, at most $B(E,v,d,a)$
scalars $z\in K$ admit a support of density at least $a$ where
$\sum_j z^ju_j$ matches a codeword but the $u_j$ lack simultaneous
codeword representatives on that same support. The support may depend
on $z$. [Ben-Sasson et al., *On Proximity Gaps for Reed–Solomon Codes*, Theorem 4.6](https://www.math.toronto.edu/swastik/rs-proximity-gaps-2025.pdf).

For each prefix containing initial words, form the list of polynomial
tuples of strict degree bound $n$ that agree jointly with those words
on at least $A=\lceil aN\rceil$ positions. Projection preserves this
agreement. Include fixed columns with their prescribed polynomials.
Put $\bar a=A/N$ and $\rho_0=(n-1)/N$. The size of every prefix list
is bounded by

$$
\Lambda=\left\lfloor\frac{\bar a-\rho_0}{\bar a^2-\rho_0}\right\rfloor.
$$

To obtain the bound, trim each support to $A$ and count multiplicities
over the domain. Distinct tuples share at most $n-1$ positions. For
a list of size $l$, Cauchy–Schwarz then gives
$l^2\bar a^2\le l\bar a+l(l-1)\rho_0$.

Call a tuple compatible if it belongs to the joint list through the
quotient commitment, including $R$, and fits every claimed opening.
For a fixed FRI prefix, the weight of an agreement set is the
fraction of original positions whose paths pass up to this prefix
and land in the set. A FRI prefix attains agreement weight $a$ if a
degree-bounded polynomial agrees with its word on a set of at least
that weight. The following events are defined at fixed, possibly
malicious, public-coin prefixes. An algebraic exception stays marked
in all descendant prefixes.

| Challenge | Exceptional event or transition | Conditional upper bound |
| --- | --- | ---: |
| $(\beta,\gamma)\in K^2$ | Some wire candidate has a zero denominator or has invalid copies and equal global permutation products | $\Lambda\,74n/Q$ |
| Two quotient scalars in $F^2$ | For some wire and accumulator candidate with an unsatisfied scalar row constraint, both combinations vanish on every row | $\Lambda((J-1)/q)^2$ |
| $\zeta\in K\setminus(H\cup D)$ | Some wire, accumulator and chunk candidate with a nonzero quotient residual passes both residual tests at $\zeta$ | $\Lambda(9n-1)/(Q-n-N)$ |
| Batch scalar in $K$ | The opening claims have no compatible tuple, but the next FRI prefix attains agreement weight $a$ | $B(414,N,n,a)/Q$ |
| Fold scalar $i\in\{0,1\}$ in $K$ | The current FRI prefix has agreement weight below $a$ and some next prefix attains $a$ | $B(r_i-1,\lvert D_{i+1}\rvert,n_{i+1},a)/Q$ |

Here $J$ is the number of scalar constraints in the registered
combination list, including both coordinates of each extension
identity. The pinned geometry has 123 gate constraint slots and
no lookups. Preserving that gate list gives $J=123+2+2\cdot5=135$
with the revised boundary and chunk checks. The implementation must
confirm this count. [Geometry inspection](results/plonky2-terminal-geometry.json)
· [Pinned vanishing constraint assembly](https://github.com/0xPolygonZero/plonky2/blob/5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f/plonky2/src/plonk/vanishing_poly.rs#L68-L151).

The table assumes strict degree below $n$ for decoded
columns and degree at most $9(n-1)$ for each gate, permutation and
boundary numerator. These are obligations of the registered
arithmetization. The 37 routed columns are split into chunks
$8,8,7,7,7$. The verifier checks both coordinates of each quadratic
permutation identity. At $\zeta$, it implements extension
multiplication on the two opened coordinates over $K$ as the scalar
extension of multiplication over $F$. Collapsing the coordinates
into a single $K$ value would discard an identity.

For the permutation pair, each denominator forbids at most one
$\gamma$ at fixed $\beta$. If the decoded wire values break a copy
constraint, the identity and sigma products differ as formal
polynomials in the two challenges. Their monic linear factors in
$\gamma$ identify cells by distinct labels. A disagreement affects
the factor multiset. The difference has degree at most $37n$.
In the absence of a denominator zero, the chunk recurrences and
the initial grand-product value imply equality of the two products
by telescoping across rows. These facts give the first entry.

For the quotient scalars, choose a violated row in each unsatisfied
candidate before sampling either scalar. At that row the powers
combination is a nonzero polynomial in the scalar of degree at most
$J-1$. Two independent scalars give the second entry. For each
quotient separately, reconstruct $T$ from nine chunks at offsets
$0,n-9,\ldots,7(n-9),7n$. Every such reconstruction has degree
less than $8n$. For a combined constraint $C$, the residual
$C-(X^n-1)T$ has degree at most $9n-1$. If either residual is nonzero,
fix one before drawing $\zeta$. An accepting opening must pass
both, so the root bound on the fixed residual gives the third entry.

The verifier tests the quotient equations on the opening claims.
When those tests pass outside the three algebraic exceptions, each
compatible tuple yields a satisfying assignment. The DEEP test
forces both residuals to vanish identically. Outside the quotient
exception all scalar row constraints then vanish. Outside the
permutation exception the wire assignment respects the copy
constraints. Reading the decoded wire polynomials on $H$ gives
the assignment, including the registered public-input constraints.

Let $f_1,\ldots,f_{206}$ be the raw words, and let
$(f_{j(k)},z_k,v_k)$ for $1\le k\le208$ be the opening claims.
Here $z_k$ is $\zeta$ or $g\zeta$ and $v_k$ is the claimed value.
For batch challenge $\alpha$, the verifier checks the initial
FRI word at each queried $s\in D$ against

$$
R(s)+\sum_{j=1}^{206}\alpha^j f_j(s)
    +\sum_{k=1}^{208}\alpha^{206+k}\frac{f_{j(k)}(s)-v_k}{s-z_k}.
$$

If a divided difference word and the associated raw
word have low-degree representatives $U$ and $P$ on a joint support,
then $P(X)-v=(X-z)U(X)$ holds by the root bound, since the degree is
at most $n$ and the support has more than $n$ points. Thus $P(z)=v$.
The raw representatives are base-field polynomials since their
coefficientwise conjugates agree on that support. The designated-set
proximity theorem therefore bounds the batch transition by the
fourth entry.

For the fold transition, assign each point of $D_i$ weight equal
to the fraction of original positions in its fiber whose initial
link and preceding folds pass. Sum these weights over an agreement
set for a polynomial of degree less than $n_i$ and normalize by
$|D_i|$ to recover its agreement weight. A child agreement set of
weight at least $a$, with zero-weight
positions removed, has unweighted density at least $a$. The
required fold on that set is a powers combination of the
coefficients of the parent fiber interpolant. If those coefficient
words have degree-less-than-$n_{i+1}$ representatives $P_j$ on the
set, $\sum_j X^jP_j(X^{r_i})$ agrees with the parent on its
preimage. The preimage has at least the child set's weight because
child paths already pass all parent checks. Hence a transition
from agreement weight below $a$ requires an exceptional scalar
from the same designated-set theorem. At the last fold the
child's word is the final polynomial. If its agreement weight
remains below $a$, fewer than $aN$ original query paths pass.
[Detailed opening and path-weight argument](PLONKY2_MASKED_OPENING_SOUNDNESS.md)
· [Block et al., *Fiat–Shamir Security of FRI and Related SNARKs*, §§5, 7](https://eprint.iacr.org/2023/1071).

## Freezing the commitment words

The extractor logs each fresh canonical Merkle input and its
response by namespace, tree, position and digest. It records targets
in the same namespaces. Targets are the child digests in each
canonical node input, entered before answering that input, and
the roots in each canonical challenge prefix, entered before
answering any part of that challenge. This includes roots in
speculative prefixes at later rounds and roots in the work and
query inputs. The extractor recognizes these prefixes syntactically
and can record them even when the earlier challenge claims are
inconsistent.

Freeze a root at its first such occurrence, keyed by its namespace,
tree, root position and digest. Decode it by finding a logged
preimage at the root position and recursively decoding both
children. Read the row or block at a leaf and ignore its salt
after parsing. For any unresolved subtree fill the corresponding
word positions with a fixed dummy row or block of the proper type.
If a digest has multiple preimages, fix a deterministic
tie-breaking rule. Reuse each frozen word in every later use of
that root. Use the known registered word for the fixed tree and
include its construction in the initial log.

Let $M$ bound fresh canonical Merkle evaluations and $T$ bound
the number of distinct positioned targets. If $G$ counts activated
field-challenge and trial groups, then $T\le 2M+5G$ suffices.
Each group names at most five per-proof roots, and each node
evaluation names two children. The fixed root is known from setup.
A bad Merkle event is
a collision at a position or a fresh response matching a previously
named target at that position. Its probability is at most

$$
\epsilon_{\rm Merkle}
   =\frac{\binom M2+MT}{2^{200}}.
$$

The collision term counts pairs of distinct inputs with the same
position. For each later fresh input, the earlier digests and
already named targets are fixed before sampling its response.
The computation need never condition a fresh challenge on the
absence of future bad Merkle events.

Outside this event, every accepting path agrees with the
frozen word. Follow the verified path from its root. A preimage
used in verification that differs from one found by the decoder
would give a collision at the same positioned digest. If the
decoder reached an unresolved node, its digest had already been
named as the root or as a child in a logged parent input. A matching
preimage used by verification would then have arrived after that
target was named. This is the other bad Merkle event. The same
comparison for the fixed tree starts with its known authenticated
path. The argument applies to the bytes of a compactly reconstructed
opening as well as to an explicitly transmitted row or block.

## Adaptive query accounting and the extractor

Group the raw calls of each field-challenge round by the canonical
prefix before drawing its first coordinate. The gamma prefix in
the worktree appends the selected beta value. Normalize a gamma
address by removing that value to obtain the permutation group key.
The first beta or speculative gamma input for that key activates the
group. Freeze the wire root, privately sample the raw answers needed
to derive beta, then privately sample the gamma answers at the
subaddress selected by beta. Any earlier request at a possible gamma
subaddress would already have activated this group. Thus the selected
gamma has fresh uniform coins conditional on beta. A request for a
gamma subaddress naming a different beta receives an independent raw
answer there. It produces no additional permutation event because
the verifier reaches only the subaddress selected by the actual beta.

Use the same first-touch procedure for other rounds. Each raw address
has an unambiguous group key, including alternate rejection counters.
Reveal only the requested response. Sample other counter addresses
as needed. This generates the same raw oracle law as ordinary lazy
sampling. Hidden answers are sampled at fresh addresses, including
addresses selected by already sampled values. Because the worktree
prefixes append earlier challenges literally, a speculative later
prefix fixes its purported earlier challenge values. Those values
define the bad set for the current round without evaluating earlier
groups. The accepted packet uses only prefixes whose values match
the verifier's recomputation.

For each complete prequery prefix $p$ and trial index $j<L$, group the
work response with all seven query responses. When any member is
first touched, freeze the roots in $p$. A query-role input has an
appended work-index record, which the group parser removes to
recover $p$ and decodes as $j$. If the frozen prequery prefix has
fewer than $aN$ passing paths, the probability that this group
has successful work and seven passing paths is at most
$2^{-24}a^7$. At the first touch, the work response and all seven
indices are fresh and independent conditional on the history that
fixed $(p,j)$. The product bound applies when the adversary
requests queries before work, discards trials after partial
inspection, or passes a proof to the verifier with some roles
still unevaluated. The analysis charges a distinct $(p,j)$ once.
A prefix can contain incorrect earlier values. It still has a
fixed hypothetical path test, and the verifier checks the earlier
values on the output proof.

Let $U_{\rm perm},U_{\rm quot},U_{\rm deep},U_{\rm batch},U_i$
bound the numbers of activated groups in their field rounds.
Let $U_{\rm work}$ bound the number of distinct activated trial
groups. Each count includes final verifier requests, auxiliary
computations. With explicit earlier challenge values, each first
activation is charged to one raw oracle call. The sum of the
realized counts is therefore bounded by the total raw query budget.
The trial limit $L$ constrains indices within a prefix. It does
not bound the number of prefixes.

For one native verification, authenticating four initial trees
and two fold trees costs at most $42(1+\log_2 N)$ Merkle calls,
counting each path separately. Work and query roles use at most
eight calls. For an implementation with at most $c$ raw draws per
field coordinate and at most $d$ quadratic DEEP candidates, the six
field rounds use at most $c(12+2d)$ raw calls. These caps exclude
registration work and adversarial searches, which belong in the
total budgets above. The worktree caps both field coordinate draws
and DEEP candidates at eight and returns an error on exhaustion.
Thus $c=d=8$ and the six field rounds use at most 224 raw calls.

On a verifier acceptance, recover the frozen initial words and
list-decode them at agreement $a$. Enumerate compatible tuples
in canonical order and return the first assignment satisfying
`R_term(x,w)`, or fail. Use Reed–Solomon list decoding over $K$ in
the open Johnson regime for each component. Build the joint list
one component at a time by intersecting candidate supports and
discarding supports smaller than $A$. The list bound
$\Lambda$ holds for every intermediate tuple list, so the
intersection step is polynomial and avoids enumerating the full
Cartesian product. The extractor uses polynomial expected time
in the expanded registered domains, log, and verifier and
adversary runtimes. Randomized factorization in list decoding may
be run until it succeeds, with an explicit extra timeout term if
the extractor is instead given a fixed time cap. No extraction
queries or rewinding are required.

If the verifier accepts and extraction fails outside the Merkle
and algebraic exceptions, the decoded opening prefix has no
compatible tuple. If it had one, the assignment argument above
would make the extractor succeed. Agreement weight can first
reach $a$ only at an exceptional batch or fold scalar. If it
never reaches $a$, the final checked polynomial has fewer than
$aN$ passing paths. In that case the accepted packet realizes
the joint work-and-query event at its trial.
The probability of any such event is bounded at the first touch of
its group from the history at that time. Applying a union bound
over the group budgets, regardless of which branch the verifier
eventually accepts, proves

$$
\begin{aligned}
\Pr[\text{accept and extraction fails}]
\le{}&\epsilon_{\rm Merkle}
+U_{\rm perm}\Lambda\frac{74n}{Q}
+U_{\rm quot}\Lambda\left(\frac{J-1}{q}\right)^2
+U_{\rm deep}\Lambda\frac{9n-1}{Q-n-N}\\
&+U_{\rm batch}\frac{B(414,N,n,a)}{Q}
+\sum_{i=0}^1 U_i\frac{B(r_i-1,|D_{i+1}|,n_{i+1},a)}{Q}
+U_{\rm work}\,2^{-24}a^7.
\end{aligned}
$$

For example, if $J\le2^{20}$, at $n=4096$ take $a=0.0249$
and $\Lambda=185$. The sum of the field and trial coefficients of
the $U$ terms is below $2^{-60.98}$. At $n=8192$, take $a=0.0253$
and $\Lambda=163$ for a sum below $2^{-60.83}$. These sums give a
coarse bound when multiplied by a common upper bound on the
group counts. The individual terms above permit separate budgets.
The estimates omit the separately displayed Merkle term. Finite
rejection limits cause aborts and require no extra soundness charge
when the verifier rejects on exhaustion. At the limiting Johnson
threshold, the seven-query exponent with work approaches $62.5$
before trial counts. This proof therefore cannot certify 100
bits for the proposed schedule.

## A quadratic profile with a 100-bit coefficient

A 100-bit coefficient before group counts is weaker than failure
probability below $2^{-100}$ against an adversary with $2^{32}$ oracle
calls. In the latter experiment a common linear budget of $2^{32}$
requires roughly 132 bits before group counts. For example, with
$n=4096$, even substituting $\Lambda=1$ into the quadratic permutation
term gives an exponent of about 78 after a $2^{32}$ round budget.
The following quadratic variant targets the coefficient.

Keep rate $2^{-11}$, 24 work bits, 25-byte digests and two arity-eight
folds. Use 15 queries. Change the initial batch and fold combinations
to the affine combiners of Chiesa et al. Use strict degree bounds
$d_0=n+40$, $d_1=n/8+8$ and $d_2=n/64+4$ for the FRI words and final
polynomial. Let $v_i=|D_i|$. Use $a=0.027$, with FRI weight thresholds
$a_0=a+10/v_0$, $a_1=a_0+3/v_1$ and $a_2=a_1+3/v_2$.
[Affine Combiners for Reed–Solomon Proximity Gaps, Theorems 4.10, 5.1 and 5.2](https://arxiv.org/html/2611.15128v2).

Batch the 414 raw and divided-difference words with nine levels of
the equal-degree combiner after padding to 512 inputs. Apply the
asymmetric combiner $R+(alpha+eta X)P$ to the result $P$ and the
independent degree-less-than-$d_0$ mask $R$. The verifier derives
every scalar from its batch prefix, with distinct roles or
coordinates for each level and parameter. Ten backward combiner
steps lose at most ten positions of joint agreement and give
representatives of strict degree bound $d_0-10$ for the raw and
divided-difference words. The theorem therefore uses initial
prefix lists at support $A_0=\lceil a v_0\rceil-10$ and the
conservative degree bound $d_0$. The opening root count still
works because $A_0>d_0$. The gate degree and chunk offsets bound
the residual degree by $9d_0-1$, including with the looser
extracted degree. The registered fixed-column representatives
are unique on this support.

In each FRI fold, regard the eight fiber coefficients as eight words
on the child domain. Apply three levels of the equal-degree
combiner in the child coordinate to obtain one child word. The
query verifier computes this expression on the authenticated parent
block. The child strict degree is $d_i/8+3$, since the coefficient
words have strict degree $d_i/8$ and each affine level raises the
degree by one. The chosen $d_0$ and $d_1$ are divisible by eight.
Backward application of Theorem 5.2 gives simultaneous
representatives of strict degree $d_i/8$ for all eight coefficient
words at the cost of at most three positions. After lifting to
the parent, the weight loss is at most $3/v_{i+1}$ because the
weight of one child position is at most $1/v_{i+1}$. Thus
agreement weight $a_{i+1}$ at the child implies agreement
weight at least $a_i$ at the parent outside the combiner exception.
Use $2^{-24}a_2^{15}$ for the final trial coefficient.

For reproducible bounds, Theorem 4.10 uses a multiplicity $m$ and
interpolation cap $D_*$ on a domain of size $v$. At the largest
degree $d$ in each group of affine levels, take $A=A_0$ for the
batch and $A=\lceil a v\rceil$ for a fold. Set
$M=\min(D_*,\lfloor(mA-D_*-1)/d\rfloor)$ and
$B_*=\lceil(A+\sqrt{vd})/2\rceil-1$. Use the same $m,D_*$ for
every degree in that group, computing $M,B_*$ at each degree.
The following parameters satisfy the interpolation inequality
and $B_*^2>v(d+1)$ at all ten batch degrees and all three degrees
of each fold. The computed coefficients charge all ten batch
levels and each fold's three levels, using the equal-degree
adjustment even for the asymmetric step.

| Trace bound | Batch $(m,D_*)$ | First fold $(m,D_*)$ | Last fold $(m,D_*)$ | $\Lambda$ | Sum of field and trial coefficients | Projected complete packet |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4,096 | $(3,525)$ | $(3,615)$ | $(6,896)$ | 112 | $<2^{-101.41}$ | 74,285 B |
| 8,192 | $(3,504)$ | $(3,535)$ | $(4,653)$ | 111 | $<2^{-100.96}$ | 77,559 B |

For example, at 4,096 rows the largest degrees in the three
groups are 4,135, 519 and 67. The three affine error coefficients,
including level counts, are below $2^{-116.32}$, $2^{-118.04}$
and $2^{-117.87}$. The coefficients at 8,192 rows are below
$2^{-116.34}$, $2^{-118.07}$ and $2^{-117.98}$. The algebraic
coefficients use $J=135$. Use this table by substituting the three
affine coefficients for the powers-combination coefficients in
the adaptive bound. Each affine group still corresponds to
one prefix with no intervening prover message.
The simultaneous-word argument in Theorem 5.2 also preserves
the finite exception count of Theorem 4.10. Packing into a
coefficient extension keeps the domain and challenges in $K$.
The denominator of the probability bound remains $Q^2$.

The size projection uses the historical compact cap-zero ledger
with 15 queries and the exact final coefficient count $d_2$. It
retains explicit index and opening framing. The implemented
seven-query native codec saves 70 bytes of that framing. The
tables keep the historical framing allowance for the unimplemented
affine variants. Each fold
can still reconstruct its omitted parent value from the preceding
query check. A port must expand the quotient overlap parameter
to cover 15 initial positions and one quadratic position. It
must also recheck the zero-knowledge mask budget and register
the degree, codec, challenge and query changes. No added field
values are needed for the independent affine challenges. This
profile costs about twice the 40,000-byte target.
[Packet ledger formula](tools/plonky2_terminal_zk_cost.py).

## Rate, work and public-column tradeoffs

The verifier can derive fixed constant and sigma values from
pinned public polynomials. This omits the fixed tree's query
rows and frontier plus 43 quadratic DEEP evaluations. The
verifier uses the reconstructed claims in the same position
in the canonical challenge prefix and batch. Without an
evaluation table, direct Horner evaluation takes up to
$43n(t+1)$ polynomial steps for $t$ initial positions and
one quadratic point. This variant needs a new registration,
which pins the fixed polynomials, and changes verifier work
and preprocessed storage.

For fold arity bits $b_i$, put $P_i=\prod_{j\le i}2^{b_j}$ and
let $P$ be the total fold arity. The screen uses the least
initial strict degree $d_0\ge n+10$ for which
$d_0+\sum_i b_iP_i$ is divisible by $P$. Then every fold
can use the map $d\mapsto d/2^{b_i}+b_i$ with integral
$d/2^{b_i}$. Each fold adds $b_i/|D_{i+1}|$ to the weight
threshold. The batch adds $10/N$ and uses initial decoding
support $\lceil aN\rceil-10$.

The screen tries rates through the Goldilocks two-adicity
limit and arities up to 64 with at most three folds. It
shortlists by a grid of agreement parameters and then checks
Theorem 4.10 for each level using exact integer interpolation
counts. It charges the simultaneous equal-degree adjustment
and checks all field and trial coefficients. The cheapest
screened rows are search results, with no global minimality
claim. Coefficients precede the adaptive group budgets and
the Merkle and public-input binding terms.
[Screen and result generator](tools/plonky2_terminal_affine_screen.py)
· [Validated parameters and coefficients](results/plonky2-terminal-affine-screen.json).

Dense wire storage is $8\cdot135\cdot N$ bytes. It excludes
other columns, Merkle nodes, layout copies and FFT scratch.
Lower RAM use through streaming or external storage would
require separate I/O and runtime accounting. For work parameter
$b$, the expected trial count of the unbounded honest search
is $2^b$. This figure does not assign a wall-clock cost to
any hardware or make $b$ a bound on the adversary's budget.

| Trace rows | Work bits | Rate limit | Selected rate bits | Queries | Fold bits | With fixed tree | Derived fixed columns | Dense wires GiB |
| ---: | ---: | --- | ---: | ---: | --- | ---: | ---: | ---: |
| 4,096 | 24 | 14 | 14 | 12 | 4 | 64,321 B | 52,793 B | 67.5 |
| 4,096 | 24 | All | 20 | 9 | 4 | 57,469 B | 47,201 B | 4,320 |
| 4,096 | 32 | 14 | 13 | 11 | 4 | 58,412 B | 48,029 B | 33.75 |
| 4,096 | 32 | All | 20 | 8 | 5 | 52,001 B | 42,753 B | 4,320 |
| 4,096 | 36 | 14 | 14 | 10 | 4 | 55,253 B | 45,465 B | 67.5 |
| 4,096 | 36 | All | 18 | 8 | 5 | 50,001 B | 41,153 B | 1,080 |
| 4,096 | 40 | 14 | 13 | 10 | 4 | 54,003 B | 44,465 B | 33.75 |
| 4,096 | 40 | All | 17 | 8 | 5 | 49,001 B | 40,353 B | 540 |
| 8,192 | 24 | 14 | 14 | 12 | 5 | 68,609 B | 56,781 B | 135 |
| 8,192 | 24 | All | 18 | 10 | 5 | 63,829 B | 52,791 B | 2,160 |
| 8,192 | 32 | 14 | 14 | 11 | 5 | 63,719 B | 52,786 B | 135 |
| 8,192 | 32 | All | 18 | 9 | 5 | 58,439 B | 48,396 B | 2,160 |
| 8,192 | 36 | 14 | 14 | 10 | 4,3 | 58,720 B | 48,682 B | 135 |
| 8,192 | 36 | All | 16 | 9 | 5 | 56,189 B | 46,596 B | 540 |
| 8,192 | 40 | 14 | 13 | 10 | 4,3 | 57,220 B | 47,432 B | 67.5 |
| 8,192 | 40 | All | 18 | 8 | 5 | 53,049 B | 44,001 B | 2,160 |

The closest screened ceiling is 40,353 bytes with derived
fixed columns. It uses $N=2^{29}$, an arity-32 fold, 4,096
trace rows and 40 work bits. Its coefficient is below
$2^{-100.59}$ before budgets. It uses 540 GiB for dense wire
evaluations and $2^{40}$ expected work trials. The closest
8,192-row candidate is 44,001 bytes and needs 2,160 GiB for
dense wire evaluations. The rate-14 limit yields 44,465 and
47,432 bytes respectively at the same work parameter.

For a privacy port with $t$ queries, use $t+2$ conditions per
wire, $2t+4$ per grand-product coordinate and quotient overlap
parameter at least $t+2$. This covers $t$ base positions and
one quadratic position at each quotient. The mixed additive
estimate retains at least $240-111-(2t+4-1)$ pairs. At
$t=15$ the existing 32 ordinary rows and 240 pairs give slack.
The scalar accumulator bound is about $2^{-386}$ with 34
conditions and 96 retained pairs. At $t=16$ the 36 conditions
and 94 retained pairs give a scalar accumulator bound of about
$2^{55}$ before truncation at one. A privacy proof for that row
needs an additional argument, such as charging the probability
that both permutation challenges lie in the base field.
The affine batch keeps coefficient one
on $R$, so a uniform degree-less-than-$d_0$ mask gives a
uniform aggregate by translation. The full privacy port still
needs updated transcript and overlap arguments. A 4,096-row
candidate requires the registered circuit and its 512 mask
rows to fit that trace length.

## Recursion boundary

The extracted witness contains an accepted concrete child proof
bound to the registered public-input digest. Exact-input extraction
uses the Poseidon collision term above. A classical ROM extractor
for a child protocol that replaces its Poseidon computation with
independent oracle samples has a different acceptance predicate.
Adding tags to a concrete circuit preserves local computability
of its hashes, while the BCS proof uses fresh randomness conditioned
on the entire prior oracle history.

The arithmetized random-oracle model offers a software-only research
route. Its oracle distribution contains a random evaluation oracle,
a witness oracle and a low-degree extension of their joint
verification predicate. The PCD construction enforces the
oracle-call records using a separate accumulation and verification
mechanism. To use that route here, register oracle-aided child
verifiers whose calls participate in such a mechanism, prove an
emulation and consistency bound for the actual oracle and
auxiliary-input interface, and rerun the row and packet accounting.
In particular, a stage bound must cover auxiliary input derived
from the witness and arithmetization oracles. That bound requires
an emulator that either exposes all relevant evaluation calls to
the extractor or charges failure to do so. The terminal log proof
above gives this visibility only in the ordinary ROM experiment.
The published PCD result applies to its own construction. A
Poseidon or Keccak circuit alone supplies no reduction to its
joint oracle distribution. [Chen et al., *Proof-Carrying Data
from Arithmetized Random Oracles*, §§4, 9](https://www.repository.cam.ac.uk/items/791f14ff-01d2-4f2c-9cd6-026ce1ed2693)
· [Recursive theorem and comparison with authenticated oracle responses](PLONKY2_RECURSIVE_THEOREM.md).

A direct sufficient assumption for the concrete child verifiers
has two parts at each stage. First, an extractor for each producer
in the recursive reduction assigns words to cap occurrences from
the producer's computation through those occurrences. A stage
error bounds the probability of a later accepting opening
inconsistent with those words. The producer class includes
algorithms that run preceding extractors and receive oracle-dependent
auxiliary input. Second, for each concrete challenge round, an error
bound limits the probability that the producer's prefix, with
those assigned words, hits the corresponding algebraic exceptional
set or FRI bad-prefix escape. The game uses the concrete duplex,
work check and index mapping of that stage. Its predicates are
defined before a complete proof is checked. With matched
arithmetizations these assumptions allow the same prefix argument
and witness projection at each stage. The recursive failure
bound sums the stage errors and public-input binding terms.
There are no established bounds for the requisite preimage-awareness
or bad-challenge games for the concrete implementations.

The next implementation check is to compare the exact challenge
addresses, leaf authentication, scalar constraint count and
public-input binding against this theorem. For a higher terminal
security target, use the explicit group budgets when costing a
revised query or proximity schedule.
