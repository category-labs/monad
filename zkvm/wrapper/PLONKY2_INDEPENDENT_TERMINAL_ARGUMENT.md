# Independent coefficients for the terminal proof

This proposed profile changes the terminal FRI generators and
derives the public fixed-column evaluations from the registered
key. The independent generator described here is unimplemented. Its
witness is an assignment satisfying the terminal circuit, including
the concrete child verifier. The knowledge argument below is in
the classical random-oracle model and assumes finite proximity and
decoding bounds for the actual coefficient vectors. It gives no
numerical capacity result or extraction theorem for the Poseidon
child. [Powers terminal theorem](PLONKY2_TERMINAL_KNOWLEDGE.md)
· [Conditional recursive theorem](PLONKY2_CONDITIONAL_RECURSIVE_SECURITY.md).

## Registration and verifier schedule

Let $F$ be Goldilocks, $q=|F|$, and $K/F$ its quadratic extension.
Write $Q=q^2$. The trace subgroup $H$ has size $n$ and generator
$g$. Let $D_0\subset F^\times$ be the disjoint LDE coset of size
$N$. The profile fixes fold arities $r_i$, with
$D_{i+1}=\{x^{r_i}:x\in D_i\}$, $n_0=n$ and $n_{i+1}=n_i/r_i$.
Each step divides the strict degree bound exactly. The final
polynomial has exactly the registered coefficient count.

The immutable registration binds the approved circuit and child
verifier data, the proof version, the transcript and codec, the
domains and degree schedule, the work and query settings, and the
canonical bytes of the fixed polynomials. Those polynomials are the
ordered six constants and selectors and 37 sigma columns. The
verifier installs the key from a trusted circuit build or checks it
against an independently pinned registration identifier. A digest
supplied with untrusted coefficient bytes does not authorize them.
If key authentication is a separate computational step, its failure
probability is a separate term.

The prover commits three salted initial trees for wires,
accumulators, and quotient chunks with the FRI mask. The verifier
derives the quadratic permutation pair after the wires root and
two quotient scalars after the accumulator root. The quotient root
precedes $\zeta\in K\setminus(H\cup D_0)$. The codec omits
the 43 fixed-column openings. The verifier evaluates the registered
polynomials at $\zeta$, restores the full 208-opening vector and
absorbs it in its ordinary order. At a query point it evaluates the
same fixed polynomials locally. It authenticates the three private
rows and uses all four logical rows in the batch. There is no
fixed Merkle tree in this proof format. The proof parser and the
object-level verifier must use the same authenticated coefficient
bytes and derived values. [Fixed-column registration and codec](PLONKY2_FIXED_COLUMN_PLAN.md).

Let $f_1,\ldots,f_{206}:D_0\to F$ be the ordered raw words
other than the two coordinates of $R$. Let
$(f_{j(k)},z_k,v_k)$ for $1\le k\le208$ be the registered
opening list, with $z_k\in\{\zeta,g\zeta\}$. Since $gD_0=D_0$,
neither opening point is in $D_0$. After the complete opening
vector is fixed, draw one independent extension coefficient per
raw word and then per claim, at the same canonical prefix. For
$\boldsymbol\lambda\in K^{414}$ the initial batch is

$$
V_{\boldsymbol\lambda}(x)=R(x)
 +\sum_{j=1}^{206}\lambda_j f_j(x)
 +\sum_{k=1}^{208}\lambda_{206+k}
       \frac{f_{j(k)}(x)-v_k}{x-z_k}.
$$

The verifier checks the initial link to the first authenticated FRI
word at the query point. For a fold of arity $r_i$, let
$c_0(y),\ldots,c_{r_i-1}(y)$ be the coefficients of the unique
monomial interpolant of the authenticated parent block above
$y=x^{r_i}$. After the fold root, draw
$\boldsymbol\mu_i\in K^{r_i-1}$ independently at that fold's
fixed prefix. The required child value is

$$
c_0(y)+\sum_{j=1}^{r_i-1}\mu_{i,j}c_j(y).
$$

All coordinates in either group use distinct oracle addresses.
No prover message intervenes. The extension field sampler uses
rejection, and the verifier rejects on exhaustion. The child
strict degree stays $n_i/r_i$. The honest initial batch has
strict degree $n$, and the verifier checks the final degree by
its exact coefficient count. These are independent scalar
coefficients, with coefficient one on the mask and on each
fold's constant fiber coefficient.

## Finite hypotheses and extraction

Fix an agreement parameter $a$ with $A=\lceil aN\rceil>n$.
The following hypotheses concern explicit words and uniform
coefficient vectors. They apply for all words of the stated
types, including words arising from adversarial commitments.

1. At every initial commitment prefix, an efficient decoder
   enumerates the simultaneous degree-less-than-$n$ tuples
   with at least $A$ common agreements, with list size at most
   $\Lambda$. Each component is over its prescribed field.
   The fixed polynomials are prescribed, and $R$ is
   extension-valued. It suffices to supply per-column decoders
   and bounds on each intermediate tuple list when intersecting
   supports. Bounds only on the last list do not provide that
   decoding algorithm or the earlier algebraic ledger.
2. Fix initial words and openings, with the prescribed fixed
   polynomials. An exceptional coefficient vector admits a
   set of density at least $a$ where
   $V_{\boldsymbol\lambda}$ agrees with a degree-less-than-$n$
   polynomial but the coefficient words lack simultaneous
   degree-less-than-$n$ representatives on that same set.
   Bound its probability over $K^{414}$ by
   $\delta_{\mathrm{batch}}$. This set can depend on the vector.
3. Fix arbitrary $K$-valued fiber coefficient words on each child
   domain $D_{i+1}$. An exceptional vector admits a support of
   density at least $a$ where its combination agrees with a
   degree-less-than-$n_{i+1}$ polynomial but the coefficient words
   have no simultaneous representatives of that degree on the
   same support. Bound the probability over $K^{r_i-1}$ by
   $\delta_i$. The support is again allowed to depend on the vector.

The probabilities are for complete vectors with the stated
coefficient-one conventions. For example, an exceptional-count
bound in a group of $k$ sampled extension coordinates divides
by $Q^k$, not by $Q$. The hypotheses must be checked at the
registered agreement and degree bounds. None of them assumes
knowledge soundness of a complete packet.
[Capacity premises and necessary bounds](PLONKY2_TWO_SECURITY_MODES.md).

If an initial support supplies a raw representative $P_j$
and a divided-difference representative $B_k$, their values on
the support satisfy $P_j(X)-v_k=(X-z_k)B_k(X)$. More than $n$
agreements imply the polynomial identity, since the difference
has degree at most $n$. The representative therefore fits its
opening. The raw representative and its coefficientwise
Frobenius conjugate likewise agree on the common support, so it
lies in $F[X]$. The registered fixed columns already have
their prescribed representatives. Projection to an earlier
commitment preserves the common support.

For the algebraic prefix tests let $J$ be the registered scalar
constraint count. The existing root bounds for one quadratic
permutation pair, two quotient scalars and one DEEP point give
the per-group coefficients

$$
p_{\rm perm}=\Lambda\frac{74n}{Q},\qquad
p_{\rm quot}=\Lambda\left(\frac{J-1}{q}\right)^2,\qquad
p_{\rm deep}=\Lambda\frac{9n-1}{Q-n-N}.
$$

The lists used here are fixed before the corresponding challenges.
The estimates use 37 routed columns, the registered degree bounds
and both coordinates of the quadratic permutation equations.
The quotient polynomial reconstructed from the nine overlapping
chunks has degree below $8n$. Outside the exceptions, any
compatible tuple passing the claimed quotient identities gives
a satisfying terminal assignment. The extractor checks the
registered gate and copy relations on the decoded trace.
[Algebraic prefix proof](PLONKY2_TERMINAL_KNOWLEDGE.md).

To follow a FRI query, weight a child-domain point by the fraction
of original positions whose paths pass all checks into that point.
Weight each set by summing its points' fractions. In particular,
the weight of a set is at most its
density. A child agreement support of weight at least $a$, after
discarding zero-weight points, is an agreement support for the
linear combination of the actual parent fiber coefficients. Outside
the fold exception, the simultaneous representatives $C_j$ lift to
$\sum_j X^j C_j(X^{r_i})$ of degree less than $n_i$.
The preimage of the same support has at least the child's weight
because paths counted at the child already pass the parent checks.
Thus a step from below weight $a$ to weight at least $a$ requires
a fold exception. For the first FRI word, reaching weight $a$
without a compatible tuple requires a batch exception. If
the final polynomial has weight below $a$, fewer than $aN$
of the original paths pass. This argument uses the support
provided by the particular successful path checks.

## Oracle accounting

The adversary may choose its statement and proof nonce and query
any role in any order. Count queries used to generate
oracle-dependent advice, or supply only advice independent of
the sampled oracle. Count all candidate prefixes and the final
verifier calls. Fix the registration and authenticate its immutable
coefficient bytes independently of the submitted packet.

Log canonical Merkle calls by positioned digest. Freeze each
private root at its first occurrence in any syntactically canonical
challenge prefix, including speculative late-round prefixes.
Recover logged preimages recursively at that time; fill unresolved
subtrees with fixed dummy rows or blocks. Reuse the frozen word
for later prefixes carrying that root. The same comparison works
for a compactly reconstructed FRI block because verification
hashes its entire payload. Every verified opening agrees with
its frozen word unless there is a positioned collision or a
later preimage hits a previously named positioned target. With
$M$ fresh Merkle calls and $T$ such targets, charge
$\epsilon_{\mathrm{Merkle}}\le(\binom M2+MT)/2^{200}$.
Targets include challenge-prefix roots and the child digests in
earlier node inputs. Locally evaluated fixed columns require
neither root freezing nor Merkle queries.

At the first touch of any challenge group, freeze its roots
before sampling the hidden coordinates. Reveal only the requested
raw answers. At a speculative gamma input use the permutation
group key before the claimed beta, and sample the canonical gamma
subaddress selected by the actual beta. Sampling at group
activation gives the same raw-oracle distribution as lazy sampling.
Later explicit prefixes may contain incorrect claimed earlier
challenges, but they still define fixed bad sets at first touch.
The verifier's actual accepted prefix must match its recomputation.
The finite hypotheses apply conditional on that first-touch
history, which fixes the decoded words and prefix fields without
conditioning on future Merkle success or on acceptance.

For a fixed final polynomial prefix and allowed work index, group
the work response and the $t$ independent uniform query positions.
Touching a query before work activates the same group. If fewer
than $aN$ paths pass, the joint event that work passes and all
queries pass has probability at most $2^{-b}a^t$ for $b$ work bits.
Charge one such coefficient per activated trial group, across all
candidate prefixes and indices. The honest first-success search
limit restricts admissible indices per prefix and does not cap the
adversary's number of prefixes. The early round coefficients
remain separate.

Let $U_r$ bound first activations for each field group and
$U_{\rm trial}$ bound work-and-query groups in the experiment.
After native acceptance the straightline extractor uses the
frozen words, lists the compatible tuples, and returns a
satisfying terminal assignment if one exists. If it fails outside
the algebraic and Merkle exceptions, the accepting proof must
realize a batch or fold exception or a successful trial under low
final agreement. A union bound gives

$$
\begin{aligned}
\Pr[\text{accept and extraction fails}]
\le {}& \epsilon_{\mathrm{Merkle}}+\epsilon_{\rm key}
+ U_{\rm perm}p_{\rm perm}
+ U_{\rm quot}p_{\rm quot}
+ U_{\rm deep}p_{\rm deep}\\
&+U_{\rm batch}\delta_{\mathrm{batch}}
+\sum_i U_i\delta_i+U_{\rm trial}2^{-b}a^t.
\end{aligned}
$$

The bound promises the circuit assignment. Exact public-input
extraction from a child that is bound only by its Poseidon
public-input digest also charges the concrete collision term.
The extractor has polynomial cost in the expanded domain sizes
and oracle log under the stated decoding hypothesis. No child
oracle is programmed during this experiment.

## Privacy transfer

Use the repaired paired-row masking and 32 ordinary rows from the
terminal construction. At up to 15 initial queries, choose
quotient overlap parameter $t+2$. The evaluation masks then have
the prescribed budget for $t$ base positions and one quadratic
opening point. The fixed columns are public and need no masking.

In the deferred salted-leaf experiment, the three private initial
labels are independent of their payloads and of the independently
sampled $R\in K[X]_{<n}$. Fix the other polynomials and the
batch coins. Adding the known batch expression to $R$ is a
translation on $K[X]_{<n}$. Thus $V_{\boldsymbol\lambda}$
is uniform in that space. The simulator samples it directly,
commits the FRI blocks, folds using the new public scalars
and runs the registered grinding and query procedure. At each
opened private initial position it uses the simulated nonmask
evaluations and sets $R(x)$ to the sampled batch value minus
the independent-coefficient nonmask sum. There is no DEEP
opening of $R$. Since the verifier derives all fixed values
from its authenticated key, the simulator restores the same
opening vectors and query equations without programming fixed
column values.

For one atomically published attempt with a fresh nonce and no
observer access to the private prover's oracle traffic, the
deferred-leaf argument carries the same losses as the terminal
privacy experiment. These are the direct joint-opening error
including denominator abort, a prior nonce-guess term
$Q_{\rm pre}/2^{256}$ and a later salt-guess term
$Q_{\rm post}/q^4$. Here the query counts bound the observer
before and after the prover samples the 256-bit nonce.
The simulator uses the same public
failure behavior on rejection exhaustion and unsuccessful bounded
grinding. Earlier advice and queries are included in the nonce
term. For repeated attempts, use a hybrid and account for nonce
reuse. The finite list and proximity hypotheses are used only
for knowledge soundness. [Terminal transcript simulation](PLONKY2_FULL_TRANSCRIPT_ZK.md)
· [Mask budget through 15 queries](PLONKY2_AFFINE_TERMINAL_ARGUMENT.md).

The next check is to compare the registered implementation's
coefficient order, degree bounds, derived values and authentication
against this contract. An application-level claim also needs the
registration's actual byte and query budgets and the separately
stated assumptions for recursive extraction.
