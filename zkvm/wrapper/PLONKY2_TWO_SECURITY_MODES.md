# Capacity-conditional and finite-bound wrapper modes

Both modes retain the masked terminal proof and the recursive
Poseidon architecture. Both use the same concrete recursive-hash
idealization. They differ in the Reed–Solomon premises used to
price the folding and query rounds. An assumption about
capacity does not strengthen the permutation checks, make cap
extraction automatic, or justify treating concrete Poseidon as
a plain random oracle.
[Conditional recursive theorem](PLONKY2_CONDITIONAL_RECURSIVE_SECURITY.md).

## Why the seven-query capacity heuristic needs a correction

Use $F$ for Goldilocks, $K/F$ for its quadratic extension,
$q=|F|$ and $Q=q^2$. In the terminal proof, the LDE domain
and both folded domains are multiplicative cosets in $F$.
At rate $2^{-11}$ the stock seven-query, 24-work-bit estimate
of 101 is $24+7\cdot11$. It uses agreement equal to the
code rate. Giving the entire $2^{-100}$ budget to the final
trial already requires agreement at most

$$
a_{\max}=2^{-76/7}\simeq 0.0005391062 .
$$

Crites and Stewart's extension-field counterexample applies
to these domains. Let $v$ be the size of a child domain,
$d$ its strict code degree, $A=\lceil a_{\max}v\rceil$
and $f=v-A$. For $A>d$, their Theorem 3 gives two
$K$-valued words with no simultaneous degree-less-than-$d$
representatives on any $A$ positions, but with a linear
combination agreeing on $A$ positions for at least a
fraction

$$
1-\frac{Qq^{A-d}g(fA/q)}{\binom vA}
$$

of the scalars. Here $g(x)=e^x$ for the small $x$ in these
domain sizes. For both terminal geometries $(4096;8,8)$
and $(8192;16,8)$, the child pairs $(v,d)$ are
$(2^{20},512)$ and $(2^{17},64)$. At $a_{\max}$ the
corresponding values of $A$ are 566 and 71. The base-2
logarithms of the binomial coefficient divided by
$Qq^{A-d}g(fA/q)$ are about 3370.57 and 292.37
respectively. Thus a small uniform bound for
same-support exceptions is false at this threshold
on both exact folded domains. Moving to a smaller
agreement threshold enlarges the proximity region.
[Crites and Stewart, *On Reed–Solomon Proximity Gaps Conjectures*,
§5, Theorem 3](https://opencryptology.org/2025/2046).

An affine line embeds in a powers fold by setting all fiber
coefficient words beyond the first two to zero. Fiber
interpolation imposes no restriction on those coefficient
words before the proximity test. The embedding also works
in a multilinear powers fold, by using two entries whose
coefficients have ratio equal to a uniform scalar. Thus
restrictions on the initial batch's base-field wire columns
do not rule out the fold counterexample. This disproves a
universal unweighted proximity premise for the fold. It
does not produce a complete accepting wrapper proof or
refute every possible theorem restricted to reachable
weighted prefixes.

There is also a finite lower bound on the raw-word decoding
list, even over the base field. For strict degree bound $d$
and required agreement count $A\ge d$, fix $B$ of $d-1$
domain points and let $Z_B(X)=\prod_{x\in B}(X-x)$.
Choose distinct $c_j\in F$ and take $p_j=c_jZ_B$.
Set the raw word to zero on $B$ and to $p_j$ on disjoint
blocks of $A-d+1$ positions outside $B$. Then every $p_j$
is a distinct decoding candidate. The number of field
elements is sufficient for all blocks in the registered
domains. Any universal list cap for this family is at least

$$
\left\lfloor\frac{v-d+1}{A-d+1}\right\rfloor .
$$

For the 8,192-row terminal's initial domain at rate
$\rho=2^{-11}$, this lower bound is 1,952 at $a=.001$
and 1,364 at $a=2.5\rho$. A universal list cap of 16 or
32 is therefore false at either threshold. The premise uses
prefix lists, so the lower bound for one private base-field
wire word applies even when all fixed columns have their
registered values.

A concrete coset construction further constrains the allowed
slack. Suppose $M$ divides both $d$ and $v$, and let $s=d/M+1$.
For a union $S$ of $s$ distinct cosets of the order-$M$
subgroup inside the child domain, put

$$
P_S(X)=X^{sM}-\prod_{x\in S}(X-x).
$$

This polynomial has degree at most $d$. For a pole
$w\in K\setminus D$, the line with words
$X^{sM}/(X-w)$ and $1/(X-w)$ has a good combination at
$-P_S(w)$. On $S$ it agrees with
$(P_S(X)-P_S(w))/(X-w)$ of degree less than $d$.
No representative of degree less than $d$ agrees with
$1/(X-w)$ on more than $d$ positions, by the root bound.
Different sets give different $P_S$. Averaging collisions
of their values over $w$ and applying Cauchy–Schwarz gives
some $w$ with at least

$$
\frac{L}{1+(L-1)d/(Q-v)}
\quad\text{distinct good scalars},\qquad
L=\binom{v/M}{s}.
$$

At terminal rate, $M=d/8$ gives agreement $1.125d/v$
and exceptional fraction at least about $2^{-20.47}$.
Even at $1.5d/v$, the choice $M=d/2$ gives exceptional
fraction at least about $2^{-94.59}$. An assumption
that budgets less than $2^{-100}$ for that fold must
therefore avoid both thresholds. This is an application of the
vanishing-polynomial and collision methods used in published
counterexamples. [Krachun, Kazanin and Haböck, *Failure of
Proximity Gaps Close to Capacity*](https://eprint.iacr.org/2026/782)
· [Crites and Stewart, §§4–5](https://opencryptology.org/2025/2046).

There is a separate obstruction even at larger agreement.
Fix an agreement count $A$ with $A-1\ge d$ and a set $B$
of $A-1$ domain points. For a fold of arity $r$, choose
$1\le j<r$ dividing $Q-1$. Set the coefficient words
$f_0$ and $f_j$ to zero on $B$. Off $B$, set $f_j(x)=1$
and $f_0(x)=-t_x$, where the $t_x$ are distinct nonzero
$j$-th powers in $K$. There are enough powers when
$(Q-1)/j\ge v-A+1$, as holds for these domains. Set all
other coefficient words to zero. For each scalar with
$\alpha^j=t_x$, the combination agrees with the zero
polynomial on $B\cup\{x\}$. A degree-less-than-$d$
representative of $f_j$ cannot agree there. Its zeros
on $B$ would force it to vanish identically. The exact
designated-support exception count is therefore at least
$j(v-A+1)$.

For the first terminal child domain $v=2^{20}$ at agreement
$.001$, $A=1049$. At arity eight choose $j=6$, giving
at least 6,285,168 exceptional scalars. At arity sixteen
choose $j=15$, giving at least 15,712,920. Both exceed
$2^{22}$. Thus the earlier illustrative cap of $2^{22}$
for each powers fold was false even at the larger slack.
The construction concerns the designated-support premise.
It does not exhibit a full wrapper forgery.

## The finite capacity assumption to register

Specify a table, indexed by stage and round, of the actual
domain, strict or loose degree, agreement threshold, generator,
list cap and maximum number of exceptional challenges. The
following version suffices for the proof. Its quantifiers are
over explicit words and field challenges, independently of
Fiat–Shamir and the proof verifier.

1. **Lists and decoding.** On each initial domain and every
   prefix of its committed word families, an efficient decoder
   enumerates all tuples of the demanded degree bounds with
   common support of size at least $\lceil aN\rceil$.
   The list size is at most a selected finite $L_i$.
   It suffices to give per-word list decoders and a bound on
   every intermediate joint prefix list. A bound for the
   full tuple alone does not bound the prefix lists used
   before the permutation, quotient and DEEP challenges.
   Use degree at most $n$ in the stock inner opening reduction
   and degree less than $n$ for the powers terminal.
2. **The stock opening batch.** Fix all raw words and
   opening claims at $\zeta,g\zeta$ outside their required
   domains. Apply the stock powers generator to the divided
   differences with the verifier's exact exponent order.
   At most $C_{i,\rm batch}$ scalars in $K$ admit an
   agreement support of density at least $a$ whose
   divided-difference words lack simultaneous
   degree-less-than-$n$ representatives on that very
   support. The raw interpolation and opening compatibility
   follow from degree slack and the root bound.
3. **The repaired terminal powers batch.** Make the same
   assertion for precisely $R$ followed by the 206 raw
   words and 208 divided differences at distinct successive
   powers. Here $R$ is an arbitrary $K$-valued word and
   the raw words are base-field valued. The divided
   differences are determined by those words and the claims.
   Fixed columns have their registered values. A field
   scalar count for a different number of inputs or an
   independent-coefficient generator is a different premise.
4. **The folds.** At each child domain use its registered
   strict degree bound and the actual powers generator of
   arity eight or sixteen, or the separately registered
   generator for a different profile. For every tuple of
   fiber coefficient words, at most $C_{i,j}$ challenges
   admit a support at density $a$ where the combination
   agrees with a codeword but the coefficient words lack
   simultaneous representatives on that support. For
   every scalar outside the exception set the property
   holds on every such support. This quantifier lets the
   weighted path argument use a child support chosen after
   seeing the challenge. An arbitrary common support
   elsewhere does not supply a parent agreement set.

These are finite assumptions restricted to registered
domains and schemes. Even at corrected slack values they
require both a defensible list bound and a numerical
exception bound. A capacity list theorem with large
characteristic and asymptotic slack gives neither by itself
for these dimensions. In particular, a bound that is
polynomial in $N$ without stated exponents can exceed the
entire error budget. A newer construction using affine
combiners supplies an unconditional finite bound in its
own Johnson regime. [Chiesa et al., *Affine Combiners for
Reed–Solomon Proximity Gaps*](https://arxiv.org/html/2611.15128v2)
· [Dao, Kominers and Thaler, *Reed–Solomon Codes Beyond
Johnson*](https://eprint.iacr.org/2026/2056).

Under these capacity assumptions, substitute $L_i$ for the
Johnson list bound and $C_{i,r}/Q$ for each batch and fold
coefficient. For the stock recursive stages the trial
coefficient remains
$(2^{64-b_i}/q)(a_i+2^{32}/q)^{t_i}$, including the admitted
noncanonical index bits. The terminal's tagged independent
trial coefficient is $2^{-b_5}a_5^{t_5}$. Apply the same
first-failure extraction proof and add the cap, concrete
challenge, adaptive budget and public-input terms. The
capacity assumptions do not alter the proof's zero-knowledge
experiment. Only the terminal proof and its external oracle
traffic are visible to the observer.

## Capacity-conditional profile near the packet target

For agreement $.001$, seven terminal queries and 36 work
bits give 105.76 bits for the final trial coefficient.
Increasing the work threshold costs no extra bytes for
the existing eight-byte index and raises expected honest
work to $2^{36}$ trials. The final trial term alone gives
no bound on the exceptional fold or batch scalars.

The inner bottleneck persists with the frozen two
base-field permutation repetitions. At the leaf their
coefficient is about $2^{-75.36}$ even with $L_0=1$.
This term requires a protocol change independently of
the proximity premise and final work parameter. With
three independent base-field permutation pairs its
coefficient becomes $L_i(160n/q)^3$. With three
independent quotient scalars the quotient term likewise
becomes $L_i((J_i-1)/q)^3$. In a Plonky2 stage with
80 routed wires and chunk width eight this adds ten
accumulator and eight quotient columns. It adds 19
DEEP evaluations, counting the additional shifted
grand product. A parent that verifies this stage must
check the larger opening list and oracle payloads.
The new registrations, row counts and packet geometry
remain to be verified.

The following values illustrate the final trial terms only.
The stock recursive queries include the actual noncanonical
index option. The terminal queries use the tagged sampling
rule.

| Stage | Agreement | Queries | Work bits | Trial coefficient bits |
| --- | ---: | ---: | ---: | ---: |
| Leaf and each standard stage | .16 | 28 | 32 | 106.028 |
| High rate | .012 | 12 | 32 | 108.570 |
| Terminal | .001 | 7 | 36 | 105.760 |

The prior 100.382-bit chain illustration is withdrawn
because its powers-fold premise violates the exact lower
bound above. A redesigned profile could use independent
scalar coefficients for the batch and each fold. The
specific multiplicity from a single powers challenge no
longer applies to that generator. Even independent
coefficients retain designated-support exceptions. For
example, with fixed coefficient one on $f_0$ and one
independent coefficient on $f_j$, the same example has
$v-A+1$ exceptional coefficient values. A new contract
must bound the actual generator, list sizes, and adaptive
budgets. Those numerical premises are unverified.

For a terminal-only screen at 8,192 rows and rate $2^{-11}$,
consider independent coefficients with proposed exceptional
probabilities $2^{25}/Q$ for the batch and $2^{22}/Q$ per
fold. These are probability bounds on the complete
coefficient vectors. They exceed the respective
single-coefficient probability floors $(v-A+1)/Q$ at
these dimensions. The proposed $L$ caps also
exceed the decoding list floor above. Both observations are
necessary checks and leave the caps unproved. With $J=135$,
the coefficients in the terminal theorem give the following
sums before first-touch budgets, Merkle errors and statement
binding. The native codec geometry derives fixed-column
values at the verifier. It assumes the same $[4,3]$ fold-bit
schedule and no extra coefficients for independent scalar
batching and folding. The verifier must already have authenticated
access to 2,818,048 bytes of fixed coefficients; their per-proof
delivery is not included.

| Agreement | List floor | Proposed $L$ | Queries | Work bits | Trial exponent | Terminal sum exponent | Derived-fixed packet |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $8\rho$ | 292 | 512 | 9 | 32 | 104 | 99.368 | 40,910 B |
| $8\rho$ | 292 | 512 | 8 | 40 | 104 | 99.368 | 37,042 B |
| $16\rho$ | 136 | 256 | 9 | 40 | 103 | 100.079 | 40,910 B |
| $16\rho$ | 136 | 256 | 8 | 48 | 104 | 100.177 | 37,042 B |

These are terminal-only projections. In the first two rows
the permutation coefficient alone has exponent about 99.79.
The eight-query 48-work-bit row has $2^{48}$ expected
honest work trials. None of the rows establishes a
100-bit chain bound or a registered packet ceiling.
The verifier-side fixed-column computation, independent
generators and inner retune all need review and registration.
[Native codec bounds and verifier-key costs](PLONKY2_FIXED_COLUMN_PLAN.md).

## Mode without a capacity premise

Use the published finite proximity bounds and explicitly
computed list bounds instead of the four capacity premises.
The original stock child stages then give the conditional
55.27-bit sum of the tabulated coefficients in the chain theorem,
before quotient-combination terms, adaptive budgets and instantiation
or binding errors. The affine terminal alone can reach a 100-bit
coefficient at larger size or work. A finite-bound chain
with a comparable whole-chain target needs registered
inner retunes for permutation repetitions, quotient and
opening batching, folding and query counts. The worktree's
change to the external terminal proof does not itself
implement those retunes.

The next verification task is to test a proposed finite
capacity contract against exact orbit examples and the
registered domains, then measure the child verifier fields
and rows after increasing its repetitions. For the
capacity-free mode, price the inner retunes separately
from the affine terminal profile.
[Affine terminal rate and work screen](PLONKY2_TERMINAL_KNOWLEDGE.md).
