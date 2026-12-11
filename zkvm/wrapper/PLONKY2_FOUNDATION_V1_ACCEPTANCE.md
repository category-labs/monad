# F4: acceptance and the common agreement required by F2

This note proves the weighted acceptance obligation for
[Foundation v1](PLONKY2_FOUNDATION_V1.md). On the good event of
[F2](PLONKY2_FOUNDATION_V1_AFFINE.md), enough passing query paths yield a
single compatible raw polynomial tuple on the common support F2 requires.
If that tuple does not exist, accepting random queries are a bounded
sampling event. Acceptance alone is not a deterministic agreement guarantee.

The result uses the existing affine batching, fold schedule, and query/work
mechanism. It introduces no capacity assumption or parameter change. Its
interface consists of fixed received words and fresh query/work samples.
F5 must establish that interface for the committed Fiat–Shamir protocol.

## 1. The fixed-word verifier experiment

Use the domains and strict degree bounds from F2. There are s>=1 folds,
with r_i=2^{b_i}, v_0=N, v_{i+1}=v_i/r_i, and
d_{i+1}=d_i/r_i+b_i, for 0<=i<s. Let D_i be the domain of size v_i.
The map phi_i:D_i->D_{i+1} is phi_i(z)=z^{r_i}. Each fiber has exactly
r_i points. Define pi_0(x)=x and pi_{i+1}(x)=phi_i(pi_i(x)) for x in D_0.
Every fiber of pi_i has N/v_i original points.

Fix a complete prefix through the final polynomial, before query/work
outputs. The prefix and its associated words specify:

* all raw words, DEEP claims, and the mask word; their affine combination
  is the function U:D_0->K;
* the committed FRI words G_i:D_i->K for 0<=i<s;
* the fold challenges, which define F_i:D_{i+1}->K by interpolating each
  fiber of G_i and applying the registered affine fold to its coefficients;
* a final coefficient vector of length d_s, defining P_s in K[X] of degree
  below d_s. Set G_s(y)=P_s(y); there is no final committed word.

The words may be adversarial and need not be low degree. Each G_i was fixed
before its fold challenges, as F2 requires. U need not equal G_0. No later
claim, opening response, or query index may change these functions.

For an original point x, the verifier's algebraic path predicate is

\[
 G_0(x)=U(x),\qquad
 G_{i+1}(\pi_{i+1}(x))=F_i(\pi_{i+1}(x))
 \quad(0\le i<s).                                      \tag{1}
\]

All parsing, authentication, and global quotient checks can only remove
accepting proofs. Under the fixed-word interface, (1) is exactly the
algebraic part of one query. Merkle authentication itself is not replaced
by an algebraic assumption; F5 must show that every authenticated value
equals the corresponding fixed word value.

## 2. Weights count original paths

Let I_0={x in D_0:G_0(x)=U(x)}. Recursively define

\[
 I_{i+1}=\{x\in I_i:
 G_{i+1}(\pi_{i+1}(x))=F_i(\pi_{i+1}(x))\}.
\]

Thus I_i contains paths passing the initial link and all links into G_i;
I_s contains exactly the paths satisfying (1). For y in D_i, define

\[
 \omega_i(y)=\frac{|I_i\cap\pi_i^{-1}(y)|}{N}.
\]

These weights obey 0<=omega_i(y)<=1/v_i. At stage zero they are either
zero or 1/N. Their exact transition is

\[
 \omega_{i+1}(y)=
 \mathbf1[G_{i+1}(y)=F_i(y)]
 \sum_{z\in\phi_i^{-1}(y)}\omega_i(z).                  \tag{2}
\]

Equation (2) follows by partitioning the original preimages of y by their
parent point z. The new link is constant on the whole fiber, but the
incoming weights need not be equal. In particular, the argument never
replaces a partially successful fiber with a uniform distribution.

For any polynomial P, write

\[
 M_i(P)=\sum_{y\in D_i}\omega_i(y)\mathbf1[P(y)=G_i(y)].
\]

The fraction of passing paths is p=|I_s|/N=M_s(P_s). This equality uses
G_s=P_s, rather than any assumption about honest final coefficients.

## 3. One backward step

Fix a realization on F2's simultaneous good event for fold i. Let P be
any polynomial of degree below d_{i+1}. Let

\[
 S=\{y\in D_{i+1}:\omega_{i+1}(y)>0,
                         \ P(y)=G_{i+1}(y)\}.
\]

By (2), P(y)=F_i(y) on S. Suppose M_{i+1}(P)>=tau+b_i/v_{i+1} and
A_i<=ceil(tau*v_{i+1}), where A_i is the agreement parameter already
checked for this fold in F2. The cap on each weight implies

\[
 |S|\ge\left\lceil v_{i+1}M_{i+1}(P)\right\rceil
       \ge\lceil v_{i+1}\tau\rceil+b_i\ge A_i+b_i.       \tag{3}
\]

F2 reverses the b_i affine levels on this designated set. It supplies
polynomials C_j of degree below d_i/r_i agreeing simultaneously with the
fiber coefficient words on a subset T of S with |S minus T|<=b_i. Its
reconstructed polynomial

\[
 \widehat P(X)=\sum_{j=0}^{r_i-1}X^jC_j(X^{r_i})
\]

has degree below d_i and agrees with G_i on every point in every fiber
above T. Hence (2) gives

\[
 \begin{aligned}
 M_i(\widehat P)
 &\ge \sum_{y\in T}\sum_{z\in\phi_i^{-1}(y)}\omega_i(z)\\
 &=\sum_{y\in T}\omega_{i+1}(y)\\
 &\ge M_{i+1}(P)-b_i/v_{i+1}\ge\tau.                    \tag{4}
 \end{aligned}
\]

The middle equality uses T contained in S, so every y in T passes the
new link. Removing a child point costs at most 1/v_{i+1}, not 1/N and
not a full unit of weight. Polynomial degree and support guarantees come
from the same F2 reconstruction. No independent choice of a polynomial
for each original query is allowed or needed.

The set S and its weights may depend on the whole transcript. F2's good
event quantifies over every polynomial and every designated agreement
set, which is why (3)–(4) apply to these later choices.

## 4. From many passing paths to the raw common support

Choose analysis thresholds tau_0,...,tau_s already consistent with F2:

\[
 \begin{split}
 &0<\tau_0,\quad \tau_s<1,\quad
   \lceil N\tau_0\rceil\ge A_B+10,\\
 &\tau_{i+1}=\tau_i+b_i/v_{i+1},\quad
   A_i\le\lceil v_{i+1}\tau_i\rceil\quad(0\le i<s).
 \end{split}                                           \tag{5}
\]

The integers A_B,A_i and their finite hypotheses are exactly those of F2.
The thresholds are proof-analysis quantities, not extra protocol messages.
The fixed example below retains their archived values without retuning.

Suppose p>=tau_s. Start with the transmitted P_s. Apply (4) for
i=s-1,...,0 to obtain P_i of degree below d_i with M_i(P_i)>=tau_i.
At stage zero, define

\[
 S_0=\{x\in I_0:P_0(x)=G_0(x)\}.
\]

Then |S_0|=N M_0(P_0)>=ceil(N tau_0)>=A_B+10, and P_0=U on S_0.
Apply F2's batch inversion to this designated set. After losing at most
ten original positions, it supplies representatives of every raw and
divided-difference word on a **single common subset** of size at least A_B.
Nonmask representatives have degree below d_0-10; the mask representative
has degree below d_0. F1 therefore identifies fixed columns, proves base-field
coefficients, and transfers every claimed opening. This is precisely the
compatible tuple required by F3, retaining its degree slack.

This proves the deterministic implication on the F2 good event:

\[
 p\ge\tau_s\quad\Longrightarrow\quad
 \text{an F1–F2-compatible tuple exists on at least }A_B\text{ points}. \tag{6}
\]

If no such tuple exists, p<tau_s. No additional field-challenge error is
introduced by the weighted induction. For a public-coin execution, the
probability of leaving F2's good event is at most epsilon_B+sum_i epsilon_i,
with those finite terms and their conditioning as proved in F2.

If the global quotient checks also accept, F3 converts the tuple in (6)
to a gate/copy assignment outside F3's bad event. Exact public inputs retain
F3's separate Poseidon binding premise. F4 does not strengthen that premise.

## 5. The query and work sampling event

Fix a complete prefix and its received words before fresh query sampling.
Sample t original indices independently with replacement. Bit reversal is
a permutation, so this samples independent uniform points of D_0.
The probability all algebraic paths pass is exactly p^t. If (6) cannot
produce a compatible tuple on F2's good event, this probability is at most
tau_s^t. Query collisions need no separate loss: with-replacement sampling
already includes repeated indices. Codec deduplication does not change
the t underlying random draws.

For one complete prefix pfx and one work index j, the work predicate uses
a separate uniform 256-bit oracle response. Its first 64 bits must have
at least w leading zeros, so its success probability is exactly 2^{-w}
for the implemented 0<=w<=48. For fresh independent work and query roles,

\[
 \Pr[\text{work passes and all paths pass}\mid\mathrm{pfx},j]
     =2^{-w}p^t\le 2^{-w}\tau_s^t                     \tag{7}
\]

when p<tau_s. This is an unconditional joint event for that trial. After
conditioning on successful work, its remaining query probability is p^t;
one cannot keep a further factor 2^{-w} in that conditional probability.
F2/F3 field exceptions likewise are not multiplied by this work factor.

In a single public-coin execution with one fresh trial, (6)–(7) give

\[
 \Pr[\text{accept and no compatible tuple}]
 \le \epsilon_B+\sum_i\epsilon_i+2^{-w}\tau_s^t.        \tag{8}
\]

Without work sampling, use tau_s^t instead. Statement extraction adds F3's
terms and its public-input binding term; these are not part of (8).

## 6. Adaptive trials: the precise contract with F5

Fix one trusted registration. A trial group is the pair (pfx,j), where
pfx is the canonical transcript through the final coefficients and j is a
valid work index. It contains the one work response and all t query-index
responses for that pair. At the **first touch of any member**, require that
the complete path predicate is fixed, and that all group responses are
fresh uniform values independent of that predicate conditional on the
history. This is the interface to F5, not an assumption of honest queries.

One may privately sample the entire group at its first touch, reveal only
the requested response, and cache the rest. If its fixed path fraction is
below tau_s, (7) bounds the event that the whole group is successful,
conditional on every history at activation. The adversary may inspect
queries before work, stop after any failure, revisit a trial, or select its
final output after seeing many trials. These choices cannot enlarge the
probability of the full success event already defined at first touch.

For a deterministic upper bound U_trial on distinct activated groups,
including groups first touched by final verification, the union bound is

\[
 \Pr[\text{some activated low-agreement group succeeds}]
     \le\min\{1,U_{\rm trial}\,2^{-w}\tau_s^t\}.        \tag{9}
\]

To justify adaptivity, number groups by activation, assign an empty event
to unused slots, and take the conditional expectation of each slot's
indicator before summing. Do not substitute the eventual observed number
of lucky trials into a bound that required a prior cap. Repeated calls
reuse one group, and partially inspected or discarded groups still count.
Successful work does not authorize treating the subsequently chosen prefix
as independent of its query samples.

The pinned transcript has the required address separation for this
sampling lemma. Work and query hashes have distinct type bytes, 5 and 6.
Each hashes a length-delimited literal prefix. Work appends w and j;
query sampling first appends the canonical work record (tag 7, byte
representation, length 8, j), then appends the query ordinal and domain
bit length. Removing that final 21-byte work record from a canonical query
prefix recovers the unique (pfx,j). Query ordinals 0,...,t-1 have distinct
addresses. Different valid groups have disjoint addresses within the
fixed registration. Hypothetical prefixes with incorrect earlier challenge
values still define a fixed path test; verification must recompute those
earlier values before accepting.

The code permits j<128*2^w, with rejection beyond that limit. This is a
per-prefix cap, not a cap on all prefixes or oracle calls. F5 must account
for all activated field groups, trials, speculative calls, registration
binding, and verifier calls. In particular, F4 has **not** proved that a
Merkle root alone supplies fixed complete words before first touch. That
extraction/binding step and the field-challenge oracle coupling remain F5.
Equation (9) closes the adaptive sampling lemma conditional on that interface.

## 7. Correspondence to the pinned verifier

The reference is the same 221-file
[source manifest](results/plonky2-foundation-v1-source.json) used for F2–F3.
The following facts were checked in that source; complete byte-level
correspondence remains F8.

* `terminal_zk/mod.rs::finish_challenges` checks exactly t queries, s FRI
  roots, and d_s final coefficients. It appends every final coefficient
  before work/query sampling. Thus the query loop cannot silently accept
  a short query vector via `zip`.
* `terminal_zk/fri.rs::verify_queries` compares the selected coordinate of
  G_0 with `batch_value`, authenticates the full fiber, computes its fold,
  and repeats the selected-coordinate comparison at the next stage. Its
  final check evaluates the transmitted polynomial at pi_s(x). These
  are (1), and no extra low-degree claim about a malicious G_i is used.
* Its stored position is shifted right by b_i. If L=log_2(v_i), position
  k=2^{b_i}B+a has bit reversal
  rev_L(k)=rev_{L-b_i}(B)+2^{L-b_i}rev_{b_i}(a). Consequently contiguous
  stored blocks are exactly the fibers of z->z^{r_i}. Raising x to r_i
  gives the domain point indexed by B on the child domain.
* `terminal_zk/affine.rs::fold_value` removes the within-block root factor,
  reverses the block into natural order, interpolates it, and reduces its
  coefficients at x^{r_i}. Its output depends on the fiber and challenges,
  not on which member of that fiber supplied x. This is the F_i used above.
* `terminal_zk/hash.rs::query_index` masks a uniform 64-bit word to the
  registered log_2(N)<=32 bits. This is exact uniform sampling, with no
  modulo bias or query rejection. `verify_work` uses the distinct work role.
* `terminal_zk/codec.rs::decode_with_challenges` reconstructs one omitted
  fiber slot from the preceding value, authenticates the **complete**
  reconstructed leaf, and checks every queried slot in a shared block.
  Omitting the transmitted slot does not omit its authenticated constraint.
  Duplicate queries share encoded data while retaining their original indices.
* Derived fixed values are obtained from the immutable registration in the
  byte decoder, or checked by `validate_fixed` on the structured API path.
  They are the same fixed words used by F1, not arbitrary query answers.

## 8. Fixed example, checks, and remaining obligations

The [checker](tools/check_foundation_acceptance_f4.py) uses the saved F2
certificate and profile without searching or changing parameters. The
domains are (16777216,1048576,131072), strict degrees (8256,520,68), and
fold bits (4,3). It retains t=13 and w=32.

| Stage | Archived threshold | Required F2 agreement |
| --- | --- | --- |
| Initial batch | 410320110329 / 16384000000000 | A_B=420148 after ten losses |
| After fold 0 | 410382610329 / 16384000000000 | A_0=26260 after its four losses |
| After fold 1 | 410757610329 / 16384000000000 | A_1=3283 after its three losses |

The fold losses are exactly 4/1048576 and 3/131072. The initial integer
threshold supplies at least 420168 positions, hence at least 420158 after
the ten batch losses; this exceeds the required 420148. We retain this
saved margin and do not lower any threshold. The final threshold is about
0.02507065. Its t-query coefficient is about 1.5458e-21, and its joint
one-trial work/query coefficient is about 3.5991e-31. These are coefficients
for explicit trial accounting, not a security level for the complete scheme.

The [certificate](results/plonky2-foundation-v1-acceptance-certificate.json)
records exact fractions, all threshold and degree checks, finite checks of
partial-fiber path weights, and the storage-index identity. Those finite
checks support the written universal proof; they do not replace it.

F4 is closed for the fixed-word public-coin interface, together with the
conditional adaptive trial lemma (9). F5 must still construct and justify
that interface for the actual hash transcript and commitments. F6's joint
ZK simulation, F7's assembled concrete budgets, F8's complete implementation
correspondence, and F9's direct ZisK relation remain open. No native proof
generation, benchmark, or optimization is part of this closure.

Next: close F5, starting with the frozen-word extractor and first-touch
challenge groups, while preserving the architecture and parameters.
