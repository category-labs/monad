# Accounting for transcript-keyed AES grinding

**Open application obligation:** the [multilinear-fold audit](BCHKS_MULTILINEAR_TRANSFER.md)
finds that a physical fold has one ticket before its first coordinate, followed
by further prover wires and ungrounded coordinate challenges. The ticket-pair
lemma below does not establish the ledger's discount for that whole adaptive
fold. Its use for those terms, and therefore the aggregate security estimates
derived from them, remains unverified. This is a transcript-placement issue,
independent of choosing AES or BLAKE3 as the ticket predicate.

This note completes the classical oracle-query accounting for the proposed
grinding replacement. It is a conditional transfer argument for the grinding
terms, not a new proof of the complete ZK wrapper's Fiat–Shamir transform.
The [integration report](AES_GRINDING_INTEGRATION.md) records the default AES
implementation and complete proof verification. The BLAKE3 sub-128-KiB profile
remains the measured comparison.

## Interface and model

Let C be the canonical transcript prefix at a grinding point, including the
profile, statement, preceding messages and fold/query label. Set K = Key(C),
where Key is a domain-separated ideal transcript output with 256 bits. Encode
nonce n as X(n) = LE64(n) || 0^64. Its ticket is valid when the first g bits of

    AES256_K(X(n)) XOR X(n)

are zero. Absorb the eight-byte nonce before deriving the subsequent challenge.
The key is fixed throughout the search and expanded only once. Replaying C
and n gives the same subsequent challenge, not a new attempt.

Model AES as an ideal cipher with independent uniform 128-bit permutations
per key, exposing forward and inverse queries. Keep the transcript idealization
separate. Standard secret-key PRP security does not imply this public-keyed
model. All bounds below are for classical queries.

The analysis allows adaptive prefixes, interleaved events, early transcript
challenge queries, and cipher queries before the corresponding key is derived.
When a challenge is queried before Key(C), expose Key(C) to the adversary too;
this strengthens the adversary and charges one key exposure. Repeated prefix
queries are memoized. Within the ideal transcript abstraction, the subsequent
challenge oracle Challenge(C,n) is independent of the key output and cipher.
Concrete BLAKE3 transcript framing and state collisions remain obligations of
the existing transcript idealization, not properties proved by the ideal cipher.

## Keys queried in advance and repeated keys

Let S count distinct exposed prefixes and D all cipher queries, including
preprocessing and verifier queries. At a new key exposure, at most D previously
touched cipher keys and at most S-1 earlier assigned keys are problematic.
Define BadKey to occur if a newly assigned key was touched before assignment or
duplicates a key assigned to another prefix. Adaptive choices do not change
the uniformity of a fresh ideal key output. A union bound gives

    Pr[BadKey] <= (S*D + S*(S-1)/2) / 2^256.

The bound intentionally overcounts. Queries to a key after its assignment are
ordinary cipher queries, not BadKey events. Reusing the same prefix is not a
collision and gives no independent ticket/challenge pair. Stop the analysis
at the first BadKey event; the remaining bounds apply to the unexposed random
permutation entries before that stopping time.

## Tickets alone

Write N = 2^128. After m pairs have been exposed under one assigned key, a
fresh forward query fixes x and receives a uniform unused y. At most N/2^g
outputs satisfy the feed-forward condition. An inverse query fixes y and
receives a uniform unused x, with the same upper bound on qualifying inputs.
Restricting x to the nonce encoding can only decrease the probability. Thus

    Pr[new valid ticket | history] <= 2^-g / (1 - m/N).

This is a direct counting argument. It does not switch the whole permutation
to a random function or pay a generic birthday distinguishing bound.

## Tickets together with bad proof challenges

The ticket lemma alone is insufficient to justify the proof's grinding credit.
The adversary may inspect a challenge before looking for its ticket.

For one phase, assume the round-by-round proof supplies a bad-challenge event
of probability at most delta for every fixed eligible prefix/candidate. Its
bad set must be fixed independently of that fresh challenge; it cannot be
chosen after seeing the challenge. This is the inherited proof obligation.
Let H be distinct subsequent-challenge exposures, D cipher queries, D_inv the
inverse queries, and M an upper bound on exposed cipher pairs under any key.
Include the final verifier's fresh exposures in these counts. Before BadKey,
the probability of a valid ticket paired with a bad challenge is bounded by

    delta * [ 2^-g * (H + D)/(1 - M/N)
              + H*D_inv/(N - M) ].                         (1)

Here is the accounting for all possible orders of first exposure:

1. **Cipher pair first.** At most D fresh pair exposures can create tickets.
   Each has probability at most 2^-g/(1-M/N); a subsequent fresh challenge is
   bad with probability at most delta. This contributes the D term.
2. **Bad challenge first, then a forward query.** The expected number of bad
   challenge candidates is at most H*delta. Each candidate has one input pair
   that can be exposed forward for the first time. Its conditional ticket
   probability is at most 2^-g/(1-M/N), giving the H term. Selecting only known
   bad candidates does not increase their expected number.
3. **Bad challenge first, then an inverse query.** At any inverse query, let B
   be the number of already exposed bad-challenge nonce inputs under that key.
   The returned input is uniform over at least N-M remaining inputs. At most B
   can complete such a candidate, even allowing the adversary to choose an
   output that makes their ticket condition automatic. The conditional
   probability is at most B/(N-M). Since E[B] <= H*delta, summing over inverse
   queries gives the last term in (1).

Repeated pairs and challenges add no new candidates. A valid input belongs to
one nonce; distinct prefixes have distinct assigned keys until BadKey. This
prevents a single exposed pair from yielding arbitrarily many fresh challenges.
The argument bounds the probability of any successful candidate by its expected
count, so adaptive selection and early stopping are covered by fixed maximum
query budgets. For different phases, sum (1) using their own delta and g.

The inverse cross-query term is the material addition to the earlier design
note. It must not be silently replaced by a random-oracle claim.

## Relation to the current ledger

The inspected STIR calculator discounts designated errors by `.ground(g)`;
WHIR delegates those terms to it and adds its own errors. The hiding prover
has four fold nonce events and four query nonce events. The opening reduction
has no nonce. The final query nonce is shared by main and mask challenges, so
their union bound must not receive multiple independent grinding discounts.

Use a_j = delta_j * 2^-g_j for a discounted term. Equation (1) transfers that
term, with the extra inverse contribution and BadKey bound above. It does not
add grinding credit to undiscounted algebraic, masking or binding terms.

For a deliberately conservative envelope, suppose the existing classical
Fiat–Shamir argument supplies a per-query coefficient epsilon covering these
phase errors and the other relevant terms. With total oracle budget Q covering
key, challenge, cipher and final verifier exposures, Q < N, and g_j <= g_max,
the transferred contribution is bounded by

    Q * epsilon / (1-Q/N) * (1 + Q*2^g_max/(4*N))
      + 3*Q^2 / (2 * 2^256).                               (2)

We used H+D <= Q, H*D_inv <= Q^2/4 and S,D <= Q. Any separate failure terms
of the inherited compiler/transcript analysis must still be added. Equation
(2) is not an assertion that the current numeric ledger already proves that
entire compiler premise. The recorded label "interactive soundness" does not
turn a computational grinding discount into unconditional interactive error.

As a conditional calibration only, substitute the existing coefficient
epsilon = 2^-100.43332796790054 and g_max = 26. At Q = 2^64 the inverse
relative correction is 2^-40 and the normalized coefficient is effectively
unchanged. At Q = 2^100 the inverse correction is 1/16 and the normalized
coefficient has about **100.346 bits**. This is a coefficient in a query-budget
bound: it is not a claim of 2^-100 failure against a 2^100-query adversary.
The key term is also included in the executable calibration record.

Consequently, the conservative replacement accounting does not consume the
current profile's full 0.433-bit margin for Q <= 2^100, under the stated
compiler premise. Higher grinding, larger query budgets, AES-128 keys or
quantum adversaries require their own accounting. AES-256 is chosen here to
retain the full 256-bit key namespace of the transcript seed; this does not
claim that every AES-128 construction has only 64-bit security.

## What is finished and what remains

The adaptive classical ticket/bad-challenge accounting is specified by (1),
the key exception bound, and the conservative conditional envelope (2). This
specifies the conditional transfer used by the wrapper's AES profile.
It preserves the existing full-rate agreement conjecture and other proof
assumptions rather than resolving them.

For production qualification, discharge the inherited round-by-round and
Fiat–Shamir compiler premises for the complete custom ZK protocol, validate the
actual labelled transcript against the ideal abstraction. The integrated AES
profile has a distinct registered identity. No unqualified complete-system or
quantum theorem is claimed here. Ordinary AES test vectors establish functional
correctness, not the ideal-cipher assumption.

Source anchors: `hypercat/src/crypto/grinding.rs`,
`hypercat/src/crypto/transcript.rs`, `hypercat/src/pcs/stir/soundness.rs`,
`hypercat/src/pcs/whir/zk.rs`, and `hypercat/src/pcs/whir/zk/base_case.rs`.
The upstream [WHIR paper](https://eprint.iacr.org/2024/1586) is background for
the proof system; the AES accounting above is our derivation, not a theorem
attributed to that paper.
