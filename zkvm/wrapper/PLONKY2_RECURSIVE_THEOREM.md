# Knowledge soundness for a recursive Plonky2 wrapper

The frozen 36,759-byte packet uses five recursive verifiers. Each parent
checks a concrete Poseidon child verifier. A reduction that replaces the
child's hash by its own random oracle changes the predicate of the extracted
proof. The following theorem makes that boundary explicit and supplies a
same-execution reduction for an alternative with authenticated oracle
responses. It also identifies a route that removes the boundary by proving
the registered relation in a single stage.

## Single-stage results

Block, Garreta, Katz, Thaler, Tiwari and Zając analyze a Plonky2-style
protocol. Lemma 4.9 gives round-by-round knowledge for its exact-codeword
protocol. Theorem 4.10 compiles that protocol using batched FRI, including
the DEEP opening step. Corollary 7.6 gives adaptive knowledge error
`Q ε_rbr + 3(Q²+1)/2^κ` after BCS in the random-oracle model. Here
`Q` is the oracle query budget and `κ` is the digest width. Section 7.3.2
expressly identifies Merkle caps as an implementation detail outside
the theorem. The analyzed protocol also has its own gate identities,
commit order, opening rule and FRI parameters.
[Fiat–Shamir Security of FRI and Related SNARKs](https://eprint.iacr.org/2023/1071)

Garreta, Mohnblatt and Wagner treat variable fold arities in
Construction 4.4 and Theorem 5.2. The folding errors use a mutual
correlated agreement (MCA) bound for the powers generator at each fold's
rate and domain. At distance `δ` and analysis threshold `θ`, the
final uniform-query error is `(1−min(θ,δ))^t` for `t` queries.
Appendix A extends the approach to batching. The proximity property
must cover the actual generator, including its number of inputs.
For a repaired ZK stage, use separate inputs for the DEEP quotient
words and the unshifted mask. Distinct batching exponents prevent
deterministic polynomial cancellation. Proximity and recovery of the
claimed DEEP evaluations need separate arguments.
[A Simplified Round-by-round Soundness Proof of FRI](https://eprint.iacr.org/2025/1993)

Using a fresh ideal Keccak oracle for the terminal proof leaves its
relation free to check a concrete Poseidon child. A single-stage
ROM theorem for that terminal relation can then produce an accepted
concrete child proof. Applying a stand-alone ROM theorem at the child
would change that proof's acceptance predicate. Domain separation
does not resolve this difference. An observer can evaluate the
public Poseidon program on one input and test equality with the
putative oracle response on the same input and tag.

## Authenticated oracle interface

Fix the six registered circuits and the statement mapping. In the
alternative construction, sample separate random functions for every stage
and role. A challenge input injectively encodes the authenticated stage,
statement, round and full transcript prefix. A fresh response is an
independent sample from the round's challenge distribution. A Merkle input
injectively encodes the commitment type, position, node or leaf type and
payload. Each fresh Merkle response is uniform on `κ_i` bits at stage
`i`. The functions preserve all answers across calls.

A service evaluates the inner stages' functions. To certify a list of
input-answer records, the service checks every answer by evaluating the
specified function and then signs the canonical list. Every evaluation
appears in the service log, including an evaluation during certification.
The parent receives the child's proof and the certificate privately.
Its circuit runs the child verifier with the supplied answers. It
reconstructs the list of input-answer records in order and verifies the
certificate on that list. Every query consumes the answer tied to
its reconstructed input. The circuit pins the verification key, the
child circuit, its parameters and the carried public statement. The
terminal native verifier directly accesses its own independent function
instances.

The service is trusted to sample, log and certify consistently. Its
signature requires EUF-CMA security. Hash-based signatures can retain
the no-discrete-log constraint. Signing an in-circuit digest of the list
instead of the list itself requires a separate binding bound for that
digest. This is an application of the signed random-oracle interface.
[Proof-Carrying Data and Hearsay Arguments from Signature Cards](https://people.csail.mit.edu/alexch/research/pcd/pcd-ics-20100106.pdf)

The arithmetized random oracle model (AROM) supplies a different
interface: an evaluation oracle, a witness oracle and a batch verification
oracle. Theorem 9.4 of the AROM paper constructs zero-knowledge
proof-carrying data for polynomial-time compliance predicates using that
oracle distribution and a standard-model collision-resistant hash.
A Plonky2 adaptation would need to implement its oracle consistency
mechanism and account for its additional queries and emulator error.
This theorem applies to the paper's construction.
[Proof-Carrying Data from Arithmetized Random Oracles](https://eprint.iacr.org/2023/587)

## Same-execution extraction

Let `x` be the registered public statement. For each stage `i`, let
`R_i(x,w_i)` mean that `w_i` satisfies its circuit. Each parent relation
must imply that the projected child proof passes the certified verifier
on `x`. Each satisfying leaf assignment must yield a source witness
for `x`. These are deterministic circuit and compiler obligations.

For each stage, replace the Merkle caps by explicit oracle vectors
and the challenge answers by fresh independently sampled public coins.
Suppose this interactive protocol meets the round-by-round knowledge
interface of Block et al., Definition 3.13. It provides a bad-prefix
predicate and an efficient extractor on a decoded transcript prefix with
its prover message. Let `ε_{i,r}` bound the probability of escaping the
bad-prefix set in round `r` at any prefix where the extractor fails.
The empty prefix is bad and a complete accepting transcript cannot
remain bad. This premise concerns individual interactive protocols for
ordinary circuit constraints, including signature verification.

Let `Q_{i,r}` bound the number of distinct challenge inputs in round
`r` at stage `i`. Let `M_i` bound the number of Merkle evaluations
and the number of distinct digest values named at stage `i`. Include
the producer, any generation of oracle-dependent auxiliary input,
certification, verification and all extraction queries. Any auxiliary
input independent of the sampled oracles can be provided at the start.

**Theorem.** The joint probability of terminal acceptance and failure
to extract a registered source witness in the authenticated oracle
construction is at most

```text
Adv_euf-cma + Σ_i [ M_i² / 2^κ_i + Σ_r Q_i,r ε_i,r ].
```

The certificate advantage is for a reduction that runs the proof
producer and descent below. Probability is over the sampled functions,
signing key and the producer and extractor coins.

**Proof.** At the first evaluation of each challenge input, freeze the
caps introduced by that prefix and decode their roots recursively using
the log of Merkle preimages. Reuse the frozen vectors for all extensions
of that prefix. Fill unresolved
subtrees with fixed dummy values. Use known preprocessed vectors where
the registered parameters fix the corresponding caps. Given a successful
opening that deviates from the frozen vector, follow its path from the
cap to the first disagreement with the decoder. Either there are two
preimages of one digest or a preimage was found for a previously named,
unresolved digest. Each fresh response can hit at most `M_i` previously
named values. The collision or late-hit event has probability at most
`M_i²/2^κ_i` by a union bound. Include all cap entries when they are
first named, and all digest fields in logged node inputs. This argument
extends from one root to a cap consisting of independent registered
subtree positions.

Evaluate earlier challenge inputs and reject inconsistent earlier answers
before answering a challenge request for a later prefix. This defines
the challenge interface even for premature or malformed requests.
Charge all such earlier evaluations to their own round budgets.
Each fresh reachable challenge then has a fixed decoded prefix and
an independent response. Outside the Merkle error event, accepted
openings agree with the frozen vectors. Any accepting transcript with
no extracted witness therefore has a bad-prefix escape at a queried
round. Apply the per-round bounds to every new challenge request in
the log, including verifier requests upon an emitted proof. This
bounds all such escapes in the same execution. The prefix extractor
uses only the log and the interactive extraction algorithm.

Extract the terminal assignment, project the child proof, and verify
its certificate. A valid certificate on a list the service never signed
is a forgery. If the service signed the list, those answers equal the
original function responses, so the native child verifier accepts.
Repeat through the leaf and apply the compiler obligation. The reduction
can submit the first forged certificate. The bound follows by a union
over the Merkle errors, bad-prefix escapes and forgery. A proof first
obtained by extraction uses challenge requests already in the log or
makes new requests counted in its verification budget. The reduction
never rewinds or changes an oracle answer. Each extraction takes time
polynomial in the log and the expanded stage oracle vectors. ∎

## A software-only assumption boundary

Fuchsbauer and Sefranek isolate a zero-testing assumption for concrete
Fiat–Shamir in their PLONK protocol. Their knowledge proof uses KZG
and the algebraic group model, and their recursion uses the recursive
algebraic group model. The result motivates a separate concrete
challenge assumption here. Its extractor does not apply to Merkle
commitments or FRI.
[Plonk Without Random Oracles](https://eprint.iacr.org/2026/200)

For a concretely hashed stage, the following two assumptions suffice
after matching the interactive protocol to the arithmetization.
These are proposed proof obligations, with no verified concrete
Poseidon or Keccak bounds.

1. **Merkle preimage awareness at a cap.** For each efficient producer,
   an extractor on the producer's computation through a cap occurrence
   can assign a complete vector to that cap, within an explicit
   polynomial budget and without seeing subsequent computation.
   The joint event that a later authenticated opening in that execution
   disagrees with the assigned vector has probability at most
   `η_i`. The probability is over producer and extractor coins and
   any sampled public parameters. Allow the producer to return
   several caps and to choose which positions to open. Request
   extraction before releasing that cap's verified opening to the
   extractor, at an explicitly defined cap occurrence in the
   producer's execution. A concrete challenge remains locally
   computable by the producer. The hypothesis
   includes the access and auxiliary-input class needed to run the
   extractor on a producer that itself invokes previous extractors.
   An equivalent interface could recover known preimages of
   individual subtree digests. Ordinary collision resistance does
   not supply preimages. The definition is adapted from the
   preimage-awareness paradigm, whose usual extractor sees a
   primitive transcript. A literal implementation of Poseidon
   does not provide such a transcript to the reduction.
   [Salvaging Merkle–Damgård for Practical Applications](https://rist.tech.cornell.edu/papers/roprops.html)
2. **Concrete bad-challenge avoidance.** Fix the bad-prefix
   predicate and prefix extractor of the matched interactive
   proof. At round `r), give an efficient producer the public hash
   description and let it output the concrete challenge prefix,
   including its caps and their assigned vectors from the first
   assumption. It wins if the prefix is in the bad set, the
   interactive prefix extractor fails, and the challenge produced
   by the actual duplex leaves the bad set. Require a bound
   `γ_i,r` on this experiment. Bind assigned vectors to their
   actual cap occurrences through the first assumption. The bad set
   depends on the protocol's algebraic constraints and proximity
   predicates and does not test acceptance of a complete proof.
   Include the work nonce in the final prefix and the actual
   field-to-index map in the final bad set. Uniform-challenge
   sparseness explains the ROM bound. It does not itself bound this
   concrete game. Efficient certification of some algebraic bad
   events is possible, but general efficient membership or
   certification for the required MCA states has not been shown.

The concrete games must fix the producer class and account for
precomputation. For a fixed unkeyed hash and fixed deployment, a
nonuniform producer could hardcode any winning transcript that
exists. A uniform work-bounded formulation must charge such
precomputation, or a keyed formulation must sample a transcript seed
after advice has been fixed and pin it in the verifier. Neither
choice follows from the current profile.

To derive the wrapper bound, run the first assumption's extractor
and check the interactive prefix extractor on every frozen prefix
of the accepted proof. The set defining a bad escape need not be
efficiently decidable by the extractor. A proof for which no prefix
returns a witness either opens a cap inconsistently or realizes one
of the specified bad escapes. Hence the stage error is at most
`η_i + Σ_r γ_i,r`. Project to the next concrete child and repeat
in the same computation. Include any failure of the public-input
hash to bind the exact statement as a separate term. If the terminal
stage uses true BCS in the ROM, use its own log extractor there.
A later reduction against the concrete inner assumptions can
implement the independent terminal oracle by lazy sampling in its
own computation, including the terminal extraction. Thus it does
not change the inner verifier predicate. The reduction incurs the
costs of the preceding extractors before each stage.

This isolates a commitment assumption and a transcript assumption
without assuming knowledge soundness of the recursive proof. The
commitment assumption is a knowledge property and is not a
falsifiable game against a public transcript alone. The
bad-challenge condition identifies specific experiments for
cryptanalysis, but claiming a falsifiable PPT game also requires
efficient bad-event certification. Neither proposal changes the
public packet format on its own.

## Work and packet budget

Let `p=2^64−2^32+1`, let `b` be the work threshold and let `s`
bound the fraction of accepting FRI indices for a fixed prequery
transcript. In an independent work-and-query block with `t` queries,
the query error per nonce is at most
`(2^(64−b)/p) · (s+1/p)^t`. The second summand inside the power bounds
canonical field-to-index bias. Retaining the frozen relaxed recursive
decomposition adds `(2^32−1)/p` to that summand. The round bound
multiplies by the number of distinct nonce trials. Earlier rounds have
separate errors and gain no factor from work.
[Frozen stage audit](PLONKY2_RECURSIVE_SOUNDNESS_AUDIT.md)

At the limiting Johnson-radius value `s=√ρ` for code rate `ρ`,
the frozen schedules give optimistic query-and-work exponents of
58 at the leaf and four intermediate layers and 62.5 at the terminal.
Threshold slack and oracle query loss reduce those figures. These
are exponents for one term of the proof bound. The general Reed–Solomon
MCA conjecture up to capacity has counterexamples. A stronger bound
needs to apply to the actual generators and domains.
[On Reed–Solomon Proximity Gaps Conjectures](https://eprint.iacr.org/2025/2046)

The certificates are private witnesses. Their constraints can increase
parent row counts. The 37,359-byte ceiling at 4,096 terminal rows and
39,433-byte ceiling at 8,192 rows hold only at the remaining frozen
dimensions. They do not price signature checks, wider digests,
additional queries or the terminal masking repair.
[Packet geometry ledger](results/plonky2-joint-mask-cost.json)

## Direct wrapper

One proof directly on the registered source circuit removes recursive
oracle consistency. The source arithmetization can use the proposed
joint masking repair, with the challenge, quotient and FRI batch changes
specified in the [joint simulation note](PLONKY2_JOINT_LEAF_SIMULATION.md).
Use the actual BCS transcript with an explicitly programmable random
oracle. This route still requires establishing the repaired interactive
protocol's prefix-extraction and zero-knowledge properties. Once these
match the published compiler, the proof has a single-stage ROM theorem.
Using a concrete Keccak implementation then makes the ordinary
Fiat–Shamir instantiation heuristic, with no in-circuit oracle check.

A direct high-rate candidate with `2^19` trace rows, rate `2^-11` and
fold arity bits `[4,4,4]` has `2^30` LDE points and 128 final
coefficients. At seven queries, with the repaired leaf's 273 queried
field elements, 4,144 opening bytes, cap height zero and 25-byte
digests, the frozen codec's Merkle frontier formula gives a
56,410-byte packet ceiling. At rate `2^-5`, six queries and folds
`[4,4,3,3]` give 42,942 bytes under the same accounting. These
projections include the statement and header. They use the frozen
codec and only price the indicated geometry. A dense 135-column wire
LDE at this size uses 1,080 GiB of eight-byte evaluations alone.
Seven queries with 24 work bits
still give only 62.5 optimistic bits for the Johnson query and work
term. With work fixed, at least 14 queries are needed even for a
100-bit pre-budget value at that limit. The packet size and commit
errors need separate calculations before selecting this profile.

For the next turn, pursue the terminal masking repair independently
of inner soundness. Terminal zero knowledge avoids programming the
child's hash and retains the current trust model. For recursive
soundness, derive the actual per-round predicates and determine
whether the software-only commitment and challenge obligations can
be discharged under acceptable assumptions. The direct construction
remains a fallback with a single-stage ordinary-ROM theorem route,
a larger packet and substantial proving costs. The signed service
gives a distinct trust model.
