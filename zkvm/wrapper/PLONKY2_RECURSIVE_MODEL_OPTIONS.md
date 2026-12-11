# Models for recursive hash-based wrapper soundness

The terminal proof has a classical random-oracle argument for its
registered circuit relation. That circuit checks the high-rate child's
concrete Poseidon verifier. The terminal extractor therefore obtains a
proof accepted by that verifier, with the stated public-input binding
condition. The next extraction would need a theorem for the same
concrete child predicate. A stand-alone proof for an independently
sampled hash oracle applies to a different predicate.
[Terminal knowledge theorem](PLONKY2_TERMINAL_KNOWLEDGE.md)
· [Frozen recursive verifier audit](PLONKY2_RECURSIVE_SOUNDNESS_AUDIT.md).

The closest published comparison is a weak proof-carrying data (PCD)
construction with explicit oracle-call records. It has a sound
idealized recursion theorem and gives a rationale for parameter choices
in concrete recursive STARKs. The transfer to the arithmetized
implementation remains a heuristic. In the wrapper, the public records
would also remove the privacy boundary that keeps child proofs private.
[Chiesa, Guan, Samocha and Yogev, *Security Bounds for Proof-Carrying
Data from Straightline Extractors*, Theorem 1 and §2.3](https://eprint.iacr.org/2023/1646).

## The theorem for an oracle-visible chain

Fix one registered relation at each of the six stages. Stage zero
implements the registered source relation. At each higher stage,
implement the prior registered verifier as a computation with calls to
the same ideal hash instance used by that prior proof. For every such
call, the prover supplies its ordered input and claimed output in a
record. A transcript includes every record required to check the
prior proof and its corresponding lower-stage verification.

An ordinary parent circuit checks the prior verifier by consuming
these records. It reconstructs each input, enforces exact equality
with the input in the corresponding record, consumes its claimed
output, and checks acceptance and the propagated statement. It rejects
extra or missing records. The parent proof binds the records as public
input, and the native verifier checks them against its oracle. A
functional encoding that checks only the public hash output of the
parent tape still needs to bind the exact tape bytes. No stage may
infer a missing oracle evaluation from a witness-provided output.

The reduction runs the adversary and native verifier with one lazy
oracle table. The terminal extractor gives the prior proof, and native
tape verification implies that the child is accepted by its oracle
verifier. Apply the child's extractor in that same experiment, keeping
all logged calls and answers, including calls made by native
verification or during descent. A first failing stage is an accepting
argument with failed extraction for the corresponding stage producer.
A union bound over these events is

$$
\Pr[\text{accept and fail to extract the registered source witness}]
\le \sum_{i=0}^{5}\epsilon_i(T_i,Q_i)+\epsilon_{\rm statement}.
$$

Here $T_i,Q_i$ bound the running time and oracle activity of the
producer and verification used at stage $i$, including any extraction
above it. The error $\epsilon_i$ must be proved for each registered
oracle protocol with the relevant adaptive auxiliary input. The
term $\epsilon_{\rm statement}$ covers exact public-input binding when
the circuit carries a digest. Deterministic obligations are the
matching child-verifier equations and projection of the leaf
assignment to the source witness. The general PCD theorem gives
stronger accounting for its uniform construction and extractor
interface. The explicit six-stage union bound keeps differing
registers, challenge schedules and budgets visible. A tape theorem
alone supplies no per-stage error for the legacy Poseidon duplex,
Merkle caps, or relaxed recursive index rule.
[Recursive theorem obligations](PLONKY2_RECURSIVE_THEOREM.md)
· [Block et al., *Fiat–Shamir Security of FRI and Related SNARKs*](https://eprint.iacr.org/2023/1071).

The oracle tape is a material packet and privacy change. A direct
codec carries the queried wire values as input to leaf hashes. At
the frozen query counts, the five child stages have 124 query paths
in total. At 135 field elements per wire leaf and eight bytes per
element, the literal rows alone occupy 133,920 bytes when the
positions are distinct within each stage. The immediate high-rate
child contributes 12,960 bytes of that amount. This estimate excludes
other oracle inputs and outputs, authentication, proof fields and
framing. It prices that literal tape layout and establishes no
minimum for other constructions. The top circuit would also change
because it consumes tape inputs wherever the concrete child
verifier currently evaluates a hash.

The public observer would see those queried rows and the child
verifier's hash inputs, including proof-dependent transcript
messages. The terminal simulator for the masked proof receives the
statement and registration and does not simulate those records.
At most its existing argument can hide additional disclosures
conditional on a supplied public tape after the changed relation is
proved. Exporting the tape changes what the observer receives as
part of the statement. The weak ROM construction does not preserve
the wrapper's present packet zero-knowledge claim.
[Frozen query and wire geometry](PLONKY2_RECURSIVE_SOUNDNESS_AUDIT.md)
· [PCD comparison, Remark 2.3](https://eprint.iacr.org/2023/1646).

## Why an ideal cipher does not give the current relation

An ideal permutation exposes a sampled permutation, and optionally
its inverse, through an oracle interface. If a native verifier
uses that interface while the recursive verifier checks the fixed
Poseidon or AES computation, their child predicates differ. At a
fixed input, one can compute the public concrete primitive and
compare it with the ideal response. For a full-width ideal
permutation of $s$ bits, equality on that fixed input has probability
$2^{-s}$. The two interfaces therefore cannot be identified by a
black-box reduction that also gives access to the concrete circuit.

Replacing the recursive verifier's arithmetic with ideal permutation
gates would make the predicates agree in a relativized model. The
parent must then enforce the consistency of those gate outputs. An
ordinary Plonky2 circuit has no such oracle gates. Simply adding
input-output wires lets a dishonest prover choose the outputs.
Publishing the records and checking them as above works for either
a random-function or an ideal-permutation interface, provided the
stage security theorems use the same respective model. Sampling a
large ideal permutation and publishing its complete implementation
is also an oracle-model change with prohibitive representation
cost. A uniformly random permutation on $2^s$ points has
$\log_2((2^s)!)$ bits of entropy. Almost all such permutations
require exponentially many gates in a bounded-fan-in Boolean
circuit, by counting circuit descriptions.

An indifferentiability result can transfer a compatible
oracle-access experiment from a specified sponge with an ideal
permutation to a random oracle. Its simulator must handle all
permitted interfaces and account for underlying query cost.
Ordinary indifferentiability does not provide a fixed small
arithmetic circuit for the sampled relation. Even the stronger
notions for preprocessing or multiple stages do not supply that
circuit. A duplex-to-ROM argument must also match the actual
absorption, squeezing, commitment roles, work test and index
sampling. A theorem for a different sponge does not give those
losses for the frozen Goldilocks Poseidon transcript.
[Carolan, Poremba and Zhandry, *(Quantum) Indifferentiability and
Pre-Computation*](https://eprint.iacr.org/2024/1727)
· [*Redeeming Reset Indifferentiability*](https://eprint.iacr.org/2021/288).

## The concrete-Poseidon heuristic

For the unchanged packet, the published PCD analogy supports
using the explicit oracle chain as an idealization of the
concrete chain. That comparison explains why straightline
recursion can avoid repeated extraction loss when all
hash evaluations are observable and consistent. The
additional assumption is that concrete, non-black-box
hash use does not give a material advantage. It is an
instantiation heuristic, not a theorem about this Poseidon
circuit. To make the claim more specific, use two separate
stage games that stop at prefixes and never test the full
desired extraction conclusion.

1. **Preimage awareness of positioned caps.** Fix a producer and
   a cap occurrence in its execution through a challenge prefix.
   An extractor, with its prescribed access to the producer
   computation up to that point, supplies a word for each cap
   subtree. The adversary wins if a later accepting opening
   disagrees with that word. Bound the win probability and
   extraction runtime for producers that receive auxiliary data
   from higher stages and may run their extractors. The concrete
   game must state exactly what computation state the extractor
   sees. An instrumented API call trace covers software that
   actually uses that API. A general adversary can evaluate an
   equivalent arithmetic circuit outside it.
2. **Avoidance of bad challenges on the resulting prefixes.**
   Fix the decoded-prefix round predicates independently of
   the complete verifier's acceptance. A producer wins if the
   actual concrete challenge hits the relevant algebraic exception
   or carries a prefix with no satisfying decoded candidate into
   the next good proximity class. At the last round, it wins on
   successful work and passing queries for a below-threshold
   bound on path weight. Use the actual duplex and relaxed index
   map. The game must account for all prefixes the producer
   considers and must include the information used by the cap
   extractor when its words define the predicates.

A precise deployment hypothesis can bound these games for
uniform work-bounded producers and charge all preprocessing.
Alternatively it can specify fresh public keys for an actual
keyed hash registration and take nonuniform advice independent
of those keys. The fixed unkeyed frozen circuit has no such
fresh key. An unqualified nonuniform assumption against arbitrary
advice can let the advice include a winning prefix from the
fixed function. Merkle collision resistance only relates
different explicit openings. It does not construct the earlier
word. Statistical sparseness under a random challenge only
bounds the second game in a model that provides the required
conditional distribution.

Under bounds for both games, match the existing proof equations to
the prefix tests and apply first-failure descent. This uses
stage-local assumptions, with the sum of their errors and the
statement-binding terms. No known concrete Poseidon bounds
discharge those assumptions here. A claim based on them must
carry the error functions and the admissible producer class.
[Dodis et al., *Salvaging Merkle–Damgård for Practical Applications*,
for the preimage-awareness interface](https://rist.tech.cornell.edu/papers/roprops.html)
· [Concrete-stage games](PLONKY2_RECURSIVE_THEOREM.md).
The instantiation step is also explicit in the transparent
recursion proof in [Chiesa et al., *Fractal*](https://eprint.iacr.org/2019/1076).

## Alternatives that change the protocol

**Arithmetized oracle.** Chen et al. sample a joint distribution
consisting of an evaluation oracle, a witness oracle and a
random low-degree extension of a verification predicate for
their joint answers. They prove a succinct PCD construction
in that model from a collision-resistant hash and introduce
an oracle emulator with a statistical error. Their proposed
software instantiation evaluates a concrete arithmetization
polynomial. It is a heuristic for the joint oracle
distribution. The PCD theorem includes a specific mechanism
to accumulate and batch-check the hidden calls. A Plonky2
port needs that mechanism or a new proof of equivalent
consistency, an emulator and query budget, and new
arithmetizations, verifier data and packet sizes. Replacing
the Poseidon gate with an oracle-output wire is insufficient.
The related low-degree random-oracle model likewise changes
the interfaces and sampling law. [Chen et al., *Proof-Carrying
Data from Arithmetized Random Oracles*, §§4, 9](https://www.repository.cam.ac.uk/items/791f14ff-01d2-4f2c-9cd6-026ce1ed2693)
· [Chen, Chiesa and Spooner, *On Succinct Non-Interactive
Arguments in Relativized Worlds*](https://iacr.org/archive/eurocrypt2022/132760105/132760105.pdf).

**Authenticated oracle records.** A trusted oracle can sign
canonical evaluation records. The parent verifier consumes
the records as private witnesses, reconstructs their exact
inputs and checks the signature. The extractor obtains the
same recorded oracle answers or a signature forgery. The
bound adds signature unforgeability to the instantiated
per-stage errors. Hash-based signatures avoid discrete-log
assumptions. This option keeps records out of the packet but
requires trust in the service and does not hide inputs from
that service. It adds in-circuit record and signature checks.
The signed and open-and-sign ROM literature establishes
proofs in such augmented interfaces. The open-and-sign paper's
concrete HyperNova analysis uses an elliptic-curve cycle, so
that instance does not meet the wrapper's no-discrete-log
constraint. [Chiesa and Tromer,
*Proof-Carrying Data and Hearsay Arguments from Signature
Cards*](https://people.csail.mit.edu/alexch/research/pcd/pcd-ics-20100106.pdf)
· [Maller, Mohnblatt and Zapico, *IVC in the Open-and-sign
Random Oracle Model*](https://opencryptology.org/2025/1663)
· [Hash-based signature standard](https://csrc.nist.gov/pubs/fips/205/final).

A smaller trusted-service circuit would instead verify a signed
receipt for a successfully verified child proof. The service runs
the pinned child verifier under the same ideal oracle, stores the
accepted proof, and signs the stage, registration, exact statement
and a unique receipt identifier. The parent checks the private
receipt signature against the registered key. A reduction that
extracts the receipt either finds its exact message in the service
log and retrieves the accepted child proof, or submits a forgery.
The stage protocol still needs its own proof of knowledge. This
replaces the in-circuit child verifier with one signature check
rather than adding signature checks to every validation step.
Its scope is a different relation and trust model. It has no
established row fit for this wrapper and is only a comparison.

**Single-stage proof.** A stand-alone proof of the registered
source relation removes the oracle-call boundary inside a proof.
It keeps the public verifier's external hash interface and
avoids a trusted service. The direct arithmetization and masking
need their own degree and extraction check. Current projections
give 56,410 bytes for the seven-query, rate-$2^{-11}$ candidate
and 42,942 bytes for a lower-rate six-query candidate. They do
not establish a 100-bit terminal coefficient. The high-rate
candidate has a dense wire LDE estimate of 1,080 GiB.
[Direct-wrapper geometry](PLONKY2_RECURSIVE_THEOREM.md).

For the existing packet, report the terminal ROM theorem and the
concrete stage games separately. The smallest change with a direct
plain-ROM recursion argument is explicit oracle records, but its
literal encoding exceeds the byte target and reveals the hidden
child transcript. Under the current trust and privacy requirements,
the direct proof is the clearest alternate architecture to cost
against the target. It still needs a revised parameter and storage
study. There is no demonstrated protocol change in this comparison
that closes concrete recursive knowledge soundness within 40,000
bytes.
