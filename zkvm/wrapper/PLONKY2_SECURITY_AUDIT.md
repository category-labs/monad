# Security audit of the frozen 37 KB ZisK wrapper

**Source correction, 2026-12-08:** frozen paired masking rows use a witness
copy generator without the permutation constraint that the earlier analysis
assumed. They contribute no accumulator randomness on successful denominators.
The [corrected mixing argument](PLONKY2_JOINT_PERMUTATION.md) requires explicit
`connect` edges. The proposed [terminal-only ZK protocol](PLONKY2_FULL_TRANSCRIPT_ZK.md)
includes those edges and gives a full packet simulation in the stated classical
programmable-ROM experiment. It is unimplemented; the frozen proof is unchanged.
Recursive soundness and a justified numerical security level remain open.

2026-12-08. The [frozen baseline](PLONKY2_BASELINE_FREEZE.md) is a functioning
36,759-byte compression prototype. This audit inspected the exact sources that
produced it. It supports the circuit's algebraic translation and several
conditional reductions. It does not establish full leaf zero knowledge or a
numerical soundness bound for the recursive chain. No witness leak or accepted
false statement was demonstrated.

The decisive open privacy question is the joint distribution of permutation
openings, quotient chunks, and FRI disclosures after masking. The decisive open
soundness question is applicability of a recursive extraction theorem to the
actual verifier and shared transcript machinery. A code flag and a parameter
score do not discharge either obligation.

## Audited object and observers

Fix the fresh application registration, its source R1CS, the statement encoding,
and the authenticated terminal verifier data. For a 209-byte statement `s`, let
`P(s)` be the four registered program limbs followed by 64 little-endian `u32`
words obtained by padding `s` with 47 zero bytes. These are 68 Goldilocks elements.
The source relation requires its equations and custom gates, wire 0 equal to
one, wire 85 equal to one, and public wires 1 through 68 equal to `P(s)`.

The honest prover supplies a private source witness to the ZK-enabled leaf.
Three standard recursive proofs, a rate-1/128 proof, and a terminal rate-1/2048
proof follow. Every parent fixes its child's verifier key and carries the same
public vector. The final packet includes the statement and compact terminal
proof. Verification reconstructs that vector and uses an independently trusted
terminal verifier digest. An optional external expected statement selects the
particular transition the caller wants verified.

Privacy concerns an observer of this packet and public registration, with the
same public statement fixed in the real and simulated experiments. It does not
hide the plaintext from the L2 operator. Private logs, runtime side channels,
statement leakage, and the guest's application-level confidentiality require
their own scope. Soundness concerns an efficient adversarial prover for this
fixed registration; honest host-side witness validation cannot constrain it.

The audit source inventory has SHA-256
`d7ce67f23e8a10eec4e1ca7264026fed5e807a3808e1c7f82d4f6f32933d9c0e`.
The [freeze record](PLONKY2_BASELINE_FREEZE.md) identifies its archive, applied
overlays, source R1CS, profile, final packet, and verifier. The component audits
give exact file/line references and additional file hashes:

- [Compiler and statement binding](PLONKY2_COMPILER_BINDING_AUDIT.md).
- [Leaf zero knowledge and privacy through recursion](PLONKY2_LEAF_ZK_AUDIT.md).
- [Recursive soundness and stage parameters](PLONKY2_RECURSIVE_SOUNDNESS_AUDIT.md).

## Findings and closure conditions

| ID | Finding | What is established | What remains |
| --- | --- | --- | --- |
| C1 | Native source compiler | All seven custom families match the frozen reference algebra. Shared wires, flag, program constants, and public targets are constrained. | The result assumes the underlying gate/copy semantics. The upstream Circom/ZisK compilation and guest execution claim remain a separate trust boundary. |
| Z1 | Wire masking | Under ideal independent uniform masks, wire evaluations at independently fixed off-trace points have a witness-independent marginal distribution within the rank budget. | Fiat–Shamir points depend on prior messages. Joint transcript simulation does not follow from this fixed-point lemma. |
| Z2 | Correlated disclosures | The leaf has 3,838 ordinary mask rows and 3,840 pairs with copied values but no permutation edges. Their unit ratios do not mask the accumulators. | Add genuine paired copy constraints in a revised protocol, then prove joint simulation with quotient/FRI disclosures. Salt does not hide disclosed evaluations. |
| Z3 | Privacy after recursion | An accepting leaf simulator compatible with the downstream computation gives terminal privacy by efficient postprocessing. Outer stages need not independently be ZK for this conditional argument. | A programmable-oracle simulator must be reconciled with the concrete Poseidon equations enforced inside the recursive circuits. Merely sharing an oracle with the native prover is insufficient. |
| S1 | Recursive verifier semantics | Keys are constants and public targets are carried through every layer. The exact typed verifier includes a deliberate noncanonical query-index choice. | Prove soundness/extraction for that relaxed verifier, or constrain canonical decomposition in a new profile and remeasure. |
| S2 | Recursive composition | A same-statement, same-primitive extraction interface supports descent and an additive first-failure bound. | Instantiate this interface for every stage, including Fiat–Shamir, grinding, auxiliary inputs, and extraction overhead. Mere language soundness of each parent is insufficient. |
| S3 | Security parameters | The code's heuristic scores are 100 for the leaf/intermediate stages and 101 for the terminal. | Convert actual PLONK/opening/FRI/hash/transform bounds into concrete per-stage errors and compose them. There is no certified 100- or 128-bit chain bound. |
| I1 | Registration authorization | Public replay pins all verifier bytes to a caller-supplied digest and reconstructs all statement words. | Authenticate the registration/profile/terminal-verifier association as one deployment record. A digest supplied by the proof uploader is not authorization. |
| I2 | Malformed input handling | Two archived malformed submissions reached upstream panics and were caught and rejected by the CLI. | Replace unchecked compressed-query map indexing with fallible parsing before exposing a verification service. This is a robustness finding, not an accepted-proof forgery. |
| R1 | Proving recovery | Offline verifier rebuilding and isolated unchanged-proof replay passed. All recovery inputs are saved off the server. | Reapply the saved orchestration overlays when rebuilding the input path; two portable Python helpers retain historical R1CS pins. Repeat full proving from a clean restore. |

## Assumptions, rather than implementation facts

The compiler audit establishes an algebraic correspondence to the fresh
registered equations by inspection. Interpreting those equations as correct
Monad L2 execution also assumes the upstream ZisK verifier, its source compiler,
the registered guest, and its public-output semantics are correct. This audit
does not re-prove those upstream systems.

An information-theoretic masking argument uses ideal fresh field randomness.
Deployment substitutes the pinned OS randomness path. Commitment hiding needs
a model for the salted initial trees; commitment and public-input binding need
a model for the concrete hash functions. Poseidon appears in multiple roles,
including arithmetic gates inside recursion. Terminal commitments use truncated
Keccak, while the terminal public-input hash and child verifier still use
Poseidon. Modeling these roles as independent random oracles is an additional
assumption, not a property established by their code.

The selected FRI accounting is conjectural. No transfer of the WHIR capacity or
MCA assumptions establishes it. The upstream Poseidon estimate is approximately
95 bits, and the terminal's 25-byte digest has a generic classical collision
scale of 100 bits. These facts do not supply a chain security bound. The
Goldilocks quadratic extension likewise does not establish 128-bit security.
The [stage audit](PLONKY2_RECURSIVE_SOUNDNESS_AUDIT.md) separates these estimates
from the actual missing proximity, algebraic, and Fiat–Shamir bounds.

The analysis is classical. There is no quantum-ROM or post-quantum security
claim. The proof stack uses no discrete-log or pairing assumption. Guest
encryption and other application cryptography are outside that statement.

## Two conditional arguments we can actually state

For privacy, fix `s` and public circuit data. Let `L(s,w)` be the randomized leaf
proof for source witness `w`, and let `T_s` be the five downstream provers and
packet encoder. Suppose `S(s)` simulates `L(s,w)` with advantage at most `ε`
against distinguishers that can also run `T_s`. Require compatible acceptance
and the same primitive experiment, including any oracle state. Then
`T_s(S(s))` simulates the final packet with advantage at most `ε`, with the
downstream runtime and queries charged to the reduction. This follows by
running `T_s` on the candidate leaf proof. It does not construct `S` or justify
programming the concrete in-circuit hash. Those are Z2 and Z3.

For soundness, let `κ_i(T_i,Q_i)` bound the joint event that stage `i` accepts
but an applicable extractor fails to produce its satisfying assignment. The
extractor must preserve the statement and primitive instance and support the
next extraction with its stated auxiliary information. Project each parent
assignment to its child proof, including the permitted index decompositions.
If these projections implement the exact child verifiers, the probability of
terminal acceptance with failed descent is at most `Σ_{i=0}^5 κ_i(T_i,Q_i)`, plus any
separately accounted boundary failures. Budgets include preceding extraction
overheads. This first-failure argument uses no independence assumption. None
of these stage errors has been instantiated for the frozen chain.

The noncanonical FRI behavior admits a useful local bound. For a fixed
prequery transcript, let `s₀` bound canonical per-query acceptance. A uniform
Goldilocks challenge has a second 64-bit representation with probability
`a = (2^32−1)/(2^64−2^32+1)`. The alternative changes the Merkle index from
`j` to `j+1` modulo the domain size, before bit reversal. Relaxed acceptance is at most `s₀+a`.
For `t` fresh independent queries under a fixed good set it is at most
`(s₀+a)^t`. This explains why a rare alternative need not cap security at
32 bits. Adaptive transcript selection, FRI good sets, and grinding still need
their own bounds. It is not a measured attack probability.

## Next work and change policy

First, settle Z2: derive the joint conditional law of the current masks and
disclosures, or design the independent masks needed for a provable simulator.
The restricted wire lemma is already available, so the next proof should focus
on permutation partial products, quotient splitting, and the FRI batch.
Haböck and Al Kindi's [note on adding ZK to STARKs](https://eprint.iacr.org/2024/1037)
is a relevant theorem route; its hypotheses must be matched before applying it.

In parallel, settle S1 with the precise relaxed-verifier definition and choose
whether to prove its sampling loss or enforce canonical indices. Then connect
that result to the per-stage extraction and transform analysis. Registration
authorization and fallible proof parsing can be implemented as separate
deployment work. Full clean proving recovery is a reproducibility task, not a
substitute for any security proof.

Do not change the sealed baseline to repair an audit finding. Any source or
parameter revision gets a new identity, a new verifier registration where its
circuit changes, and an updated size bound and actual proof. This audit added
documentation and preservation tooling only. It ran no new proof, benchmark,
or protocol modification.
