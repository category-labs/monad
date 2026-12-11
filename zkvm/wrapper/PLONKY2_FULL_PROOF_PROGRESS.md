# Two modes for the recursive compression wrapper

2026-12-08. The user redirected work to establishing a proved foundation
before further optimization. The authoritative work order and claim status
are in [Standalone foundation v1](PLONKY2_FOUNDATION_V1.md). Its architecture
is selected; its conditional standalone theorem is assembled in F7. F2 has a complete public-coin
[affine batching and folding reduction](PLONKY2_FOUNDATION_V1_AFFINE.md),
with all finite hypotheses checked for a fixed saved example. F3 also has a
closed public-coin [algebraic extraction argument](PLONKY2_FOUNDATION_V1_ALGEBRA.md),
retaining recovered degree slack. Exact public inputs require its explicit
Poseidon collision-resistance premise. F4 has a proved
[weighted acceptance implication](PLONKY2_FOUNDATION_V1_ACCEPTANCE.md) for
fixed received words, plus a conditional adaptive work/query lemma. Its
saved thresholds are unchanged. F5 now has a
[classical-ROM extraction and accounting proof](PLONKY2_FOUNDATION_V1_FIAT_SHAMIR.md)
for one trusted well-formed registration. It establishes the frozen-word
and oracle-group interface and corrects the affine verification call caps.
F6 has a [joint ZK simulation](PLONKY2_FOUNDATION_V1_ZERO_KNOWLEDGE.md)
for one atomic packet/common failure in the classical programmable ROM.
It includes all initial openings, quotients, FRI, and failure/programming
events. The masking error is below 2^-139 for t<=15; the separate denominator
abort term is about 2^-109.79 at n=8192. This does not certify 128-bit privacy.
F7's [standalone theorem and resource budgets](PLONKY2_FOUNDATION_V1_THEOREM.md)
are assembled mathematically, but concrete implementation instantiation is
open. The [general first-layer theorem](PLONKY2_FOUNDATION_V1_GENERAL.md)
supplies parameter-uniform decoding. The [PI proof](PLONKY2_FOUNDATION_V1_PI_BINDING.md)
establishes hash-gadget semantics and exact-input reduction; it does not
establish a numerical Poseidon advantage. The
[builder proof](PLONKY2_FOUNDATION_V1_REGISTRATION.md) supplies selector,
copy-class and mask-isolation lemmas under explicit gate and caller premises.
A [concrete worked registration](PLONKY2_FOUNDATION_V1_WORKED_REGISTRATION.md)
matches the complete F7 profile, with proved projection and complete
relation-check cost. It is not the ZisK application. The fixed-profile ROM/algebra bound
is about 2^-37.13 at 2^64 total calls, plus the separate concrete Poseidon
binding term for exact inputs. No numerical PI bound or 128-bit claim is
certified. The [source correspondence](PLONKY2_FOUNDATION_V1_VERIFIER.md)
now covers both verifier APIs and the honest prover under the specified
registration and public-interface premises. The
[full-source compiler projection](PLONKY2_FOUNDATION_V1_COMPILER.md) is
proved. Actual registration/interface integration remains open: the saved
leaf uses 80 routed wires and stock blinding, incompatible with the
foundation's 37-routed-wire terminal path. Its 524,288-row measurement is
not a foundation row count. The target is one wrapper of the direct ZisK verifier;
the existing outer recursive circuit cannot substitute for it.
These results do not close application or recursive
security. Earlier notes are supporting drafts,
not closed security claims. The previous goal was cleared; this work does not
silently resume that goal.

The preserved geometry and implementation checkpoint is in the
[pause record](PLONKY2_PAUSED_CHECKPOINT_20261208.md). Its optimization-oriented
next steps are superseded by the foundation review. The shorter-fold
source-sized geometry has a 16,384-row terminal; it is unregistered and no
proof was generated for that profile. The measurements below retain earlier
experiments and must not be read as the selected final parameter set.

The user selected two security modes:
a capacity-conditional mode targeting about 40 KB, and a mode without that
capacity premise where larger proofs are acceptable. Both retain the explicitly
accepted idealization for the inner stages' shared native and in-circuit
Poseidon computations. Neither
mode introduces a curve assumption. The capacity premise, recursive-hash
idealization and ordinary external random-oracle model are separate assumptions.
[Two security modes](PLONKY2_TWO_SECURITY_MODES.md).

The affine inner FRI implementation now passes a complete synthetic six-proof
chain with three inner repetitions and 68 public words. A fresh process
rebuilt the registrations and verified all six proofs, along with the saved
Powers comparison chains. The derived-fixed terminal had 6,715 gates before
build and 8,192 padded rows. With reduced parameters it emitted a 41,937-byte
payload under a 43,187-byte ceiling. Its 56 fixed columns require a
3,670,016-byte coefficient key. The probe uses a multiplication relation and
does not establish a retuned ZisK application proof or a chain security level.
[Affine measurements and replay](PLONKY2_INNER_AFFINE_IMPLEMENTATION.md) ·
[Opening transfer](PLONKY2_INNER_AFFINE_TRANSFER.md).

The earlier opt-in three-repetition Powers profile passed a complete synthetic
six-proof chain and a fresh-process replay. Its masked terminal remains at
8,192 rows, while the later stock parents grow from 4,096 to 8,192 rows.
The reduced-parameter terminal payload is 42,312 bytes, with a 43,187-byte
ceiling; these are functional measurements, not a security-qualified application
result. The two-repetition comparison passes the same checks.
[Retune measurements and scope](PLONKY2_INNER_RETUNE_RESULTS.md).

Packing eight terminal constant assignments per row reduces that synthetic
terminal to 4,096 rows. The measured payload is 39,663 bytes, its deterministic
ceiling is 40,538 bytes, and the preinstalled coefficient key is 1,605,632 bytes.
This variant also passes fresh-process replay. Its small work and query
parameters still preclude treating it as the target security result.

The bridge's 28 tests pass from an isolated build and from a clean offline
restore using preserved sources and vendored dependencies. A separate
[capacity budget for the existing affine terminal](PLONKY2_AFFINE_CAPACITY_CANDIDATE.md)
projects a 39,147-byte envelope-inclusive ceiling at 4,096 rows and nine queries.
Its required finite list and affine exceptional-set bounds are proposals,
not established premises. It gives a path to investigate using the same
implemented terminal family in both modes.

The complete local retune checkpoint preserves both dependency trees, source
archives, scripts and proof artifacts. Clean offline restores passed the
28 bridge tests, 16 terminal tests and four six-proof replays. The frozen
36,759-byte application packet remains the baseline. The later affine probe
measures the synthetic 68-word interface. The remaining application work
includes the full source relation and a security-qualified parameter set.

The terminal backend passes 16 tests across powers/affine batching and
Merkle/derived fixed columns. The derived variants emitted 21,216-byte powers
and 39,601-byte affine toy packets; separate processes verified both, along with
the older saved packets. These reduced parameters test the protocol and codec;
they are not application-size or security results. The frozen 36,759-byte
application packet remains a separate baseline. A complete, retuned application
proof has not been emitted.
[Implementation and replay](PLONKY2_TERMINAL_IMPLEMENTATION.md).

For the compact candidate, deriving fixed columns from authenticated verifier
data projects to 37,042 bytes at eight queries or 40,910 bytes at nine queries,
including the modeled application envelope. The 8,192-row verifier needs
2,818,048 bytes of preinstalled coefficients. These figures exclude per-proof
delivery of that key. Derived-column encoding is implemented for the existing
powers and affine variants. The independent-coefficient estimates do not
describe the implemented profile. Current implementation and parameter work
use the existing affine family; its finite capacity bounds remain to be
justified.
[Fixed-column plan](PLONKY2_FIXED_COLUMN_PLAN.md).

Without a capacity premise, the affine screen now gives 52,453 and 56,446-byte
packet ceilings at 4,096 and 8,192 rows. These include the application envelope
and use preinstalled fixed columns, rate bits 11 and 13 queries. At 32 work bits
their terminal coefficient sums have exponents 100.688 and 100.109, before
adaptive budgets, hash/binding losses and recursion. These are validated
parameter and byte calculations, not emitted application proofs. The dense
wire arrays alone occupy 8.4375 and 16.875 GiB, respectively.
[Exact finite-bound screen](results/plonky2-affine-derived-low-rate.json).

## Correction to the frozen masking analysis

The frozen builder uses `generate_copy` for paired mask rows. That method
assigns equal witness values without adding a permutation constraint. Only
`connect` adds the edges used by the sigma forest. Consequently these mask
positions have identity sigma labels and unit permutation ratios on successful
denominators. They add no accumulator randomness.

Our earlier claim that the frozen pairs satisfy the permutation mixing lemma
was incorrect. The [component argument](PLONKY2_JOINT_PERMUTATION.md) now
explicitly assumes repaired pairs. The [source check](PLONKY2_TERMINAL_GEOMETRY.md)
records the exact functions and pinned source hash. The frozen source and proof
remain unchanged. No registered packet distinguisher or witness-recovery
experiment was implemented.

## Revised privacy boundary

Apply the masking protocol to the final Keccak-based proof. Its witness is a
child proof and a satisfying trace of the registered concrete child verifier. The simulator
receives only the terminal public statement and registration. It need not
produce any child proof or change the Poseidon equations inside the circuit.

This avoids the missing implication from a programmable-oracle leaf simulator
to a satisfying witness for a concrete recursive verifier. Earlier stages may
retain their frozen behavior; the privacy claim concerns only the final packet.

The proposed terminal proof uses:

- 32 ordinary random rows and 240 adjacent pairs. In each routed column, each
  pair gets equal random values and an explicit permutation constraint. The
  new targets have no copy edges to other rows.
- One quadratic permutation challenge pair, represented by ten base-field
  accumulator columns. The routed chunks have sizes `8,8,7,7,7`.
- Two quotient combinations and nine overlapping chunks per quotient. The
  overlap masks have nine independent coefficients at each boundary.
- One uniform quadratic-extension polynomial under the quotient commitment.
  The initial FRI batch uses distinct powers of the batching challenge for
  that mask, the raw words, and their DEEP divided differences.
- A fresh 256-bit proof nonce and injective role, position, and round encodings
  for the external hash. Three private initial trees use four field salts per
  leaf. FRI fold trees need no salt because their input polynomial is uniform.
- Uniform rejection sampling for the DEEP point outside the trace and LDE
  domains, separate work/query roles, and explicit bounded-search failure.

The [full transcript proof](PLONKY2_FULL_TRANSCRIPT_ZK.md) specifies the
simulator, chronology, oracle programming and observer. For one atomically
published proof attempt, its advantage bound is

\[
 37n/q^2+2^{-139}+Q_{\rm pre}/2^{256}+Q_{\rm post}/q^4,
 \qquad q=2^{64}-2^{32}+1.
\]

The algebraic part is below `2^-109` at both terminal sizes. This is a privacy
bound, not a soundness level. It includes witness-dependent denominator failure
without conditioning the global challenge distribution on success. The
observer sees no private prover oracle traffic. Multiple requests require
the stated sum of losses and nonce-collision accounting. Concrete Keccak is an
instantiation of the model, not an ideal oracle proved by this analysis.

## Geometry of the seven-query powers baseline

The exact frozen verifier includes `NoopGate`, four selector groups, six
constant columns and no lookup tables. Appending the 512 masking rows after
public-input hashing and constant placement preserves those gate families.
Explicit pair constraints add edges without rows. The terminal's existing
pre-padding count is at most 4,096, so the repaired count is at most 4,608 and
padding gives at most 8,192. This argument retains the concrete child verifier
and its public-input hash. Changes to that circuit need separate accounting.

| Terminal rows | Fold arity bits | Complete packet ceiling | Margin below 40,000 B |
| ---: | --- | ---: | ---: |
| 4,096 | `[3,3]` | 38,249 B | 1,751 B |
| 8,192 | `[4,3]` | 39,845 B | 155 B |

The widths are `[43,139,14,24]`, including salts. There are 208 extension
openings. The complete ledger includes the application envelope, statement and
new nonce. The compact codec reconstructs the omitted first-fold value from
the revised batch and shares Merkle frontiers. It derives query positions and
frontier lengths instead of transmitting 70 framing bytes. No new cap is
needed. The Rust and Python ceilings agree. Application bridge integration
and verification of a complete application packet are pending.

The [geometry inspector](tools/inspect_terminal_geometry.py) decodes the pinned
public verifier and checks its report. The [cost model](tools/plonky2_terminal_zk_cost.py)
reproduces all six frozen stage ledgers before projecting the changes. The
[algebra check](tools/check_terminal_zk_algebra.py) verifies 32 quotient
reconstructions and the full rank-72 overlap kernel at one quadratic and seven
base points. These are exact small-field identities and accounting checks,
not security proofs. Separate backend tests now verify repaired sigma pairs,
quotient identities, native and encoded proofs, and rejection of altered data.

## Soundness work that remains

The [opening analysis](PLONKY2_MASKED_OPENING_SOUNDNESS.md) provides a
public-coin oracle argument for arbitrary malicious masks, joint decoding of
the claims, permutation and quotient identities, and weighted FRI paths. Its
stock-inner variant allows degree at most `n` where the divided-difference
test alone does not establish strict degree below `n`. That degree slack can
be charged in the root bounds; it is not by itself a demonstrated soundness bug.

The rate/query/work heuristic is not the resulting numerical theorem. With
seven queries, rate `2^-11`, and 24 work bits, the limiting Johnson query term
has only about 62.5 bits per fresh nonce trial, before the other losses. The
finite bounds are weaker. This is a limitation of the available bound, not an
attack of that cost. Multiplying by a work factor does not shrink the earlier
algebraic, batching or folding errors.

The [affine-combiner analysis](PLONKY2_AFFINE_TERMINAL_ARGUMENT.md) supplies
finite bounds for a different batching and folding protocol. That protocol
is now implemented in the external terminal backend. Its exact coefficient
counts can exceed the trace size; its FFT domains retain the registered powers
of two. Its overlap masks cover up to 15 queries. The parameter screen gives
larger packets at moderate storage and work budgets. It accounts for terminal
coefficients before adaptive budgets, hash losses and recursive stages.

The capacity mode needs explicit finite list and exception bounds for its
actual generator. A bare capacity slogan is insufficient: some near-rate
claims and illustrative small list caps fail elementary necessary conditions.
The [two-mode note](PLONKY2_TWO_SECURITY_MODES.md) records the withdrawn
illustrations and the remaining finite assumptions. Independent coefficients
remove one powers-generator obstruction but do not prove a capacity theorem.

The [conditional chain theorem](PLONKY2_CONDITIONAL_RECURSIVE_SECURITY.md)
uses the accepted recursive-hash assumption through explicit cap-awareness
and challenge-avoidance interfaces. It then derives extraction stage by stage.
The sum of the tabulated frozen inner coefficients is about `2^-55.27`, before
quotient-combination terms, adaptive budgets and hash/binding losses. This is a limitation of the current bound,
not a demonstrated attack cost. Changing the terminal proof alone leaves
that bottleneck intact. Both modes need a bottom-up inner retune.

| Obligation | Current status |
| --- | --- |
| Full final-packet ZK | Proved for the specified revised protocol and classical programmable-ROM experiment; internally reviewed. |
| Compact mode near 40 KB | 37,042/40,910 B projections with eight/nine queries and preinstalled fixed columns. Finite capacity bounds and application registration remain open. |
| Implemented repaired proof | Both batching modes work with Merkle or derived fixed columns; four saved variants verify in fresh processes. Full application port pending. |
| Single-stage opening soundness | ROM ledger and affine finite-bound argument written; profile selection and adaptive budgets remain explicit. |
| Conditional recursive knowledge soundness | Composition theorem written under the accepted concrete-hash interfaces. The tabulated inner coefficient sum is about 55.27 bits before quotient terms, budgets and hash/binding losses. |
| End-to-end security goal | Active, not achieved. |

## Next iteration

Keep the 37 KB baseline sealed and preserve the separate terminal implementations.
Measure the inner retune from the leaf upward. The third base-field PLONK
repetition adds 18 columns and 19 extension openings per child at unchanged
geometry; the resulting parent row counts must be measured. The affine inner
verifier additionally needs explicit non-power-of-two degree schedules.
[Inner retune plan](PLONKY2_INNER_RETUNE_PLAN.md).

The independent-combiner implementation worker was stopped by automatic review
with a possible-cybersecurity-risk flag and no more specific reason. It created
no implementation file, and that action was not retried or reassigned. The
separate [mathematical contract](PLONKY2_INDEPENDENT_TERMINAL_ARGUMENT.md) remains
a proposal. Continue with the existing affine protocol and shared inner retune;
do not describe the independent compact candidate as implemented.

Register the two modes separately and give each a complete algebraic, proximity,
hash and adaptive-budget ledger. Use the registered row counts for final packet
claims. Preserve source, dependencies, proof evidence and replay scripts locally
with read-back checksums. A successful verification does not close the remaining
security obligations.
