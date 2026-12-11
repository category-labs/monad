# Freeze the WHIR baseline, then target a 40 KB recursive proof

Decision record, 2026-12-04. The implementation target is a complete submission
of at most **40,000 bytes**; report KiB alongside bytes. This is slightly stricter
than 40 KiB (40,960 bytes). The first milestone is an experimental quadratic
Goldilocks construction with the documented Plonky2 assumptions. It is not a
claim of 128-bit security or a security-matched improvement over WHIR.

**Progress, 2026-12-08:** phases 0–3 have met their functional gates. The genuine
ZisK application emitted a **36,759-byte complete submission**, with a
**37,359-byte deterministic codec bound** including statement and envelope.
Independent verification and clean offline verifier recovery passed. See the
[phase 3 result](PLONKY2_RECURSION_PHASE3.md) and
[sealed baseline](PLONKY2_BASELINE_FREEZE.md). Phase 4 remains open: the
[implementation audit](PLONKY2_SECURITY_AUDIT.md) records unresolved privacy and
recursive security obligations. The earlier synthetic result remains in the
[phase 2 record](PLONKY2_RECURSION_PHASE2.md).
The size distribution is not estimated from the single rate-11 sample.

## Frozen comparison baseline

Use the implemented **public-second, q18** WHIR construction. Its modeled expected
complete size is **105,109.001 bytes (102.6455 KiB)** and its full-shape compact
serialization bound is **108,584 bytes (106.0391 KiB)**. This is the roughly
103 KiB baseline. The 104,520-byte terminal-mask proposal is not implemented and
is excluded. The older 118,760-byte private-second profile remains a control.

The public-second baseline has 2^24 rows, three witness and five fixed columns,
16-way folds, three code switches, main query counts 27/13/9/8, and 18 mask
queries over 65,536-row mask domains: one four-lane static container and three
single-lane dynamic containers, giving four physical roots and seven lanes.
It uses a 211-element private pool, a 276-element static container, and uniform
30-bit grinding in the
full-size recipe. `PUBLIC_SECOND=true` is explicit; the existing adapter
registration still selects the private-second protocol.

The [implementation record](PUBLIC_SECOND_SUMCHECK.md) contains actual smaller
proof checks: 60,315 compact bytes for ordinary selectors and 62,011 for direct
selectors. Those fixtures use 65,536 rows, eight main queries per stage, and
four-bit grinding. They validate the implementation, not the full-size security
parameters. The 108,584-byte bound is exercised by the real serializers on a
synthetic maximum-frontier shape. No full-size repaired ZisK proof has been
generated for this construction.

Freeze source, dependencies, parameter recipe, models, logs, and the size ledger
together. A Git revision alone does not capture the current working trees. The
local freeze receipt is recorded in [BASELINE_FREEZE.md](BASELINE_FREEZE.md); subsequent protocol
changes require another identifier and must preserve this snapshot. The
[conditional theorem](SMALL_WRAPPER_THEOREM.md),
[public-second argument](PUBLIC_SECOND_SUMCHECK.md), and
[retuning model](SMALL_WRAPPER_RETUNE.md) remain part of its assumptions record.

## Architecture

The implementation starts from the **same ZisK final-verifier relation** as the
WHIR baseline, using the existing [native bridge](plonky2_bridge/README.md):

```text
private ZisK FinalCompressed verifier witness
                  |
                  v
ZK Plonky2 leaf: registered extended R1CS, native Goldilocks arithmetic
                  |
                  v
ordinary Poseidon recursive verifier(s), with fixed child verifier keys
                  |
                  v
ordinary rate-1/128 Poseidon shrinking layer
                  |
                  v
ordinary terminal Keccak / PLONK-FRI proof
                  |
                  v
compact proof + application statement + registered-format envelope
```

This is an alternative ZK backend for the ZisK verifier. It does **not** verify
a WHIR proof inside Plonky2. That alternative would require circuits for the
WHIR transcript, BLAKE3, AES grinding, and its entire opening protocol, and is
outside this implementation plan. The frozen WHIR result supplies the comparison.

All source arithmetic is over native Goldilocks. ZisK's cubic extension is
represented by three base-field coordinates with `u^3 = u + 1`; Plonky2's own
proof extension is quadratic. The source width-16 Poseidon2 and the recursive
width-12 Poseidon are separate native-field computations. This design uses no
curve assumptions and no nonnative Poseidon.

Only the leaf handles the private source witness. Each later prover receives
the child proof and public verification data. Child verifier keys are circuit
constants, and every stage carries the same 68 public field words. The leaf
fixes the constant wire, leaf-flag alias, and four registered program-key words.
The verifier derives the expected public words from the registered program and
the embedded 209-byte application statement. An independently supplied expected
statement can additionally pin the application's requested claim.

## What is already implemented

The bridge has the extended-R1CS loader, ordinary constraints, all seven custom
gate families, shared source-wire targets, statement binding, ZK leaf proving,
fixed-key recursion, a shrinking layer, and a terminal layer. It also saves both
proof encodings and can replay them in a fresh process. Its default sequence is
two standard recursion layers, one rate-7 shrinking layer, and a rate-8 terminal;
rate 9 is selectable. The named experimental `size37-v1` profile uses rate 11,
seven queries, and 24 grinding bits. Standard-layer count is configurable from
one to four. Selection must depend on public circuit geometry and be pinned
before use.

The initial [validation](results/plonky2-bridge-local/validation.json) records
14 passing synthetic tests. Phase 2 expands the release suite to 24 tests and
adds complete-submission public replay and negative checks. Those synthetic
tests were followed by the genuine application run. Its six proof stages have
padded rows `524288, 8192, 8192, 4096, 4096, 4096`, using three standard layers.
Total wrapper time was 141.016 seconds and peak RSS was 22.66 GiB. The
36,759-byte submission passed independent public verification.

The separately saved [rate-9 recursive toy proof](results/plonky2-local/zk-leaf-rate9/final.json)
is **41,004 compact bytes**, with 4 public words, 4,096 terminal rows, nine
queries, 20 grinding bits, folds `[3,3]`, and 25-byte Merkle digests. Its raw
encoding is 47,864 bytes. It passed fresh-process public verification. This is
evidence that the recursive backend can approach the target, not an application
size prediction or a maximum compact-size bound.

## Complete communication accounting

The target counts one final compact proof, all application-statement bytes,
and all per-submission framing and registration identifiers. Child proofs,
private witnesses, and prover keys are not transmitted. A fixed, authenticated
verifier registration is installed separately; report its size and digest, but
do not count it once per batch. A deployment that transmits a fresh verifier
definition with each proof must add that cost and establish its authorization.

The implemented codec uses the same **209 + 60 = 269 bytes** as the WHIR
comparison for statement and envelope. Do not count both raw and compact
encodings as a submission, or omit metadata that the verifier needs.

The stock Plonky2 codec carries public field words. The submission codec omits
the 68 words, reconstructs all of them from the statement and trusted
registration, and invokes the stock verifier. This changes only serialization:
the public inputs and their transcript binding remain intact. Replay requires
canonical encodings and rejects inconsistent lengths, versions, keys, and
trailing data. Public verification needs no separate raw proof.

Holding the saved toy's circuit geometry and authentication pattern fixed gives
the following **accounting examples**, not measurements of the application:

| Encoding | Bytes |
| --- | ---: |
| Saved toy, including four public words | 41,004 |
| Replace four public words with 68 | 41,516 |
| Also add the 269-byte application envelope | 41,785 |
| Reconstruct all public words, then add the 269-byte envelope | 41,241 |

The last line is `41,004 - 32 + 269`. It leaves 1,241 bytes to remove to reach
40,000, **if** the real terminal geometry and path sharing match the toy. They
may not. The real 68-word interface can change circuit rows and FRI geometry;
authentication size also varies with transcript-derived query positions.

For the saved toy, authentication is 19,725 bytes, initial queried values 14,688,
opening claims 3,296, fold values 2,016, terminal coefficients 1,024, commitments
125, grinding witness 8, public inputs 32, and framing 90. Authentication and
query count are the main size levers. The terminal polynomial is a secondary
lever whose reduction can increase folding and authentication costs.

Derive a deterministic compact-size bound from the actual circuit and query
geometry. If studying the size distribution, measure minimum, median, and
maximum across a fixed, declared set of trials. Declare an observed
sub-40,000-byte result separately from a guaranteed sub-40,000-byte format.
Retry-until-small proofs do not satisfy the bound and must not silently change
the transcript/grinding model.

### Terminal size screen and its validation

For the toy's fixed geometry, a binary frontier calculation screens candidates
without proving them. Let `r` be the rate bits, `q` the query count, and
`F(h,q) = 2 - q + sum(min(q, 2^k), k=1..h-1)` the maximum frontier for `q`
distinct leaves in a height-`h` binary tree. With public inputs reconstructed,
the complete-size screen is

```text
B(r,q) = 4,722 + 1,866*q
       + 25 * [4*F(12+r,q) + F(9+r,q) + F(6+r,q)].
```

The fixed 4,722 bytes are 3,296 opening bytes, 125 root bytes, 1,024 terminal
coefficient bytes, 8 grinding bytes, and the 269-byte envelope. Each query adds
1,632 initial-value bytes, 224 fold-value bytes, and at most 10 framing bytes.
The six tree heights follow from degree bits 12 and folds `[3,3]`. This assumes
135 wires, 37 routed wires, six constants, two challenges, quotient factor 8,
25-byte hashes, and cap height zero. Query collisions cannot increase this
upper bound. Phase 2 validated this formula against the pinned compact codec
and the emitted synthetic terminal geometry.

| Candidate | Queries | Grinding bits | Upstream heuristic score | Conditional complete bound |
| --- | ---: | ---: | ---: | ---: |
| Rate 1/512 | 9 | 20 | 101 | 43,491 bytes |
| Rate 1/1024 | 8 | 20 | 100 | 40,650 bytes |
| **Rate 1/2048** | **7** | **24** | **101** | **37,359 bytes** |

The last candidate has 2,641 bytes of margin under the target at this geometry.
Its LDE domain is four times the rate-9 domain, and expected terminal grinding
work increases sixteenfold. Phase 3 confirmed the same terminal geometry and
complete-size bound on the genuine application. The codec bound does not
establish a security theorem or production readiness. The named terminal API supports
this candidate explicitly; the legacy rate-bits option remains limited to 8 or 9.

## Implementation phases and acceptance gates

| Phase | Work | Completion evidence |
| --- | --- | --- |
| 0. Freeze | Preserve public-second source, full recipe, small-proof evidence, size model, and assumptions. | Read-back SHA-256 manifest; expected and maximum size reproduce from the preserved model. No protocol changes. |
| 1. Complete the local recursion harness | Add an explicitly synthetic bridge mode with all 68 public words and the full leaf-to-terminal sequence. Exercise scaled valid relations containing every source gate family and shared wires. Port the existing per-component byte meter into the bridge. | Full recursive proofs from several small source sizes; serialized compact-only public replay with an independently trusted verifier digest; component totals equal the emitted length. No ZisK application claim. |
| 2. Fit the terminal proof | Add the statement-reconstructing submission codec and configurable terminal candidates. Cost the actual terminal circuit before proving. Select parameters and standard-layer count, then run shortlisted candidates serially. | Complete submission bytes, raw and compact ledgers, memory accounting, declared trial set, and a deterministic maximum. Target <=40,000 bytes including the envelope; report any unmet margin explicitly. |
| 3. Integrate the rebuilt ZisK relation | Recover the local FinalCompressed source/witness bundle, establish a distinct authorized registration for the rebuilt guest, compile/count it, and run the same chain. | Accepted source equations, exact source/key/statement binding, saved full application proof, and fresh public-only verification; compare its complete communication with the frozen WHIR bound. |
| 4. Close the proof obligations and freeze the recursive profile | Finish compiler equivalence, leaf privacy, recursive knowledge composition, and the per-stage security ledger; pin all parameters and encodings. | Reviewed assumptions and explicit remaining gaps, reproducible sources and private artifacts, and the final bound checked against the emitted proof. Production/security claims are limited to what this record establishes. |

Security review begins in phase 1 and constrains every candidate in phase 2;
phase 4 is its final integration gate, not permission to postpone it.

For phase 1, use the existing `compiler.rs` and `gadgets.rs` semantics rather
than another square-only example. Make the application words variable so that
constant folding cannot erase statement work. Existing one-stage recursion
tests remain useful controls. Check altered statement words, leaf flag,
program key, child verifier key, and proof bytes, including all 68 public
positions across the chain. Preserve public-only replay inputs separately from
the private prover artifacts.

For phase 2, start with the implemented rate-9 configuration. Search FRI fold
schedule and terminal degree, rate/query/grinding tradeoffs, then routed-wire
and quotient layout if necessary. Compute the complete ledger for each
candidate; a cheaper polynomial tail can require larger openings elsewhere.
Generate candidate circuits without proofs first, reject geometries that exceed
local memory limits, and prove only the remaining shortlist. Change one design
dimension at a time. Keep digest width, ZK placement, and stated security model
fixed unless a separately reviewed construction changes them. Increasing
grinding is a measured computation/communication tradeoff, not free security.

Phase 3 rebuilt the lost application bundle with an explicit fresh registration,
`monad-zisk-l2-rebuild-20261208-r1cs6f0e13ff0c7e`. Its source equations, public
mapping, and program/setup bindings passed validation. No equivalence to the
lost historical R1CS is claimed. Use the frozen post-overlay source tree and
profile; the workspace's historical registration is not this measured build.
The paused laptop setup was not used. Clean offline verifier rebuilding and
replay are complete; a clean repeat of full proof generation is outstanding.

## Security obligations

Compiler correctness needs both directions: each satisfying source witness
extends to a leaf assignment, and each satisfying leaf assignment projects to
a source witness. This includes every custom gate, shared wire, public mapping,
and constant. Host-side witness checks are diagnostic;
they do not replace in-circuit constraints or an authenticated verifier key.
The shipped verifier must require an authenticated registration or trusted
verifier digest. The diagnostic CLI's optional digest check is insufficient
as the deployment trust policy.

For privacy, the proposed argument is postprocessing of a ZK leaf proof. Given
only the public statement and registered key, a leaf simulator must produce
an indistinguishable proof; the later public proving algorithms can then run
on that simulated proof with fresh independent randomness. This argument
requires simulated proofs accepted by the concrete recursive verifier. Any
oracle access and programming must be modeled jointly for the downstream
prover and observer. A recursive prover consumes the previous proof, its fixed
verifier data, and the public vector. It never reads the original source witness.
The argument is conditional until the pinned implementation satisfies these
obligations. Ordinary recursion does not itself establish leaf privacy.

For soundness, a proof that a child-verifier circuit has a satisfying witness
is not by itself an extraction of the child proof. The chain needs an explicit
knowledge/extractability or suitable recursive composition argument, including
Fiat-Shamir queries and grinding at each stage. Carry the statement and fixed
child keys through that argument. Do not equate the terminal's parameter score
with the chain's security level.

The pinned configuration check caps its conjectured query/work score
`queries * rate_bits + grinding_bits` by an extension-field size estimate.
Both rate-9 and rate-11 terminals score 101; upstream's
default Poseidon caveat is approximately 95 bits. Quadratic Goldilocks and a
terminal Keccak commitment do not remove the inner Poseidon assumptions or
establish 128-bit security. Keep a separate ledger for every layer and every
model assumption. No Johnson-only or security-matched WHIR comparison is
claimed by the saved toy measurements.

## Code and preservation

Keep the application adapter, source compiler, recursion driver, and submission
format in `zkvm/wrapper/plonky2_bridge`. Keep reusable upstream-independent
size accounting and run scripts under `zkvm/wrapper/tools` as appropriate.
Modify the pinned sibling Plonky2 fork only when a reusable backend change is
needed; preserve a patch and revision with each result. The frozen Hypercat
backend is unchanged by this recursion work.

Use one proof or benchmark job at a time. Preserve compiler identities,
lockfiles, complete source snapshots (including dirty path dependencies),
commands, parameters, public registrations, verification receipts, and private
inputs/proofs in a new local private run directory with read-back hashes.
Keep witnesses and real application proofs outside Git. Existing run
directories are immutable evidence; a local copy is not an off-machine backup.

**Next step:** implement and count the [terminal-only ZK candidate](PLONKY2_FULL_PROOF_PROGRESS.md)
under a separate profile. The source check withdrew the earlier claim that
frozen paired mask rows have permutation edges; add explicit `connect` edges
in the repaired profile. The terminal packet has a full simulation in the
specified classical ROM and a port ceiling of 39,915 bytes. Numerical soundness
and concrete recursive extraction remain open; the security goal stays active.
Keep the measured 37 KB baseline sealed. Any masking, canonicality, parameter,
or circuit change receives a new registration and size measurement. Reproduce
full proving from restored inputs on a sufficiently sized host before claiming
clean recovery of the entire proving pipeline.
