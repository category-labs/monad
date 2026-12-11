# ZisK wrapper implementation phases

**Current direction, 2026-12-08:** this document records the original Hypercat/
WHIR phases. The separate [recursion plan](RECURSION_PLAN.md) has completed its
functional phases 0–3: a genuine ZisK input produced a 36,759-byte submission.
See the [frozen baseline](PLONKY2_BASELINE_FREEZE.md) and
[security audit](PLONKY2_SECURITY_AUDIT.md) for current status. The original
128-bit profile and Monad deployment gates below remain uncompleted.

Status: implementation plan, 2026-12-01. Phase 0 is complete as a source
review. Phases 1–3 are complete; phases 4–6 have not started.

The objective is a private, native-Goldilocks wrapper for Anne's ZisK L2
guest. It consumes an uncompressed `VadcopFinal` single-program proof and
publishes a Hypercat proof plus the application statement. The proof stack
uses no curve or discrete-log assumptions. Low batch latency is the primary
performance objective.

Use the [inventory](INVENTORY.md) for exact interfaces and source pins and
the [design](../ZK_WRAPPER_DESIGN.md) for the protocol and numerical targets.
Follow Anne's `al/zkvm-l2-on-monad` branch. Coordinate changes to guest
semantics, its public statement, and L2 build profiles with her.

## Phase map

| Phase | Deliverable | Exit criterion |
|---|---|---|
| 0. Source inventory | Version pins and setup/runtime boundaries | Reviewed against Anne's actual dependency versions. Complete. |
| 1. Reproducible fixture | One real L2 proof, verifier circuit, raw witness, and census | The independently pinned upstream verifier accepts; all input/output/artifact mappings agree. |
| 2. Complete relation adapter | Extended-R1CS/custom-gate compiler and witness placement | Every operation and public binding is enforced by the compiled Hypercat relation. |
| 3. Complete baseline | Goldilocks/quadratic proof, canonical codec, and public verifier package | A separate process verifies serialized proofs using public material only; the full baseline ledger is calibrated. |
| 4. 128-bit outer profile | Larger challenge field, stronger authentication, and full accounting | The complete outer profile meets its declared 128-bit bound under the recorded model. |
| 5. Size and latency target | Measured implementation and parameter/layout frontier | Complete submission and runtime fit the selected acceptance budget without weakening the profile. |
| 6. Monad integration | Registered native verifier and Anne-aligned hub flow | Stateful acceptance and rejection work end to end for the deployment guest/profile. |

Phases 1–3 establish the first complete research wrapper. Phases 4–5
establish whether the chosen construction meets our target. Phase 6
qualifies the L2 integration for deployment; it depends on Anne's protocol
work as well as the wrapper.

## Phase 0 — Source inventory

Completed: the matched ZisK/ProofMan source, uncompressed proof format,
`FinalCompressed` setup boundary, raw `getWitness` export, and Hypercat's
current integration limits are documented in [INVENTORY.md](INVENTORY.md).

This completion does not cover generated artifacts, successful builds,
actual proofs, circuit dimensions, or performance measurements.

## Phase 1 — Capture the real fixture

The first deliverable is a reproducible artifact bundle for one execution
of Anne's current L2 guest.

Completed 2026-12-01: the real uncompressed proof verifies against independently
pinned keys, all public mappings agree, and the matching raw witness is captured.
See the [acceptance report](PHASE1_STATUS.md) and [feasibility result](FEASIBILITY.md).

1. Obtain or build her L2 ELF with an explicit configuration and artifact
   manifest. The existing official L1 build profile must not label it.
2. Obtain a matching input and expected output. Reuse an Anne-generated
   fixture, or coordinate the narrow corpus-test repairs identified in the
   inventory before generating one.
3. Select the matching Poseidon2 proving key explicitly. Record its complete
   setup metadata and independently expected setup and program keys.
4. Generate an uncompressed single-program proof and verify it against those
   expected keys. Check all 69 inner publics, the leaf flag, the 209-byte
   statement, and all 64 output slots, including padding.
5. Export the generated Goldilocks verifier, extended R1CS, `.dat`, and
   witness library using the pinned frontend. Stop the custom export path
   before `plonk2pil`; await witness-library generation.
6. Call the raw witness API and record original wire/public mappings. Count
   ordinary constraints and every custom-gate template and parameter set.

Keep the inner proof, input, raw witness, and witness-dependent metadata
in a private artifact cache. Repository fixtures may use explicitly synthetic
data. The public wrapper profile must depend on fixed circuit/setup
parameters, not on the secret witness or a digest of it.

Record source revisions, local patches, executable/compiler/helper hashes,
artifact hashes, commands, and relevant machine configuration. Check both
the intended proof family and the actual key metadata. Source-version
agreement alone is not artifact compatibility.

**Exit:** the same bundle reproduces the statement and an accepted upstream
proof, and the raw witness matches the generated circuit's wire interface.
The census reports actual counts and any unsupported operations. It makes
no claim that ordinary R1CS checking alone validates custom gates.

**Decision:** confirm that the generated relation and memory requirements
are tractable. Use the census for a preliminary three-column row, domain,
memory, and complete-byte estimate; phase 2 replaces it with compiled counts.
Record Anne's statement-authorization dependencies alongside this fixture.
If the actual backend is BLAKE3-only, resolve the Poseidon2 setup choice before
continuing this frontend path.

## Phase 2 — Compile and validate the complete relation

Completed 2026-12-01: the adapter compiles 8,983,395 rows on a 2^24 domain.
The real witness passes every compiled gate and copy equation, and targeted
invalid assignments fail. See the [acceptance report](PHASE2_STATUS.md).

Implement the adapter in `monad/zkvm/wrapper/`. The first layout uses at most
three selected committed witness columns, matching Hypercat's current
complete prover. Keep extension-field selection separate from the native
Goldilocks circuit representation.

The compiler imports ordinary equations, custom-gate definitions and
applications, constants, public wires, and copy relations. Each supported
custom gate needs exact parameter and wire semantics. Reject unsupported
operations; a successfully computed witness is not evidence that a gate is
constrained.

Produce a deterministic index and witness-placement map. The witness adapter
uses the raw Circom wires and computes additional lowering intermediates.
Bind the inner verification relation to the fixed setup root, leaf flag 1,
authorized program key, and complete public-word encoding. These checks must
hold in the proved relation, not only in the honest prover's input checks.

Validate custom operations against independent semantic evaluators. Evaluate
the full compiled relation on the real witness. Exercise incorrect gate
values, copy assignments, selectors, constants, program keys, flags, and
public slots. Enforce column and domain limits before allocating buffers.
Keep gate equations independently enforced or correctly challenge-batched;
a fixed sum of unrelated equations is not sufficient.

**Exit:** every operation in the actual census has implemented semantics
and enforced constraints. The real witness satisfies the compiled relation;
targeted invalid assignments fail. Record final row count, selected witness
columns, fixed/instance columns, active copy width, copy density, compiled
degree, and index/witness memory.

**Decision:** derive a first complete-proof estimate from this actual shape.
If three-column lowering is infeasible, report why before adding multi-group
witness support. Wider commitments are a separate protocol extension.

## Phase 3 — Produce the complete baseline

Completed 2026-12-01: two complete randomized proofs passed separate
public-only verification and rejection checks. The conditional baseline
ledger reports 100.005 soundness bits and 127.0 honest-verifier privacy bits.
Submissions are 283.0–283.7 KiB, proving takes 390–395 seconds, and verification
after loading takes 3.57–3.63 seconds. Size and latency targets remain unmet.
See the [acceptance report](PHASE3_STATUS.md) for evidence and scope.

Attach Hypercat's existing Goldilocks/quadratic, masked `ZkHyperPlonk` and
ZK-WHIR path to the imported relation. Implement the complete Goldilocks
proof codec and an owned/persisted verifier package. The verifier must load
only public circuit/index material, fixed commitments, and registered
parameters.

Calibrate parameters from the actual compiled shape and the complete
soundness/privacy ledger. The design's first comparison profile targets
100 bits for both soundness and privacy under its stated agreement and
authentication model. Existing uncalibrated example parameters
may support bring-up, but cannot satisfy this phase's security exit criterion.
Record the interactive ZK guarantee and the Fiat–Shamir assumption separately.

The acceptance path is a separate verifier process reading the canonical
submission bytes, statement, and public verifier package. It must not depend
on the prover key's private data, input, raw witness, or inner proof.
Require canonical encodings, bounded lengths, authorized profiles, and
rejection of malformed or altered proofs and statements. Check fresh masking
randomness across proofs; byte inequality is not a proof of zero knowledge.

Measure the complete submitted size and stage times. Include raw witness
generation, lowering intermediates, proving, transfers, and serialization.
Record native verifier cost, cold key loading, and peak memory. Report the
public index size and cost of its direct, potentially linear-time evaluation.
Report the
baseline against its 128-KiB objective and 192-KiB ceiling; exceeding them is
a recorded size failure, not permission to weaken the parameters.

**Exit:** actual L2 proofs serialize, verify independently, and pass the
complete calibrated baseline ledger and rejection checks. All bytes and
major compute/memory costs are accounted for. Performance misses remain
explicit inputs to phase 5.

This is the first complete research wrapper. Its application claim remains
conditional on Anne's current guest statement and unauthenticated context.

## Phase 4 — Establish the 128-bit outer profile

Implement the larger Goldilocks challenge extension and authentication
policy in Hypercat. The design proposes cubic challenges and SHA-384-based
authentication, with a quartic alternative to evaluate if cubic support is
unfavorable. Begin with a small complete-proof compatibility check covering
the extension polynomial, arithmetic, sampling, FFT/encoding and masking
kernels, and canonical encoding before integrating the large verifier.

Propagate the hash/profile choice through commitments, transcripts, internal
parameter identities, codecs, and the public registry binding. Recompute
all algebraic, batching, masking, and authentication contributions from the
complete proof. Keep conditional-full-rate and Johnson/list-decoding
configurations distinct.

**Exit:** emitted real-circuit proofs verify with the new codec and profile;
the complete outer security ledger reaches the stated target under the
declared model. Review transcript order and ZK composition separately from
arithmetic testing. Record the resulting bytes, runtime, and memory before
beginning phase 5 tuning.

Also record the security limits of the consumed ZisK proof chain. A 128-bit
outer profile does not establish 128-bit end-to-end soundness if an inner
stage is weaker, nor does it turn a heuristic Fiat–Shamir claim into a theorem.

## Phase 5 — Reach the complete size and latency target

Optimize the measured bottleneck with the relation and security profile
fixed. Compare complete bytes, warm batch latency, verifier work, and memory
for each parameter/layout candidate. Include canonical maximum-size bounds
as well as observed multiproof savings.

Start with three-column layout choices, selector/copy structure, opening
schedules, prepared indexes, witness workspace reuse, and existing optimized
kernels. Add a wider layout only if measurements justify the full multi-group
protocol and codec work. Use GPU work only where the end-to-end timing
supports it.

The design targets for the 128-bit outer profile are:

| Metric | Target |
|---|---|
| Complete submission | 192 KiB objective; 128 KiB stretch; 256 KiB initial ceiling |
| Warm wrapper latency | 2 seconds on the pinned 7950X-class host |
| Native verification | 50 ms warm median, with worst-case work and cold-load cost reported |

The submission includes the header, all 209 application bytes, and the full
proof. Adjust accounting if Anne changes the statement. The online timer
starts when the private uncompressed proof and public inputs are available
and ends when submission bytes are ready. These are engineering targets,
not measured promises.

**Exit:** a reproducible configuration meets the selected size/latency
budget and reports its memory and verifier requirements. If the smallest
admissible configuration exceeds 256 KiB, revisit the construction before
further deployment work. A profile meeting the ceiling but missing the
192-KiB objective must be reported that way. Report the conservative
Johnson configuration separately; it has no promised identical byte budget.

Never run two benchmarks simultaneously. Serialize benchmark runs across
agents and tools, including runs on different available hosts.

## Phase 6 — Integrate with Monad and qualify deployment

Deploy a bounded native verifier with immutable registered profiles and
metered public index/key access. Test the public verifier independently of
the prover process before adding it to Monad's execution path.

Follow Anne's chosen guest and L1 protocol as they land. Deployment requires
the intended L1 context and complete authorized transaction inputs to be
bound, along with domain identity, ordering, prior commitment, and registered
keys. The current guest's missing context/gas-limit authentication and the
missing proof-mode hub flow are dependencies of this phase, not changes for
the wrapper team to decide independently.

Regenerate fixtures and authorize the new program/profile identity whenever
guest semantics or statement encoding changes. Keep old and new identities
distinct. Exercise valid transitions, wrong prior state/domain/height,
unauthorized keys and input anchors, stale profiles, replays, malformed
proofs, and verification resource limits.

**Exit 6a — Native integration:** the registered verifier accepts valid
serialized proofs and rejects malformed inputs with bounded, metered work.
This gate can complete before Anne's application protocol is finalized.

**Exit 6b — Deployment qualification:** the deployment guest, outer proof,
native verifier, and hub checks agree on one authenticated transition
statement. Required integration tests, resource bounds, security review,
and the inner proof chain's security assessment are complete. Completing
the native precompile alone does not satisfy this gate.

## Ownership and parallel work

| Location | Responsibility |
|---|---|
| `monad/zkvm/wrapper/` | Artifact tooling, ZisK proof decoding, circuit/witness adapters, fixtures, and wrapper orchestration. |
| `hypercat` | Reusable field/hash policies, complete proof codecs, parameter accounting, verifier artifacts, and kernels. |
| Pinned ZisK/ProofMan | Existing execution, recursion, and verifier frontend. Keep any needed export changes small and explicit. |
| Anne's L2 work | Guest semantics, deployment statement, authenticated L1 input protocol, and hub integration decisions. |

After phase 1 fixes the shapes and interfaces, phase 2's compiler and phase
3's reusable codec/verifier-package work can proceed in parallel. Phase 4
arithmetic/hash foundations can also proceed independently, but target
parameters need the actual phase-2 circuit and phase-3 proof accounting.
Native-verifier interface planning can begin early; final registration and
hub qualification depend on the selected profile and Anne's protocol.

Performance is a constraint throughout: use predictable layouts, explicit
batching, compile-time policies, and owned workspaces from the first adapter.
Phase 5 is measured tuning, not deferred removal of hot-path abstractions.

**Historical next step at this plan's initial checkpoint:** begin Phase 3 with the validated relation and witness placement.
Connect the complete Goldilocks/quadratic prover, canonical proof codec and
public verifier material, then verify an emitted wrapper proof in a separate
process. The modeled 283.5-KiB comparison submission remains above the 192-KiB
ceiling; keep that miss explicit while completing the working proof path.
