# ZisK final ZK wrapper design and implementation targets

**Current direction, 2026-12-08:** the [Plonky2 recursion backend](wrapper/RECURSION_PLAN.md)
has produced and independently verified a genuine-input **36,759-byte complete
submission**, with a 37,359-byte bound. Its [baseline is frozen](wrapper/PLONKY2_BASELINE_FREEZE.md).
The [implementation security audit](wrapper/PLONKY2_SECURITY_AUDIT.md) states
the remaining ZK and recursive soundness obligations. The Hypercat/WHIR design
and measurements below are historical comparison records, not the measured
37 KB construction or a security-matched comparison.

Status: design and implementation targets, 2 December 2026. The 100-bit comparison baseline is implemented and verified; the 128-bit profile remains planned. [Phase 3 acceptance](wrapper/PHASE3_STATUS.md) records the complete measurements and their security scope.

[The compression integration](wrapper/COMPRESSION_INTEGRATION.md) implements five-column grouped commitments and a revised folding schedule. Two complete submissions measured 185.29 and 184.10 KiB and passed public-only verification, meeting the 192-KiB comparison ceiling. Mean proving time was 158.33 seconds. That stage did not meet the 128-KiB comparison objective; the planned 128-bit profile remains open.

[Compact fresh-value encoding](wrapper/COMPACT_VALUES.md) removed exactly 6,816 bytes from each paired proof. That stage measured 178.60 and 179.26 KiB, with mean proving time 158.33 seconds and an unchanged security ledger.

[Direct-selector integration](wrapper/DIRECT_SELECTORS_INTEGRATION.md) removes the five fixed-column PCS claims and evaluates them from the registered circuit. The historical direct-selector submissions are **145.27 and 145.30 KiB**, with mean proving time **157.42 seconds** and verification after loading **3.63 seconds**. The [opt-in latency-size experiment](wrapper/LATENCY_SIZE_EXPERIMENT.md) reduced this to **134.94 and 135.25 KiB**, averaging **158.20 seconds** proving.

The [fixed-storage grinding experiment](wrapper/GRINDING_MARGIN.md) produced verified **124.33 and 124.83 KiB** submissions, with **3.67 and 3.17 KiB** of headroom below the comparison target. Mean proving time was **164.01 seconds**, verification after loading **3.60 seconds**, and peak RSS **37.17 GiB**. Initial source storage remains 3 GiB. Its recorded conditional ledger coefficient is **100.4333 bits**; computational grinding credit still requires the inherited Fiat–Shamir argument. These two samples meet the size objective; they do not establish a hard size ceiling or implement the 128-bit security profile. The [AES-256 integration](wrapper/AES_GRINDING_INTEGRATION.md) is the default wrapper profile on the same 24/26-bit schedule. Two independently verified compact proofs measured **124.20 and 124.70 KiB**, with mean proving time **158.25 seconds**, grinding **0.438 seconds**, and verification after loading **3.58 seconds**. Legacy BLAKE3 registrations remain available with defaults disabled. The [conditional accounting](wrapper/AES_GRINDING_ACCOUNTING.md) includes inverse queries and key prequeries; the inherited compiler premises remain explicit.

The [integration inventory](wrapper/INVENTORY.md) pins this work to Anne's `al/zkvm-l2-on-monad` branch and its ZisK 1.3.1-alpha dependencies. It specifies the proof formats, setup artifacts, raw witness API, and outstanding guest dependencies. Phases 1–3 captured the matching L2 artifacts, compiled their complete relation, and generated independently verified wrapper proofs.

## Decision and targets

Reuse ZisK's existing circuit for verifying its final Goldilocks aggregate proof. Prove that circuit with Hypercat's `ZkHyperPlonk` and native ZK-WHIR. Keep intermediate ZisK proofs private. Publish one outer proof and the L2 transition statement.

The proof stack must use no discrete-log, pairing, or curve assumptions. Poseidon computations from the inner verifier remain native Goldilocks computations. The final wrapper replaces ZisK's compressed-final STARK; it does not verify that additional STARK or a pairing proof.

The primary engineering objective is **192 KiB for the complete 128-bit wrapper submission**, with **128 KiB as the stretch objective**. The initial acceptance ceiling is **256 KiB**. These are implementation budgets, not certified forecasts. [Phase 2](wrapper/PHASE2_STATUS.md) validated the actual verifier relation: 8,983,395 rows on a 2^24 domain. The original Phase 3 comparison submissions measured **283.0–283.7 KiB**. The opt-in fixed-storage grinding profile measures **124.33–124.83 KiB**, meeting the 128-KiB comparison objective in two samples. A conservative size ceiling, the latency target and the 128-bit main profile remain outstanding.

| Profile | Size objective | Stretch objective | Initial acceptance ceiling |
|---|---:|---:|---:|
| Main, 128-bit outer target | 192 KiB | 128 KiB | 256 KiB |
| Comparison, 100-bit outer target | 128 KiB | 96 KiB | 192 KiB |

One KiB is 1,024 bytes. These budgets include the canonical proof, its protocol header, and all 209 application bytes. They exclude the reusable verification key, deployment registration, and EVM transaction framing. The wire format must not require additional per-proof advice omitted from this accounting.

The 128-bit profile requires new challenge-field and authentication support. The 100-bit profile is closer to the existing Hypercat implementation. Neither profile silently changes its security assumptions to meet a byte budget. Each has a conditional-full-rate configuration and a separately reported Johnson/list-decoding configuration. The Johnson configuration receives its own measured frontier; this design does not promise the same byte targets under both models.

There is currently no evidence supporting a sub-64-KiB **complete ZisK ZK proof** with this construction. Achieving that size would require a new measured result, not extrapolation from an isolated PCS opening.

## Evidence and confidence

Hypercat already records a complete synthetic ZK proof of **95,616 bytes**, including **89,816 opening bytes and 5,800 outer bytes**. Its latest recorded optimized prover median is **559.647350 ms** on a Ryzen 9 7950X with boost disabled. The fixture has 2^18 rows, two copy columns, three committed witness columns, KoalaBear arithmetic, quartic challenges, BLAKE3, and approximately 100-bit conditional-full-rate soundness. It is not a ZisK verifier. [H1]

An earlier complete validation records 95,936 bytes, a 156,349,272-byte caller-owned prover workspace, and an 8,689,712-byte verifier workspace. Its security ledger reports approximately 100.109 bits of complete knowledge soundness and 122.955 bits of interactive statistical privacy. Fixed indexes consume additional memory. [H2]

Phase 3 added the complete Goldilocks/BLAKE3 proof and PCS codecs and public-only verifier-key construction. Two real L2 wrapper proofs passed canonical round-trips and separate-process verification. The historical synthetic measurements above remain useful comparisons, but do not predict the real circuit's latency.

Those emitted proofs supersede the older summary's characterization of the 90,290-byte Poseidon2 result as the only available complete-proof evidence. The 90,290-byte number itself remains a projection. Some calculator paths retain fixture-specific counts; their output must not be used as a dimension-independent model. [H3]

The current evidence separates the implemented baseline from remaining design work:

| Question | Established | Remaining dependency |
|---|---|---|
| Can we reuse a verifier frontend? | All custom gates and ordinary equations from the pinned L2 export are imported and validated. | Repeat artifact checks if Anne's guest/profile changes. |
| Does the wrapper execute end to end? | Two serialized Goldilocks ZK-HyperPlonk/ZK-WHIR proofs passed public-only verification. | Complete noninteractive security review and deployment qualification. |
| Does this layout meet 128 KiB? | Yes in two samples: 127,312 and 127,824 bytes with the opt-in grinding profile. | Establish a conservative size bound or an explicit policy for larger proofs; qualify timing and the stronger security profile. |
| Is 128 bits available by increasing queries? | No: quadratic Goldilocks challenges lose algebraic margin to degree and union bounds. | Implement and validate a larger challenge extension. |
| Does this establish the smallest possible proof? | No. | Compare complete admissible parameter/layout frontiers. |

The main size objective allows room for larger field elements, stronger authentication, and higher query counts. The stretch objective requires improvements from circuit layout and joint opening schedules. No single scaling factor converts the KoalaBear fixture into a Goldilocks estimate.

## Statement and privacy boundary

The operator sees plaintext transactions and holds the state witness. Privacy is required against observers of the published proof and public statement. This design does not hide data from the operator or its prover infrastructure.

Let F be the Goldilocks field, with p = 2^64 - 2^32 + 1. Let K be the fixed ZisK aggregate verification key. Let P be the aggregate's public vector and pi its private proof. The wrapper proves knowledge of pi and its verifier-execution witness such that:

1. ZisK's verifier accepts (K, P, pi).
2. The authenticated `is_vadcop_final_proof` flag is one, selecting a single-program leaf rather than an aggregated fold.
3. The application/program identity in P matches the authorized identity bound into the wrapper profile.
4. P encodes exactly the public application statement, with the required padding and output conventions.

The public application statement is the existing 209-byte L2 output:

| Offset | Bytes | Meaning |
|---|---:|---|
| 0 | 8 | Domain chain ID, big endian |
| 8 | 8 | Domain block number, big endian |
| 16 | 32 | Pre-state commitment |
| 48 | 32 | Post-state commitment |
| 80 | 32 | Message anchor |
| 112 | 32 | Sequencing anchor |
| 144 | 33 | Viewing public key |
| 177 | 32 | Salt commitment |

Preserve the guest's byte-to-public-word encoding. Its 209 bytes concatenate across output calls into little-endian 32-bit slots, with zero extension to 64 slots. Require equality to those values; do not truncate arbitrary field elements or reduce arbitrary 64-bit words modulo p as an encoding shortcut. Reject diagnostic guest variants unless a distinct authorized profile defines their additional public outputs. [M1, M2]

The aggregate verification key and the application identity are different objects. Hardwiring K does not alone authorize every application that the aggregate could prove. The wrapper profile binds both.

Monad must separately check the registered profile, domain, admissible height, previous accepted commitment, authorized input anchor, and registered keys. Proof acceptance does not establish these stateful checks. The current guest also leaves execution-affecting L1 context and outer gas limits outside the authenticated public binding. These require guest/protocol work coordinated with Anne; a wrapper of the current statement cannot resolve them. Preserve the 209-byte prototype ABI and follow her statement changes before deployment. [M1, M2]

The proof claim permits leakage already present in the public tuple, including its anchors. No raw state root, private inner proof, trace, witness-generator output, or masking seed may be published as auxiliary verification data. The restriction on curve assumptions applies to the proof stack; it does not change the guest's existing encryption or signature schemes.

## Architecture and reuse boundary

```text
encrypted L2 inputs and private state
                  |
          existing ZisK execution proofs
                  |
          existing recursive aggregation
                  |
            private vadcop_final
                  |
       existing FinalCompressed verifier frontend
       Goldilocks extended R1CS + C++ witness generator
                  |
           Hypercat constraint importer
                  |
         ZkHyperPlonk + native ZK-WHIR
                  |
      canonical outer proof + public transition
                  |
       Monad native verifier and hub checks
```

Intercept ProofMan setup after the `FinalCompressed` circuit is compiled and its witness library is generated, before `plonk2pil` and compressed-final STARK setup. The setup uses `--O2 --r1cs --prime goldilocks --c`. Its generated verifier fixes the const root, enables verification, and derives challenges internally. [Z1]

Reuse the generator and metadata instead of maintaining a handwritten copy of the entire ZisK verifier. Generate all artifacts from a pinned version. The existing BN254 `recursivef` bridge and final pairing proof are outside this path.

For the initial native-Poseidon configuration, select the same Goldilocks Poseidon family throughout the consumed aggregate's verifier. Matched ProofMan 1.3.1 accepts Poseidon1/2 in this frontend and rejects BLAKE3, whereas ZisK's default family is BLAKE3. Explicitly select a matching Poseidon2 proving key for the initial profile. Record the actual hash family, constants, arity, transcript framing, FRI configuration, and extension polynomial in the manifest. A configuration label alone is insufficient. [M2, Z1]

The frontend must enforce the single-program leaf constraint explicitly. `FinalCompressed` authenticates the incoming public vector but drops `is_vadcop_final_proof` from its published outputs without explicitly requiring its value to be one. Add that equality in our relation. This leaf/fold type flag is distinct from the verifier's enabled input and from the minimal marker and public count in serialization. [Z2, M2]

## Constraint compiler and witness generation

### Extended R1CS is the complete input

The importer must read ordinary equations, custom-gate declarations, and custom-gate applications. Every application has an exact template identity, parameter list, signal count, and signal ordering. Reject unknown templates and unsupported parameter combinations.

This requirement is essential for soundness. ZisK's `Poseidon2_16` custom template uses host-computed intermediate values and unconstrained assignments at its boundary. The upstream AIR supplies the missing semantics. Importing ordinary R1CS equations alone would leave the hash relation incomplete. [Z3]

For every ordinary equation A(w) B(w) = C(w), constrain the linear combinations and their product in the selected layout. Witness generation for these values does not replace constraints. Preserve constant wires, public wires, eliminated-wire metadata, and custom-gate boundary wires.

Expected custom-gate families include Poseidon permutations/compressions, cubic-extension multiplication, small FFTs, polynomial evaluation, and selectors. The actual artifact's histogram is authoritative. Each implemented lowering needs both an independent semantic evaluator and constraints enforcing the same operation.

Represent each inner cubic-extension element with three F-valued coordinates. The outer challenge extension is an independent protocol choice. Neither representation requires emulating Poseidon in a different field.

### Layout candidates

Implement a correctness-oriented lowering with at most **three committed witness columns** first. The current `ZkHyperPlonk` puts witness columns into one commitment group, and the hiding PCS limits that group to three polynomials. This is an implementation constraint, not an optimization preference. A three-column multiply/add layout is the initial target; its actual copy width can be three, unlike the width-two synthetic fixture.

Then compare two layouts using the **complete** proof ledger:

| Candidate | Construction | Main tradeoff |
|---|---|---|
| Narrow, low-degree | Expand nonlinear operations into multiplication constraints; keep copy width low. | More rows and wire occurrences, smaller gate-degree/masking costs. |
| Native S-box gates | Express seventh powers directly, with explicit state wiring and linear layers. | Fewer rows, higher sumcheck degree and potentially wider commitments. |

Layouts with more than three witness columns require new multi-group support before they can be evaluated end to end. That work includes the proof structure, transcript, claim binding, batching errors, codec, and workspaces. Do not treat a wider gate program accepted by the circuit compiler as proof that the existing ZK backend supports it. Keep this extension outside the first correctness milestone.

For width-16 Poseidon2 in the reviewed source, eight full rounds and 22 partial rounds give 150 seventh-power S-boxes. A reference expansion uses x², x³, x⁶, x⁷: four multiplications per S-box, or 600 nonlinear multiplications per permutation. This excludes linear layers, selector constraints, and copy wiring. It is a reference operation count, not a predicted row count. [Z3]

Upstream's packed Poseidon2 AIR uses 48 committed columns, 24 copy columns, and five rows per permutation. Its row count must not be carried into Hypercat's forecast. Hypercat exposes row-local gate programs and copy cycles; importing next-row AIR expressions would require additional translation. The first implementation imports the extended R1CS/custom operations instead. [Z4, H4]

Selectors contribute to the compiled gate degree. Multiple independent gate equations must remain separately enforced or correctly challenge-batched; summing them with fixed coefficients can permit cancellation. Do not infer degree seven from the S-box exponent when the actual selected equation has degree eight.

The existing C++ generator supplies original wires and custom boundaries. Its exported `getWitness` returns R1CS wire order; stock ProofMan instead calls `getWitnessTrace` for its packed PIL layout. Use the raw export with the matching `.dat` and generated library, validating the exact input length before the call. Hypercat's witness adapter supplies additional lowering intermediates. A full constraint evaluation checks the completed witness before proving in diagnostic builds. Release proofs must enforce exactly the same relation. [M2]

## Outer protocol and parameter profiles

Retain Hypercat's current native protocol for the first implementation: masked gate and MulPerm sumchecks, grouped witness commitments, private terminal values, and a mixed private-linear ZK-WHIR opening. Preserve the early mask commitment before its challenges. Its root is serialized once even when referenced by multiple transcript phases. [H5]

The profile identifies all protocol choices. No proof can select arbitrary weaker parameters or a different circuit. A profile hash covers the circuit, key identity, field definitions, hash configuration, transcript domain, encoding, WHIR schedule, and security model.

| Parameter | 100-bit comparison | 128-bit main |
|---|---|---|
| Constraint field | Goldilocks | Goldilocks |
| Challenge field | Existing quadratic extension, 16-byte elements | Proposed cubic extension, 24-byte elements |
| Outer commitment/transcript hash | Existing BLAKE3 configuration, if its full ledger passes | Proposed SHA-384-based authentication/transcript policy, with explicit bounds |
| Agreement model | Conditional full rate; Johnson comparison | Conditional full rate; Johnson comparison |
| Field/codec work | Goldilocks complete-proof codec, implemented in Phase 3 | Cubic arithmetic, compatible kernels, hash policy, and complete-proof codec |

The cubic extension is a design choice for byte efficiency, not existing Hypercat support. Select and validate an irreducible polynomial, arithmetic, challenge sampling, serialization, and all extension-dependent kernels. A quartic extension is a fallback to evaluate, with 32-byte elements and a separate size ledger. Goldilocks remains the base field in both cases.

A larger challenge field addresses the algebraic bound. More queries or grinding do not repair a challenge-field bottleneck. Likewise, extending BLAKE3's XOF output does not raise its internal collision-security ceiling. The 128-bit main profile needs authentication margin in the complete ledger; the proposed SHA-384 policy requires implementation and analysis rather than a digest-length switch.

Use an outer byte hash because this final proof is verified natively on Monad. There is no requirement to arithmetize that outer hash in another proof. This choice leaves all inner Goldilocks Poseidon constraints unchanged.

Audit hash selection beyond Merkle roots and the generic transcript type. Some Hypercat circuit/parameter identifiers currently use a concrete BLAKE3 transcript and 32-byte results. Absorb the full SHA-384 profile identity before any outer Fiat–Shamir challenge. Internal 32-byte identifiers may remain immutable registry selectors only if acceptance also binds the full authorized profile and the security analysis does not rely on their collision resistance. Otherwise upgrade them or account for their security limit. Changing the public profile hash alone is insufficient. [H6]

### Security acceptance

For each profile, compute the sum of the applicable algebraic errors for gate checking, permutation checking, batching, masking reductions, WHIR, and final checks. Account for nested terms once. Report authentication assumptions and their concrete work/query model separately as well as in the library's combined ledger.

The accepted 100-bit or 128-bit label requires the **whole outer protocol** to pass its declared ledger, including the privacy budget. The interactive statistical/HVZK guarantee and the Fiat–Shamir compilation claim remain distinct. Hypercat currently treats Fiat–Shamir heuristically; this design does not turn that into a theorem. Review transcript ordering, domain separation, salted commitments, fresh randomness, and composition for the final noninteractive deployment. [H5]

The security of the full L2 proof also depends on ZisK's inner proof chain and hash parameters. A 128-bit outer configuration does not upgrade a weaker inner configuration. Publish the chain's limiting assumption and bound before making an end-to-end security claim.

## Complete proof size accounting

### Wire format

Propose a fixed 60-byte submission header: four-byte magic, two-byte version, two-byte profile selector, 48-byte SHA-384 profile identity, and four-byte proof length. Append the 209-byte application statement and the canonical Hypercat proof body. The resulting submission overhead is 269 bytes. If the library body already serializes an equivalent version/group header, eliminate the duplicate or count both explicitly.

Every field element has one canonical encoding. Reject overlong lengths, noncanonical elements, unsupported versions, malformed frontier indices, and trailing bytes. Fixed verification material is provisioned by the registered profile, not supplied as unaccounted per-proof advice.

The proof-body ledger partitions bytes into:

1. Group commitments and format metadata.
2. Masked outer sumcheck messages and terminal values.
3. Fixed-column opening values and their authentication, if present.
4. Every ZK-WHIR commitment, masking message, code-switch message, and final polynomial.
5. Opened source values and all Merkle authentication frontiers.
6. Grinding nonces and remaining protocol data.

The private ZisK proof is witness data and contributes no direct bytes. Its verification complexity determines the outer circuit instead.

For fixed parameters, report a conservative maximum and realized minimum/median/maximum sizes. Deduplicated Merkle frontiers depend on transcript queries. An expected-size projection is not a maximum. Do not meet a byte cap by cherry-picking seeds or repeatedly discarding valid large proofs.

### Source-derived outer payload model

Let N = 2^n be the compiled row count, w the number of active copy columns, c the number of committed witness columns, and d the compiled gate degree. Let f count the ordinary fixed-gate terminal values transmitted outside the PCS. It excludes the public MulPerm index terminals already counted below.

For the current MulPerm policy, define mu = n + ceil(log2 w). Select the supported power-of-two group size ell using the implementation's policy; set b = ceil(mu/ell), g = log2 ell, and D = max(ell+2, 2d+1). Then the current shape gives:

```text
private mask coefficients M = mu(D+1) + (mu+g)(2b+2) + c
outer extension elements E = mu D + ell + 1
                          + (mu+g)(2b+1) + b + 2 + c + f
```

These expressions are shape models for the current protocol, not a replacement for querying compiled structures. The canonical fixture has E = 360 and M = 388. Its 16-byte extension elements occupy 5,760 bytes; its 40-byte outer prefix gives the measured 5,800 bytes. [H2, H6]

The following illustrations set f = 0 and use ell = 4. They exclude PCS data, commitments, and submission framing. Rows with c greater than three are algebraic scenarios for a future multi-group backend, not executable configurations of the current backend:

| n | w | c | d | M | E | Quadratic bytes | Cubic bytes |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 18 | 2 | 3 | 2 | 388 | 360 | 5,760 | 8,640 |
| 18 | 3 | 3 | 3 | 427 | 397 | 6,352 | 9,528 |
| 20 | 3 | 3 | 3 | 515 | 482 | 7,712 | 11,568 |
| 18 | 8 | 8 | 8 | 708 | 677 | 10,832 | 16,248 |
| 15 | 24 | 48 | 8 | 672 | 642 | 10,272 | 15,408 |

The final row illustrates wide-source costs; it is not a claim that Hypercat can directly consume upstream's packed AIR. Each additional fixed-gate terminal adds one extension element here and can require additional PCS work. Multi-group extensions must rederive the complete ledger, including additional roots and batching terms, before these scalar counts become a proof-size estimate.

### Why opening bytes dominate

In the measured BLAKE3 fixture, approximately 94% of the final proof is the ZK-WHIR opening. The model must therefore account for source width and authentication, not just outer sumcheck length. A query into a grouped source may disclose a value from every committed column in that group. Adding columns can increase bytes even when it reduces row count.

For each source/round, count the opened base-field values at eight bytes each, opened challenge-field values at 16 or 24 bytes each, and authentication digests at the profile's digest width. Add masking and terminal payloads from the exact protocol shape. Share paths and roots only where the actual codec and transcript permit sharing.

As a sensitivity calculation only, start from the measured 95,616-byte fixture. Scale its 89,816 opening bytes by 1.5 for wider fields/digests and by 1.3 for a stronger-query scenario; scale its 5,800 outer bytes by 1.5. The result is about 184 KB, or 180 KiB, before small application framing. This motivates a 192-KiB objective. **Neither multiplier is a derived ZisK parameter bound:** Goldilocks base values double the KoalaBear base width, the mask geometry can change, and query counts must be solved from the security ledger. This scenario is a budget rationale only.

Reaching 128 KiB at the main profile requires approximately one third fewer bytes than the 192-KiB budget. Investigate, in order:

1. Reduce committed columns and fixed-source openings through layout and verifier-known structure.
2. Batch all compatible private claims into the existing mixed opening schedule.
3. Search rates, fold arities, mask-code geometry, and terminal dimensions jointly.
4. Use canonical multiproofs with exact source-value and hash accounting.
5. Optimize grinding only within the declared latency budget.

Adding another recursive proof does not automatically improve size. It introduces another prover and a new verifier circuit whose complete proof must be smaller. Keep the initial architecture to one outer proof unless measurements justify another layer.

## Compute, memory, and Monad verification

Online work after `vadcop_final` is available consists of witness generation, gate-intermediate generation, witness commitments, masked sumchecks/MulPerm, ZK-WHIR encoding and openings, grinding, and serialization. The generated verifier performs transcript/Merkle checks, Goldilocks/cubic-extension arithmetic, constraint evaluations, low-degree checks, and public binding. Record each category separately.

The warm latency timer starts when the private aggregate and public inputs are available. It ends when the canonical submission is ready. Include C++ witness generation, data transfer, and encoding. Report setup/key loading separately. Do not compare a PCS-only timer to a complete wrapper timer.

Initial engineering targets on a pinned Ryzen 9 7950X-class AVX-512 host are a **one-second warm median** for the 100-bit comparison and **two seconds** for the 128-bit main profile. These are goals, not performance forecasts. The 560-ms synthetic Hypercat run excludes the ZisK frontend and does not establish either target. The smallest-byte configuration that misses the latency goal stays on the reported frontier; it is not silently selected as the low-latency default.

Record peak resident memory, permanent prover/verifier indexes, retained keys, exact workspaces, and transient witness buffers. Parameter search must report LDE-domain sizes and feasibility before allocating. For multiplicative Goldilocks encoding, check every domain against the field's two-adicity, including all mask and reshaped-source domains.

Use a native Monad verifier entry point that selects registered immutable parameters, checks the canonical statement/proof encoding, verifies the outer proof, and returns a Boolean result. The hub then applies its stateful acceptance checks. Cache public indexes per profile under a bounded policy; cache misses must remain correct and metered.

Hypercat's small-proof design evaluates public permutation-index terminals directly. This can require work linear in the public circuit size, plus correction work depending on permutation density. Small proof size therefore does not imply polylogarithmic verification. Keep this mechanism for the first integration, measure it explicitly, and meter its worst case. Commit/open those indexes only if the resulting byte/latency tradeoff is preferable.

A native-verifier target of **50 ms warm median** is an initial engineering objective. Report worst-case operation counts and cold-load cost as well. A native precompile removes EVM interpretation overhead; it does not remove arithmetic cost or verification memory.

Use compile-time field/hash/kernel policies and caller-owned workspaces in hot paths. Preserve optimized batching and fixed-width kernels. Keep over-aligned SIMD scratch outside coroutine frames. GPU acceleration can follow profiling; the initial design does not depend on curve kernels or a GPU implementation.

## Required implementation and validation

The [implementation phases](wrapper/PHASES.md) order these work packages,
define their exit criteria, and separate wrapper implementation from the
guest/protocol dependencies coordinated with Anne.

| Work package | Deliverable | Completion criterion |
|---|---|---|
| Exact artifact inventory | Pinned generated L2 circuit/key, public map, custom-gate histogram | Every gate and public slot accounted for |
| Relation compiler | Goldilocks extended-R1CS/custom-gate importer and witness adapter | Independent semantic checks and negative constraint cases pass |
| 100-bit integration | Existing quadratic-field ZK protocol plus Goldilocks codec | Upstream accepted proof wraps; modified proofs/public values reject |
| Optional wider layout | Multi-group witness commitments and complete protocol integration | Every group is transcript-bound; cross-group claims and security accounting are validated |
| 128-bit support | Cubic extension, authentication policy, transcript and codec | Arithmetic/differential tests and complete security ledger pass |
| Complete size optimizer | Shape-driven scalar, source, mask, and frontier ledger | Projection reconciles to emitted proofs; conservative cap separately checked |
| Monad verifier | Bounded native verifier and profile registration interface | Malformed/adversarial inputs reject with bounded work |
| End-to-end qualification | Real L2 proofs, size/latency/memory frontier, security review | Declared profile meets its acceptance ceiling and reports all unmet objectives |

The relation compiler is more than glue code. Goldilocks serialization and stronger-profile arithmetic/authentication are also substantive additions. Wide layouts require the optional multi-group work package. The existing ZK protocol should remain intact during initial integration. A Spartan frontend or lattice compressor is a later comparison, not a prerequisite.

Test valid proofs against the upstream verifier and independently evaluated imported constraints. Include mutations of every public field, program identity, leaf/fold flag, verifier-enable condition, custom-gate input/output, selector, extension multiplication, low-degree terminal claim, commitment, masked terminal, and encoding length. Check fresh randomness across repeated proofs and all transcript/profile bindings. Source-level equality of two prover/verifier implementations is insufficient if both share the same omitted constraint.

Test the canonical maximum-size calculation independently of realized multiproof collisions. Use at least 32 fresh proof samples for the size distribution after correctness is established. Timing samples use a fixed, recorded machine, core count, build flags, and frequency policy. **Never run two benchmarks simultaneously.** Use one host-level lock across all benchmark tools.

## Remaining design decisions

Phases 1–3 supply the actual constraint counts, custom gates, three-column layout, copy density, degree, source groups, mask inventory and public encoding. The accepted complete proof is the baseline for alternative layouts. Each alternative must recompute those quantities and its security ledger.

Produce a shape-driven Pareto table over complete bytes, wrapper latency, verifier work, and memory. Accept a configuration only after the selected security model passes. Do not reuse the synthetic fixture CLI's hardcoded outer-field counts for a different dimension or degree.

If the best admissible design exceeds 256 KiB at the main profile, treat the initial size premise as failed. Inspect the source-value floor, mask geometry, and public-index tradeoff before considering a different arithmetization. If it meets size but misses latency, optimize the dominant measured stage without weakening the security profile. If the Johnson profile is much larger, report that fact rather than relabeling the conditional result.

The next protocol step is Phase 4's larger challenge field and authentication policy, beginning with a small complete proof. Preserve the accepted Phase 3 fixture as a regression case. Before latency work, use the existing phase/detail timers to identify the cost of the portable Goldilocks prover; its 390–395-second calls do not approach the warm target.

## Source identities and references

ProofMan source reviewed: `27b2fc20d52d8b8899291505c27e156c7cd8ef9c`. Monad source: `3e01251d5df91144c1a8cd282bc3a53a44ed394a`. Hypercat HEAD at inspection: `75cf1cdbf640fc51c8947acfe895887140b14b47`, with unrelated working-tree changes. Historical measurements refer to the revisions stated in their artifacts, not necessarily this HEAD. No benchmark was run while writing this design.

The integration inventory resolves Anne's guest pin to ZisK `306a9c934ba4947b1d586d69b67120f8b4c41466` and its published ProofMan 1.3.1-alpha source to `8db05c95d94d40ddb08547afc6b96d36a541a869`. The earlier `27b2fc20` snapshot remains background evidence, not the selected runtime. Phase 1 records the separate L2 build manifest and generated artifacts. The Phase 2 and Phase 3 source manifests identify the compiler adapter and wrapper builds, including their local changes. [M2]

- **M1:** [Monad guest ABI and hub obligations](README.md#the-public-output).
- **M2:** [Current prover flow and wrapper inventory](wrapper/INVENTORY.md).
- **Z1:** [Matched 1.3.1 ProofMan compressed-final frontend](https://github.com/0xPolygonHermez/pil2-proofman/blob/8db05c95d94d40ddb08547afc6b96d36a541a869/setup/pil2-stark/src/proving_key/compressed_final.rs).
- **Z2:** [Matched 1.3.1 FinalCompressed template](https://github.com/0xPolygonHermez/pil2-proofman/blob/8db05c95d94d40ddb08547afc6b96d36a541a869/setup/stark-recurser/stark2circom/circuit_templates/tera/final_compressed.circom.tera).
- **Z3:** [Goldilocks Poseidon2 custom gates](https://github.com/0xPolygonHermez/pil2-proofman/blob/27b2fc20d52d8b8899291505c27e156c7cd8ef9c/setup/stark-recurser/stark2circom/circom_verifier/circuits.gl/hash/poseidon2/poseidon2.circom).
- **Z4:** [Upstream Poseidon2 packing](https://github.com/0xPolygonHermez/pil2-proofman/blob/27b2fc20d52d8b8899291505c27e156c7cd8ef9c/setup/stark-recurser/plonk2pil/setups/poseidon2/aggregation.rs).
- **H1:** [Latest complete synthetic timing and bytes](C:/Users/peter/repo/hypercat/exploration/results/2026-08-13-zk-hyperplonk-mulperm-wide-packed.md).
- **H2:** [Complete ZK validation and security ledger](C:/Users/peter/repo/hypercat/exploration/results/2026-08-13-zk-hyperplonk-closure.md).
- **H3:** [Projection and emitted-proof reconciliation](C:/Users/peter/repo/hypercat/exploration/results/2026-08-12-zk-hyperplonk-complete-proof-projection.md).
- **H4:** [Hypercat constraint interface](C:/Users/peter/repo/hypercat/hypercat/src/ml_plonk/index.rs).
- **H5:** [ZK HyperPlonk protocol and limitations](C:/Users/peter/repo/hypercat/docs/hyperplonk-zero-knowledge-plan.md).
- **H6:** [Complete ZK proof shape and codec](C:/Users/peter/repo/hypercat/hypercat/src/ml_plonk/hyper/zk_snark.rs), [MulPerm shape](C:/Users/peter/repo/hypercat/hypercat/src/ml_plonk/hyper/mulperm.rs).
