# Anne's ZisK flow and the wrapper boundary

Source inventory, 2026-12-01. Integration base: Anne's
`al/zkvm-l2-on-monad`, commit `3e01251d5df91144c1a8cd282bc3a53a44ed394a`.
Wrapper development follows that branch on `rindal/zisk-wapper`.

This is the source-inventory snapshot. Subsequent
[Phase 1 capture](PHASE1_STATUS.md) and [Phase 2 validation](PHASE2_STATUS.md)
provide the actual proof, circuit, raw witness and compiled relation.
The [Phase 3 acceptance](PHASE3_STATUS.md) records the complete wrapper
proofs and their separate public-only verification. The source-flow
description below remains the initial inventory, before those captures.

**The wrapper should consume an uncompressed, single-program `VadcopFinal`
proof.** Reuse ProofMan's Goldilocks `FinalCompressed` verifier circuit and
raw witness generator, then prove that circuit with Hypercat. This replaces
ProofMan's compressed-final STARK continuation.

Anne's checked-in ZisK workflow currently ends at guest execution and output
checking. It does not contain a ZisK proving driver or a generated L2 proof.
The upstream interfaces below establish where we can connect; they do not
establish that this end-to-end integration has run.

## Source versions and artifact status

| Component | Pin | Evidence |
|---|---|---|
| Monad guest | `3e01251d5df91144c1a8cd282bc3a53a44ed394a` | Current branch and fetched Anne branch agree. |
| ZisK / ziskos | `v1.3.1-alpha`, `306a9c934ba4947b1d586d69b67120f8b4c41466` | [Guest Cargo.toml](../zisk/Cargo.toml), [Cargo.lock](../zisk/Cargo.lock). |
| ProofMan runtime | Published `proofman` crate `1.3.1-alpha`; VCS `8db05c95d94d40ddb08547afc6b96d36a541a869` | Downloaded crate's `.cargo_vcs_info.json`; crate SHA-256 matches ZisK's lockfile. |
| ProofMan setup/frontend | Published `pil2-stark-setup` crate `1.3.1-alpha`; VCS `8db05c95d94d40ddb08547afc6b96d36a541a869` | Archive checksum matches ZisK's lockfile; its VCS metadata names `setup/pil2-stark`. Revision-matched templates, R1CS reader, and C++ helpers were inspected. |
| Hypercat | `75cf1cdbf640fc51c8947acfe895887140b14b47` plus existing local changes | `rindal/zisk-wapper`; local changes were preserved. A reproducible build must identify those changes too. |

The runtime crate SHA-256 is
`20b5b1efeaeae3c40499d89ff43198e7e4c6dab1af821b74d4a022ce431b5108`.
The setup crate SHA-256 is
`9ae638a53a6e70019011a3cbb826a9e77791afb3c91f848e22ae023808e65cc5`.
This identifies reviewed source, not an installed prover, compiler, generated
library, or proving key. The earlier design review used ProofMan
`27b2fc20d52d8b8899291505c27e156c7cd8ef9c`; its newer behavior must not be
assumed for Anne's version.

No generated L2 ELF, `.build.json`, `.witness`, proof, `.r1cs`, `.wtns`,
or proving-key metadata was found under this checkout's `zkvm` directory.
`cargo-zisk`, `ziskemu`, and `circom` were not found on the inspected Windows
PATH. Remote build machines were not inspected.

## What Anne's branch implements

| Stage | Current entrypoint | Input and output |
|---|---|---|
| Witness generation | [corpus_gen_main.cpp](../test/corpus/corpus_gen_main.cpp), [corpus_builder.cpp](../test/corpus/corpus_builder.cpp) | Synthetic corpus configuration to domain witnesses and expected-output manifests. |
| Guest build | [Cargo.toml](../zisk/Cargo.toml), [build.rs](../zisk/build.rs), [guest CMakeLists.txt](../guest/CMakeLists.txt) | Deployment defines and shared C++ guest to `target/elf/riscv64ima-zisk-zkvm-elf/release/monad-zkvm-zisk`. |
| Guest entry | [main.rs](../zisk/src/main.rs), [execute_witness.cpp](../guest/execute_witness.cpp) | Rust entry calls `monad_zkvm_execute_witness`; C++ consumes the witness and emits public values. |
| Execution check | [bench.py](../test/corpus/bench.py) | Framed witness and ELF to `ziskemu` output; checks selected expected bytes before reporting cost. |
| ZisK proving | Upstream `cargo-zisk prove` | Available in the pinned dependency; not wired into this repository's harness. |
| Wrapper and L1 verification | Proposed here | No wrapper implementation or proof-verifying hub is present in this branch. |

The README explicitly distinguishes its emulator measurements from proving
at [the end of the ZisK results](../README.md#sp1).
`bench.py` checks L2 bytes `[8:144]`: height, commitments, and anchors.
It does not check chain ID, viewing key, salt commitment, or zero padding.
Its warning that emulator exit status alone does not establish success also
applies to fixture capture.

The existing `build-official.sh` profile is **L1-only**.
`MONAD_ZKVM_OFFICIAL_PROFILE=ON` together with `MONAD_ZKVM_L2=ON` is a
configure-time error in `guest/CMakeLists.txt:128` and is rejected by the
build audit. Obtain or agree an L2 artifact manifest with Anne; do not label
a direct L2 build as covered by that official profile.

### Guest inputs

The current [ExecutionWitnessL2](../../category/execution/ethereum/rlp/execution_witness.hpp)
has six fields:

1. Domain body: RLP-encoded L1 header, ciphertext list, outer-gas-limit list,
   and previous domain block number.
2. Partial trie nodes in the node-blob encoding.
3. Contract bytecodes.
4. Positional L1 block hashes used by `BLOCKHASH`.
5. Decryption scalar, 32 bytes.
6. Salt secret, 32 bytes.

The [parser](../../category/execution/ethereum/rlp/execution_witness.cpp)
enforces the secret lengths and rejects extra fields. Some README passages
still describe the older witness shape and ancestor-header checks. Use the
current parser and executor as the input contract.

For ZisK file input, frame this payload once:

```text
little_endian_u64(payload_bytes) || payload || zero_padding_to_multiple_of_8
```

The pinned CLI's file-input path reads an already-framed stream. In the SDK,
`ZiskStdin::from_bytes(payload)` adds framing; `ZiskStdin::from_file(path)`
reads the framing already present. Do not frame twice.
See [SDK stdin](https://github.com/0xPolygonHermez/zisk/blob/306a9c934ba4947b1d586d69b67120f8b4c41466/sdk/src/stdin.rs#L16)
and [file input and write_slice](https://github.com/0xPolygonHermez/zisk/blob/306a9c934ba4947b1d586d69b67120f8b4c41466/common/src/io/stdin/zisk_stdin.rs#L41).

### Guest outputs and their field encoding

The current guest emits one 209-byte application statement `S`:

| Offset | Bytes | Value |
|---:|---:|---|
| 0 | 8 | Domain chain ID, big endian |
| 8 | 8 | L1/domain block number, big endian |
| 16 | 32 | Pre-state commitment |
| 48 | 32 | Post-state commitment |
| 80 | 32 | Message anchor |
| 112 | 32 | Sequencing anchor |
| 144 | 33 | Compressed viewing public key |
| 177 | 32 | Salt commitment |

The pinned [write_output implementation](https://github.com/0xPolygonHermez/zisk/blob/306a9c934ba4947b1d586d69b67120f8b4c41466/ziskos/entrypoint/src/zisklib/lib/zkvm_io.rs#L90)
concatenates calls into little-endian **32-bit** slots. The 33-byte key does
not introduce a gap before the salt commitment.

Define `B = S || 47 zero bytes`. The wrapper verifier constructs the 64
Goldilocks public values as

```text
u[j] = B[4j] + 2^8 B[4j+1] + 2^16 B[4j+2] + 2^24 B[4j+3],  0 <= j < 64.
```

Slot 52 contains the final salt-commitment byte and three zero bytes.
Slots 53 through 63 are zero. These small integers have a unique embedding
in Goldilocks. Require equality to all 64 values, rather than truncating
arbitrary field elements to their low 32 bits. Confirm the unused-slot
convention against the first real ELF/output/proof fixture.

## The upstream proving boundary

The pinned [CLI prove command](https://github.com/0xPolygonHermez/zisk/blob/306a9c934ba4947b1d586d69b67120f8b4c41466/cli/src/commands/user/embedded/prove.rs#L119)
selects `ProofKind::VadcopFinal` by default. `--minimal` requests an additional
compressed STARK; `--plonk` requests the pairing-based path.

For our first fixture, the intended command is:

```sh
cargo-zisk prove \
  --elf <anne-l2-elf> \
  --inputs <framed-input.bin> \
  --proving-key <matching-poseidon2-provingKey> \
  --output <private-fixture.proof> \
  --verify-proof
```

This command was verified against source, not executed. Keep the generated
inner proof private. Its verification must additionally use independently
pinned setup and program keys; the CLI's self-verification does not register
either key as authorized for our application.

**Choose the key explicitly.** ZisK's
[default hash family is BLAKE3](https://github.com/0xPolygonHermez/zisk/blob/306a9c934ba4947b1d586d69b67120f8b4c41466/common/src/hash_mode.rs#L13).
The selected key's `pilout.globalInfo.json` determines the actual family.
The matched 1.3.1 [compressed-final generator](https://github.com/0xPolygonHermez/pil2-proofman/blob/8db05c95d94d40ddb08547afc6b96d36a541a869/setup/pil2-stark/src/proving_key/compressed_final.rs#L55)
accepts Poseidon1/2 and rejects BLAKE3. Reusing that generator unchanged
therefore requires a matching Poseidon key; Poseidon2 is our proposed initial
profile. This concerns the proof backend and is separate from the guest's
application hash choice. Anne's branch does not pin an actual prover key.

### Normalize the proof before witness generation

There are three different representations; do not infer one from another's
filename:

| Representation | Layout or API |
|---|---|
| CLI `--output` file | Bincode `Proof`, written by `Proof::save`. Load using the pinned `Proof::load`. |
| ZisK `get_proof_u64()` | `[minimal, n_publics, publics..., proof..., setup_vk(4), hash_tag]`. `get_proof_bytes()` encodes these words little endian. |
| ProofMan `VadcopFinalProof` | Separate public and proof vectors. `proof_with_publics()` gives `[n_publics, publics..., proof...]`. |

The [ZisK conversion APIs](https://github.com/0xPolygonHermez/zisk/blob/306a9c934ba4947b1d586d69b67120f8b4c41466/common/src/proof.rs#L1127)
include `get_vadcop_final_proof()`. Use that typed conversion, then check
the pinned family, stage, exact sizes, and canonical elements. A
`ProofKind::VadcopFinal` can also represent a folded aggregate, so stage
selection alone does not establish a single-program proof.

For our first profile, the authenticated inner public vector is:

```text
P = [1, program_vk[0..4], u[0..64]]       # 69 Goldilocks elements
```

The first value is `is_vadcop_final_proof`: **1 denotes a single-program
leaf; 0 denotes an aggregated fold**. It is not an acceptance bit. See the
[pinned verifier definitions](https://github.com/0xPolygonHermez/zisk/blob/306a9c934ba4947b1d586d69b67120f8b4c41466/verifier/src/verifier.rs#L35).
The leaf already aggregates that guest execution's internal proof work;
it is not merely a base machine proof.

The witness generator receives `P || STARK_proof_words`: remove only the
count from the ProofMan representation. Do not feed it the bincode file,
ZisK's minimal marker, trailing setup key, or hash tag.

## The setup boundary and reusable witness API

Start from an actual uncompressed Poseidon2 proving setup. Its required
metadata is:

```text
<build>/provingKey/pilout.globalInfo.json
<build>/provingKey/<name>/vadcop_final/vadcop_final.verkey.json
<build>/provingKey/<name>/vadcop_final/vadcop_final.starkinfo.json
<build>/provingKey/<name>/vadcop_final/vadcop_final.verifierinfo.json
```

The [standalone setup command](https://github.com/0xPolygonHermez/pil2-proofman/blob/8db05c95d94d40ddb08547afc6b96d36a541a869/setup/pil2-stark/src/commands/setup_compressed_final.rs#L20)
already reads these inputs. It generates the native Goldilocks verifier,
embedding the STARK constant root and deriving challenges internally.
It compiles with `--O2 --r1cs --prime goldilocks --c --verbose`.

Capture these artifacts after compilation and witness-library generation:

| Artifact | Purpose |
|---|---|
| `circom/vadcop_final_stark.verifier.circom` | Generated verifier with fixed setup root. |
| `circom/vadcop_final_compressed.circom` | `FinalCompressed` interface and public wiring. |
| `build/vadcop_final_compressed.r1cs` | Ordinary constraints plus custom-gate definitions and applications. |
| `build/vadcop_final_compressed_cpp/*.cpp`, `*.dat` | Compiler-generated witness source and circuit data. |
| `provingKey/<name>/vadcop_final_compressed/vadcop_final_compressed.{cpp,dat,so}` | Persisted witness source/data/library on Linux; `.dylib` on macOS. |
| Compiler, helper and library hashes | Reproduce the exact wire map and witness generator. |

The `.r1cs` remains under `build/`; it is not necessarily included in a
distributed proving key. The stock setup then calls `plonk2pil` and builds
another STARK. Our setup adapter should stop before that call and await the
asynchronous witness-library build. The stock standalone command runs the
whole stage; no frontend-only CLI option was identified.

The existing [C++ helper exports](https://github.com/0xPolygonHermez/pil2-proofman/blob/8db05c95d94d40ddb08547afc6b96d36a541a869/setup/circom/main.cpp#L321)
provide the runtime interface:

```cpp
uint64_t getSizeWitness();
void *initCircuit(char *datFile);
int64_t getWitness(uint64_t *proof, void *circuit,
                   void *witness, uint64_t nMutexes);
void freeCircuit(void *circuit);
```

`getWitness` returns the raw Circom witness in R1CS wire order. Allocate
`getSizeWitness()` 64-bit elements and check its return code. The function
has no input-length argument: the adapter must check the exact input count
before the call. Keep `.r1cs`, `.dat`, generated code, compiler, and helper
versions together. Witness generation itself does not validate our imported
constraint semantics.

Stock ProofMan instead calls `getWitnessTrace`, which returns a packed PIL
trace. We do not need that layout or its `.exec` map. Neither path normally
emits a `.wtns` file. The raw API currently allocates its own calculation
context per call; measure this cost before designing a reusable workspace.

### What the imported relation must enforce

The [FinalCompressed template](https://github.com/0xPolygonHermez/pil2-proofman/blob/8db05c95d94d40ddb08547afc6b96d36a541a869/setup/stark-recurser/stark2circom/circuit_templates/tera/final_compressed.circom.tera#L6)
authenticates all 69 inner publics and exposes 68 outputs by removing the
leading flag. It contains no explicit equality requiring that flag to be 1.
Our importer must add that equality and bind the remaining outputs to the
authorized program key and the 64 values computed from `S`.

The STARK constant root and guest program key are different objects.
The generated verifier fixes the former. Our registered wrapper profile
must also fix or authorize the latter. Host-side checks alone cannot replace
these constraints in the outer relation.

Import R1CS sections 4 and 5 as well as ordinary equations. The upstream
[reader](https://github.com/0xPolygonHermez/pil2-proofman/blob/8db05c95d94d40ddb08547afc6b96d36a541a869/setup/stark-recurser/plonk2pil/r1cs/types.rs#L236)
handles custom-gate definitions and applications. The supported Poseidon2
registry includes `Poseidon2_16`, `CustPoseidon2_16`, `TreeSelector4`, `CMul`,
`FFT4`, `EvPol4`, and `SelectValueArity4`. That is a registry, not the
histogram of our yet-unavailable circuit. Reject every unsupported template,
parameter combination, or signal layout.

## Hypercat's side of the boundary

The intended flow is:

```text
Anne's ELF + framed domain witness
  -> ZisK execution proofs and recursive reduction
  -> private, uncompressed VadcopFinal leaf
  -> FinalCompressed raw witness + imported verifier constraints
  -> Hypercat ZkHyperPlonk + ZK-WHIR
  -> public outer proof + 209-byte statement
  -> Monad verifier and domain-state checks
```

The new circuit adapter produces a checked `MlPlonkConstraintSystem`, compiles
it with `MlPlonkCircuit::compile`, and records a deterministic mapping from
R1CS wire IDs to witness cells. Per proof, the witness adapter fills those
cells and any lowering intermediates. The native verifier derives the public
instance columns from the statement and the registered profile.

Hypercat's current interfaces and limits are:

| Component | Available | Required here |
|---|---|---|
| Constraint compiler | Row-local monomials, fixed selectors, witness copy cycles | Extended-R1CS and custom-gate lowering; no ZisK importer exists. |
| Complete native proof | `ZkHyperPlonk::preprocess/prove/verify`; Goldilocks/quadratic/BLAKE3 round-trip example | Actual verifier layout and calibrated complete parameters. |
| Witness layout | Column-major field buffers, power-of-two row count | Initially at most three selected committed witness columns; current complete prover commits them in one group. |
| Public instances | Verifier-known, uncommitted columns | Bind all output words and the authorized program identity. |
| Serialization | Complete canonical codec specialized to KoalaBear/Poseidon2 | Goldilocks complete-proof codec. |
| Verifier material | Key borrows circuit, copy index, and fixed commitments from prover key | Owned/persisted verifier artifact or an equivalent deployment interface. |
| Stronger outer profile | Existing Goldilocks quadratic challenges | Larger extension and hash/profile work from the design; not needed for the first relation census. |

Source entrypoints in the sibling Hypercat checkout:
`hypercat/src/ml_plonk/index.rs:66,278`,
`hypercat/src/ml_plonk/hyper/zk_snark.rs:953,1007,1231,2206`,
`hypercat/src/pcs/whir/zk/pcs.rs:247`.
The existing Goldilocks round-trip example uses uncalibrated parameters.
Its presence establishes an API path, not production security or latency.

## Dependencies to coordinate with Anne

The current guest is a research integration target. Its public statement
does not yet authenticate every witness input that affects execution:

- Supplied L1 header/context and `BLOCKHASH` values remain unauthenticated.
  [DECISIONS.md](../DECISIONS.md#what-authorises-the-l1-inputs-the-prover-supplies)
  explicitly records that work.
- Outer gas limits affect transaction admission in
  [domain_body.cpp](../guest/domain_body.cpp), but the
  [sequencing anchor](../../category/execution/ethereum/sequencing_anchor.cpp)
  currently hashes ciphertexts without those limits.
- The L1 mechanism establishing the complete authorized input list and the
  proof-verifying hub remain open integration work in Anne's decisions.

A wrapper proves the relation the guest implements. It cannot authenticate
inputs that the proved public statement does not bind. Preserve Anne's
current 209-byte ABI for the prototype, record this limitation, and follow
her guest/statement changes when they land. Any deployed profile must then
authorize the corresponding new program key and statement version.

There is also a source-level fixture blocker: L2 cases in
`test/corpus/test_corpus_builder.cpp:225,294,347,406,416` refer to the removed
`ExecutionWitnessL2.base` member. This was found by inspection; no compile
failure was reproduced. Coordinate a focused repair or use an existing
Anne-generated fixture before relying on those tests as a gate.

## Next implementation milestone

The [implementation phases](PHASES.md) place this capture in phase 1 and
define the subsequent compiler, complete-proof, security, performance, and
Monad integration milestones.

Capture one complete, private fixture against Anne's current guest:

1. Record the L2 build configuration, ELF hash, input hash, and complete
   256-byte output. Use a distinct L2 manifest, not the L1 official marker.
2. Pin the Poseidon2 setup metadata, its constant root, and the actual
   program key. Record compiler/tool versions and artifact hashes.
3. Generate and independently verify one uncompressed `VadcopFinal` leaf.
   Check the 69-public layout and exact 209-byte-to-64-word mapping.
4. Capture the generated verifier, extended R1CS, `.dat`, and witness library.
   Call the raw witness API; validate its size, public outputs, and field
   encodings against the same fixture.
5. Produce a circuit census: ordinary equations, custom gates and parameters,
   wire count, copy classes, and candidate three-column row/degree costs.

This milestone establishes the concrete relation and cost model before the
full wrapper implementation. Circuit counts, final proof size, and latency
remain unmeasured. No build, proof generation, or benchmark was run for this
inventory.
