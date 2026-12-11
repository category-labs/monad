# Phase 1 acceptance report

Completed 2026-12-01 using Sol workers. All Phase 1 exit criteria in
[PHASES.md](PHASES.md) are satisfied. The real L2 execution has an accepted
uncompressed Poseidon2 proof and a matching raw verifier witness. The
Hypercat relation adapter and outer proof remain Phase 2 and Phase 3 work.

## Accepted bundle

| Requirement | Evidence |
|---|---|
| Anne-aligned L2 ELF | Clean detached checkout at `3e01251d5df91144c1a8cd282bc3a53a44ed394a`; pinned submodules, build configuration, toolchain and artifact manifest. |
| Private input and independent output | Synthetic three-transaction spoke fixture; native execution and ZisK emulation agree on all 256 bytes, including the 209-byte statement and 47 padding bytes. |
| Compatible Poseidon2 setup | Source-built recursive setup; all 54 AIRs and 80 witness libraries completed. Upstream setup validation passed for 134 constant trees. |
| Independently expected keys | Setup key from validated setup; program key computed from the pinned ELF in a fresh cache before proving. Both are in the public fixture profile. |
| Accepted uncompressed leaf | CLI self-verification, separate CLI setup-key verification, and pinned SDK verification against both expected keys passed. |
| Complete public mapping | All 69 words match: flag 1, four program-key limbs, and 64 little-endian u32 slots containing the statement and zero padding. |
| Matching verifier frontend | Generated verifier, extended R1CS, `.dat`, C++ source and shared library captured and hash-bound. Export stops before `plonk2pil`. |
| Raw witness | 336,368 canonical Goldilocks words; constant wire 0 is 1, outputs 1..68 match, and the checked leaf-flag alias at wire 85 is 1. |
| Census and feasibility | All 23 custom definitions recognized; counts and conservative row, memory and complete-byte projections recorded. |

The independent root audit rechecked the private receipt hashes, trusted
keys, complete public vector, statement padding, raw witness length and
canonicality, public and flag wires, and private file modes. This establishes
the captured interface and upstream proof acceptance. It does not validate
a future lowering of custom gates.

Changing one setup-key limb, one program-key limb, or one statement byte
caused the expected rejection, with exit code 1 and no extraction output.
The setup-key case failed upstream cryptographic verification; the other
two cases failed the extractor's explicit program/statement binding checks.

## Public reports and private artifacts

The [fixture profile](results/phase1/profile.json) pins the ELF, independently
expected setup and program keys, proof family, R1CS identity, and public
encoding. The [circuit reports](results/phase1/README.md) contain the full
census, artifact hashes, compiler provenance, generator input map and
compiler alias evidence. The [feasibility report](FEASIBILITY.md) distinguishes
measured artifact dimensions from projected wrapper costs.

Private artifacts are on Peach under
`/home/prindal/.cache/zisk-wrapper-phase1`. Paths below are relative to that
root. Input, output, proof, raw witness, and their hashes and receipts remain
in this private cache; none is a public wrapper-profile parameter.

| Path | Contents |
|---|---|
| `monad-l2-fixture/` | ELF, synthetic witness, framed guest input, expected/native statements, emulator output, private build manifest and artifact hashes. |
| `poseidon2-key-parallel/provingKey/` | Complete validated Poseidon2 proving setup. The older `poseidon2-key/` is partial and must not be used. |
| `poseidon2-key-tree-sha256.txt` | Manifest of all 1,262 key files; its digest is in the public profile. |
| `monad-l2-proof-poseidon2/` | Independently expected keys, fresh program cache, proof, setup/prove/verify logs and pinned-input manifests. |
| `monad-l2-proof-poseidon2/extracted/` | Verified receipt, 69-word publics and normalized generator input. |
| `monad-l2-proof-poseidon2/negative.7VJ3aIrI/` | Three rejection cases and `results.tsv`. |
| `final-compressed-export/` | Matching verifier, extended R1CS, `.dat`, shared library, source diff, census and manifests. |
| `final-compressed-flag-map/` | Separate compiler diagnostic and hash-bound leaf-flag mapping. |
| `monad-l2-proof-poseidon2/raw-witness/` | `raw-witness.bin`, generator report and checked flag/artifact receipt. |
| `peach-inventory.txt` | Build host inventory. |

The native fixture uses `MONAD_FOUR`, chain ID 1, spoke
`0x0000000000000000000000000000000000001001`, pending slot 1,
ECDH-Poseidon2, and Poseidon2 application, trie and signature hashes.
It uses the repository's public synthetic test seeds. The compiled helper
reproduced the configured public key and salt commitment.

## Reproduction and source pins

The accepted ELF is 20,315,608 bytes, SHA-256
`e69f8f7f1e94a4a9def66b94a2d46371344d9a0517b4370cb875c7550bf9609f`.
Its private `monad-zkvm-zisk.build.json` records the exact configuration,
source/submodule revisions, compiler provenance and fixture hashes.

ZisK is pinned at `306a9c934ba4947b1d586d69b67120f8b4c41466`
(1.3.1-alpha); ProofMan at `8db05c95d94d40ddb08547afc6b96d36a541a869`.
Generated PIL SHA-256 is
`ee53a560863f9b9211d28af335e7d3b57598ea624cd6e9b05c023733e6ed2a5e`;
its BLAKE3 digest matches the release source's `PILOUT_HASH`.

| Tool | Pinned identity |
|---|---|
| Official ZisK CPU CLI/developer CLI/emulator archive | SHA-256 `13e590784e79a195db7e85465eef75e0820be7148d12f829e478047542aadef8` |
| ZisK Rust toolchain 4.0.0 | Archive SHA-256 `c4c44b5612dd025f630c2f984ae5f8a862b885c4b14bfc57c980eb8073b8cf62`; Rust 1.94.0-dev, LLVM 21.1.8 |
| ProofMan Circom 2.2.3 | SHA-256 `41a601012d4797b6bf6db8962c82e0e67161dfc0e8306d24cd28d2301ab40bc8` |
| Proof extractor dependency lock | SHA-256 `f76c592f7647554816f4412184e823e4f4fc5aa5822bcc03eac611bee0d652a9` |
| Native witness compiler and helpers | Full identities in `results/phase1/frontend-build-provenance.json` |
| Hypercat projection source | Commit `75cf1cdbf640fc51c8947acfe895887140b14b47` plus the preserved local-diff identity in the size projection provenance |

Toolchains and required MPI libraries were installed in the isolated cache
with process-local paths; global defaults were preserved. The Rust toolchain
is an explicit fixture choice, not a pin supplied by the moving upstream
`latest zisk-4.x` lookup.

The cache contains the exact scripts used, with commands and logs:

1. `monad-l2-forward-port-dma.sh` and `monad-l2-build-dma-gcc.sh`
   prepare the documented DMA compiler patch for pristine GCC 15.2.
2. `monad-l2-native-fixture.sh`, `monad-l2-guest-build-dma.sh` and
   `monad-l2-verify.sh` build the guest and compare native/emulator outputs.
3. `build-poseidon2-setup-parallel.sh` and `check-poseidon2-setup.sh`
   build and validate the complete key. The recorded parallel restart
   preserved the partial serial attempt and verified its termination.
4. `monad-l2-prove.sh setup` creates the independent expected keys in a
   fresh program cache. `monad-l2-prove.sh prove` checks the pinned inputs,
   proves, verifies, and extracts. These scripts reject reuse of existing
   acceptance outputs; reproduce in a fresh work directory.
5. `monad-l2-proof-negative-checks.sh` checks the three altered bindings.
6. `build-proofman-frontend.sh`, `export-final-frontend.sh` and
   `check-final-frontend.sh` capture and inspect the matched verifier.
7. `run-final-raw-witness.sh` takes the verified extraction directory and
   a fresh output directory, calls the raw generator, and checks wire 85.

The repository contains the [frontend-only patch](tools/final_compressed/proofman-frontend-only.patch),
[pinned extractor](tools/proof_fixture/README.md),
[raw witness runner](tools/raw_witness/README.md), and inspection/projection
tools. Generated frontend operations and parameters agree with the pinned
ZisK Rust verifier; differences are import qualification and formatting.
The final STARK has 69 publics, `nBits=16`, `nBitsExt=20`, 54 queries,
and `powBits=22`.

## Build adaptations and validation limits

Target bindgen required the RISC-V standard header paths and an explicit
`stdint.h` include. An external CMake include demotes only the unused L1
helper warning in `execute_witness.cpp`. The guest uses the existing
`WIDE_MEMORY_SIZE` setting and documented DMA compiler patch. Its MCOPY
occupies 464 bytes of the original 472-byte interpreter slot. No guest
semantics, dispatch layout, or Anne source files were changed; the checkout
is clean. This fixture does not carry the official L1-only build marker.

The raw runner checks the complete `.dat` witness map against R1CS section
3 and uses the shared library's actual 46,240-word input count. The input
consists of 69 publics followed by 46,171 STARK words. It normalizes only
private internal field representations when needed; proof/public encodings
remain strict. Native FFI tests cover lazy field representations and malformed
maps/public values. The actual raw artifact has 336,368 words.

Circom O2 eliminates the direct flag signal. A separately pinned diagnostic
recovers identity substitution `69 -> 149629`; the primary map places label
149629 at wire 85. The actual witness has 1 there. Phase 2 must enforce this
value in the relation, not rely on the honest generator's check. Regenerated
circuits need their own verified alias map.

All 16 Python mapping/census/row-estimate tests and two Rust extractor tests
passed. Native shared-library checks and both Rust formatting checks passed.
No benchmarks ran. Setup and proving logs are diagnostic execution timings,
not calibrated wrapper latency measurements.

## Feasibility decision and next phase

The circuit has 167,454 ordinary constraints and 18,202 custom applications.
The conservative three-column construction budgets 9,467,473 rows, selecting
a `2^24` domain. Poseidon2 accounts for about 84.5% of those rows.
The bounded 100-bit comparison search projects 290,335 complete submission
bytes (283.5 KiB), exceeding its 192-KiB ceiling. This is a model, not an
emitted outer proof, an optimality bound, or a 128-bit security result.

The captured relation is suitable for Phase 2 implementation and evaluation.
Start by implementing exact Poseidon2/custom-gate semantics and measuring
their compiled row cost, while binding the constant, leaf flag, program key
and all public words. The memory projection is tractable on the research
host; peak memory, full-proof size and latency still require implementation.

Anne's missing authenticated L1 context/BLOCKHASH and complete outer gas-limit
binding remain deployment dependencies. This fixture does not resolve them.
Both repositories remain on `rindal/zisk-wapper`; unrelated work is preserved.
