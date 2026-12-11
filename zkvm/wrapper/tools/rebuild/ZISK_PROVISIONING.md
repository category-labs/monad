# Pinned local ZisK provisioning

Provisioned on 2026-12-03. Public downloads and receipts are under
`C:/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/downloads`.
WSL extractions are under `/root/zisk-wrapper-rebuild-2026-12-03/upstream`.
No remote execution host was accessed. This stage downloaded and inspected
tools and sources; it did not run setup or generate a proof.

## Available inputs

- ZisK commit `306a9c934ba4947b1d586d69b67120f8b4c41466` and the official
  `v1.3.1-alpha` Linux bundle. Select `cargo-zisk-cpu` / `cargo-zisk-dev-cpu`;
  the extraction omits the three GPU executables.
- Guest Rust toolchain release `zisk-4.0.0`, with its published SHA-256 checked.
  It is extracted separately and does not replace the host Rust toolchain.
- ProofMan commit `8db05c95d94d40ddb08547afc6b96d36a541a869` and its pinned
  blst and sppark submodules. The included Circom binary has SHA-256
  `41a601012d4797b6bf6db8962c82e0e67161dfc0e8306d24cd28d2301ab40bc8`,
  exactly matching Phase 1.
- PIL2 compiler commit `503862ca92a7493623bca1bc331cdbfb9398e435`, the observed
  `develop-0.14.0` branch head. It has a tracked `package-lock.json` and generated
  `src/pil_parser.js`. The historical compiler commit was not retained, so the
  registered setup and circuit hashes remain acceptance gates.

`zisk_sources.py` and `zisk_sources.json` reproduce bounded downloads and write
URL/size/SHA-256 receipts. `zisk_sources.sh` verifies those receipts before
extracting. `zisk_git_metadata.sh` fetches authentic commit objects and checks
the extracted tracked content against them; it does not synthesize commits.
Sources, submodules, compiler and CLI occupy roughly 1.7 GB extracted, plus
0.7 GB of retained downloads. Build outputs and dependencies are additional.

The CPU bundle's native Goldilocks/Poseidon code contains AVX2 implementations.
The observed AVX-512 instructions are in optional crc32fast, AWS-LC and BLAKE3
implementations; simply finding those instructions does not establish a required
CPU feature. Circom has no observed AVX-512 instructions. The root task checked
CLI help/version and Circom version successfully on the local AVX2 host. This
is compatibility evidence, not execution coverage of every code path.

## Setup metadata and storage

The published `1.3.1-alpha` setup is **Poseidon1**. The small circuits archive
contains generated Circom, not the missing final starkinfo/verifierinfo JSON.
The public setup's final metadata hashes differ from the registered Poseidon2
files. Neither archive is accepted as the missing private fixture.

To size the setup, `zisk_setup_inventory.py` streamed the public 5,099,129,502-byte
archive without saving its compressed or large proving-key payloads. Its complete
transfer SHA-256 is `fbd1679b0209db922254d27706ced05fe2890aad1e29311b05110cc5ec91d113`.
The completed index and retained public JSON are in
`downloads/public-setup-inventory`. Later incomplete inventory directories are
diagnostic attempts, not accepted records.

`zisk_storage.py` mirrors the pinned `MerkleTreeGL::getNumNodes` and `writeFile`.
Each tree file contains its extended constant rows followed by four-field hash
nodes, without an extra header. The loader makes each Recursive1 use its
airgroup's Recursive2 metadata; all 54 Recursive1 constant-file sizes match this
shared geometry. These are distinct trees, not archive hard links.

| Published Poseidon1 geometry | Bytes |
|---|---:|
| Archive's expanded regular-file payload | 15,751,416,032 |
| All 135 CPU constant-tree files | 59,293,479,072 |
| Payload plus CPU trees | **75,044,895,104 (69.89 GiB)** |
| Largest individual CPU tree | 1,990,896,288 |

This is a concrete planning reference, not a bound for the regenerated Poseidon2
key. It includes the compressed-final stage; our uncompressed target omits that
stage. Compiler intermediates, guest/program caches, swap and other builds are
not included. Setup's `compute_const_tree` computes roots without writing tree
files; the large persistent tree allocation occurs during subsequent setup
validation. Re-run the model on the actual generated metadata before that step.

## CPU proving memory

The published geometry reserves a maximum CPU auxiliary workspace of
26,530,370,976 bytes before expression temporaries. The model implements the
CPU `StarkInfo::setMapOffsets` with two OpenMP threads; expression temporary
counts come from generated expression binaries and are not included.

The basic witness pool reserves one 5,234,491,392-byte trace buffer. The CPU
prover also reserves one shared maximum-size constant vector (905,969,664 bytes)
and one shared maximum-size constant-tree vector (1,990,896,288 bytes). Those
four allocations alone total about **32.28 GiB**. It loads constant data for
the current proof into these shared vectors, not all 135 trees simultaneously.
Two recursive trace buffers, signal-value buffers, setup/expression metadata,
execution state and allocator overhead are additional. A 48 GiB commit budget
is plausible but is not a verified peak bound for this workload.

`--minimal-memory` is not a memory cap and does not remove the CPU auxiliary
workspace. CPU witness generation already joins each witness thread before
starting the next. Despite its CLI help text, `--max-witness-stored` denotes a
**count**, forwarded unchanged to ProofMan; do not pass a byte quantity. CPU
non-packed proving already forces the basic pool depth to one. Stream controls
are GPU-only CLI fields in this pinned build.

## Scheduled next commands

Run one heavy stage at a time, with the root task scheduling concurrency.

```sh
source /mnt/c/Users/peter/repo/monad/zkvm/wrapper/tools/rebuild/zisk_environment.sh
python3 /mnt/c/Users/peter/repo/monad/zkvm/wrapper/tools/rebuild/zisk_prerequisites.py
source /mnt/c/Users/peter/repo/monad/zkvm/wrapper/tools/rebuild/zisk_build_limits.sh
cd "$ZISK_REPO_DIR"
cargo +1.94.1 run --release --locked --bin zisk-arith-frops-fixed-gen
cargo +1.94.1 run --release --locked --bin zisk-binary-basic-frops-fixed-gen
cargo +1.94.1 run --release --locked --bin zisk-binary-extension-frops-fixed-gen
cargo +1.94.1 run --release --locked --bin jump-dest-bitmap-table-gen
```

The script `zisk_setup_local.sh compile-pil BUILD_DIR [CLI]` compiles the PIL
and writes fixed columns. Then `zisk_setup_local.sh setup BUILD_DIR [CLI]`
runs Poseidon2 recursive setup with one AIR pipeline, one setup job, and
`--compressed-final false`. These are separate commands, so geometry and resource
checks can be inspected between them. Retain all command logs and generated
metadata. The prerequisite driver fails if tracked dependency inputs change.
Do not bypass the accepted final-key/R1CS hash checks if regenerated artifacts differ.

The original PIL identity **was preserved** in `PHASE1_STATUS.md`, lines 75–77:
SHA-256 `ee53a560863f9b9211d28af335e7d3b57598ea624cd6e9b05c023733e6ed2a5e`.
`zisk_setup_local.sh` checks it after compilation, writes
`zisk.pilout.identity.json`, and checks it again before setup. The pinned ZisK
source also records BLAKE3 `1a4e5d6a6ab3529c1fae78252669121e30e564001fb0ab224bf236de4e288ea8`
as `PILOUT_HASH` in `pil/src/pil_helpers/traces.rs`. The SHA check is implemented;
the BLAKE3 value is an additional reference, not a check performed by this driver.

## Locked prerequisites and bounded native builds

The recorded `npm ci --no-audit --no-fund` completed on 2026-12-03 using
Node v18.19.1 and npm 9.2.0, installing 145 packages. The compiler's tracked
`package.json`, `package-lock.json` and generated parser remained unchanged.
The private `prerequisites/npm-20261203T214439Z` directory contains input and
output hashes, the exact command, the install log and installed dependency lock.
The private npm cache retains the fetched dependency payloads.

The first scheduled frontend build stopped on the missing system header
`nlohmann/json.hpp`; its failure logs remain in `stages/frontend-build-01`.
The scoped `bootstrap_local.sh proofman-dependencies` stage then installed the
remaining packages declared by the pinned native README: `nlohmann-json3-dev`
3.11.3-1, `nasm` 2.16.01-1build1, `libsodium-dev`
1.0.18-1ubuntu0.24.04.1, and `libomp-dev` 1:18.0-59~exp2. The command, script
snapshot and successful install logs are preserved in
`stages/proofman-system-dependencies-01`; a complete package inventory and its
hash are retained under `bootstrap/proofman-dependencies-20261203T215435Z`.
This dependency installation did not compile the frontend.

The second frontend attempt completed the native STARK build, then stopped at
`pilout/build.rs` because `prost-build` could not find `protoc`. The subsequent
recorded install in `stages/proofman-system-dependencies-02` added
`protobuf-compiler` 3.21.12-8.2ubuntu0.4 (`libprotoc 3.21.12`). Both bootstrap
dependency lists include it. The other selected workspace build scripts either
do nothing or probe the installed MPI tools; the CPU backend's native build
uses the bounded make path. Earlier build and install logs remain unchanged.

`zisk_build_limits.sh` can be sourced, or invoked as
`bash zisk_build_limits.sh COMMAND ARG...`. It installs a process-local `make`
shim under the task work directory, leaving the system command unchanged. Both
the pinned native backend build and witness-library generator invoke bare
`make -j`; `CARGO_BUILD_JOBS` alone does not bound these calls. The shim removes
explicit job counts, serializes independent top-level makes with a shared lock,
and gives each make a jobserver of `ZISK_NATIVE_JOBS` jobs, default two. Recursive
make inherits that jobserver. Every top-level invocation and its exit status is
recorded in the private `build-logs/native-make.jsonl`. Other build systems and
Rust compilation are outside this native-make limit; the root task still
schedules their concurrency. The default Rust job limit is two.

The pinned setup's `--setup-jobs 1` creates one AIR-processing worker;
`--recursive-jobs 1` creates one recursive AIR worker. Witness libraries are
queued asynchronously without their own queue bound. The shared make lock
therefore matters even with both setup flags set to one. Waiting witness jobs
may retain temporary source copies, but do not start parallel native makes.
Setup awaits all witness jobs before returning. Set `OMP_NUM_THREADS` and
`RAYON_NUM_THREADS` explicitly in the recorded setup environment to bound
additional library worker pools.

The scheduled frontend build is:

```sh
bash /mnt/c/Users/peter/repo/monad/zkvm/wrapper/tools/rebuild/zisk_frontend_build.sh
```

It checks the exact ProofMan revision, applies only the retained
`proofman-frontend-only.patch`, and invokes `cargo +1.94.1 build --release
--locked -p pil2-stark-setup --bin proofman-setup --features
proofman-starks-lib-c/cpu-only`. `ZISK_HOST_TOOLCHAIN` can explicitly override
the host toolchain; this does not change the guest toolchain. The shared
`CARGO_TARGET_DIR` defaults to the task's `cargo-target`. A common target
directory can reuse identical Cargo dependencies, but does not make path and
registry crate identities interchangeable or guarantee one native build.

Use `run_local_stage.py` to snapshot these scripts and record the scheduled
command. Once built, run the retained `final_compressed/export_frontend.py`
through `zisk_build_limits.sh` so witness compilation remains bounded. The
official CLI could instead be stopped through a Circom shim that deliberately
returns failure after producing R1CS/C++ output, but that would need a new
exporter and manifest format. That alternative is not implemented or used.

## Constant-tree cache requirement

The stock CPU prover has no identified mode for omitting constant-tree files.
`common/src/setup.rs::needs_const_tree_file` requires them for CPU setups;
`proofman/src/utils.rs::check_const_tree` writes missing trees; and
`pil2-stark/src/api/starks_api.cpp` loads them in both `gen_proof_cpu` and
`gen_recursive_proof_cpu`. Removing those files before proving is not a valid
stock fallback. They can be regenerated from retained fixed columns and setup
metadata, but regenerating directly into the shared buffer without persistent
files would require a recorded prover implementation change. No such change
has been made. The current plan uses the stock prover and its cache files.

The original uncompressed proving form uses `cargo-zisk-dev prove ...
--verify-proofs`, with the plural flag. The retained extractor and frontend/raw
witness tools remain the acceptance path after a proof has been produced.

Primary sources: [pinned release](https://github.com/0xPolygonHermez/zisk/releases/tag/v1.3.1-alpha),
[guest toolchain](https://github.com/0xPolygonHermez/rust/releases/tag/zisk-4.0.0),
[setup orchestration](https://github.com/0xPolygonHermez/zisk/blob/306a9c934ba4947b1d586d69b67120f8b4c41466/tools/test-env/setup_build.sh),
[tree layout](https://github.com/0xPolygonHermez/pil2-proofman/blob/8db05c95d94d40ddb08547afc6b96d36a541a869/pil2-stark/src/starkpil/merkleTree/merkleTreeGL.cpp),
[CPU allocations](https://github.com/0xPolygonHermez/pil2-proofman/blob/8db05c95d94d40ddb08547afc6b96d36a541a869/proofman/src/proofman.rs).
