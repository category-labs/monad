# Replacement Peach preparation

This records the historical preparation recipe. The 2026-12-08 run completed
setup, source acceptance, and a 36,759-byte submission with independent
verification. Its [sealed baseline](../../PLONKY2_BASELINE_FREEZE.md) includes
the package, checkpoint, and clean local recovery evidence. The paused laptop
setup was not used. The synthetic 36,609-byte result remains separate.

Use preserved run receipts and applied overlays for exact reproduction. This
preparation package predates the fresh registration. Its historical R1CS pin
and two-standard-round example below are not the measured configuration.
The accepted run used R1CS `6f0e13ff0c7e…`, three standard rounds, and `size37-v1`.
See the [phase 3 record](../../PLONKY2_RECURSION_PHASE3.md) and
[binding audit](../../PLONKY2_COMPILER_BINDING_AUDIT.md).

The measured wrapper leaf has 524,288 padded rows; full wrapper peak RSS was
22.66 GiB. The complete recovery set adds toolchain and dependency archives to
this initial package. Clean offline verifier rebuilding and replay passed;
clean full upstream setup/proving recovery remains untested. Requirements and
unmeasured estimates below describe the original preparation checkpoint.

The package preserves the exact rebuilt guest ELF and its explicit registration.
Reusing that ELF avoids rebuilding Monad or its guest compiler on the critical
path. Fresh setup must reproduce the registered Poseidon2 setup key, PIL and
FinalCompressed R1CS. Fresh official program setup must reproduce the rebuilt
program key. A mismatch stops the run; do not update expected values to pass it.

## Host and dependencies

Prefer a Linux x86-64 host with AVX2, 128 GB RAM, and at least 150 GiB of free
local scratch after staging. A 64 GB class machine is a candidate, subject to
the preflight and actual measurements. These are planning thresholds, not a
proved memory bound. The upstream ZisK prover's principal allocations alone
were estimated at 32.28 GiB. The wrapper leaf's native row count is still unknown.

Ubuntu 24.04 is the tested userspace baseline. The host needs Python 3.12 or
newer, Git, Bash, `flock`, GNU time, C/C++ build tools, CMake, pkg-config, Node/npm,
Rust/rustup, GMP, OpenMPI, OpenMP, libsodium, OpenSSL, NASM, protobuf, and
nlohmann-json headers. Bindgen needs a compatible libclang; the preserved
extractor recipe uses `/usr/lib/llvm-19/lib`. Consult the bundled
`rebuild/bootstrap_local.sh` and `rebuild/ZISK_PROVISIONING.md` after checking the
new host's distribution. Package installation is a separate provisioning step.

The pinned extractor build requires a CPU build environment: it rejects both
`nvcc` on `PATH` and `/usr/local/cuda/bin/nvcc`. On a GPU server, use an isolated
CPU build environment without those CUDA compiler paths, or validate the saved
CPU executable's ISA/runtime dependencies. Do not rename the host CUDA install
or assume an environment flag overrides this pinned dependency's detection.

Use Rust **1.94.1** for the upstream frontend/extractor and
**nightly-2026-05-01** for Plonky2. The latter is the distribution date of the
tested local nightly, whose rustc commit is `f53b654a8` from 2026-04-30. Record
the Linux compiler identities; a Windows executable is not portable. Rebuild
native binaries on the server. Preserved Linux binaries provide provenance and
a possible convenience only after runtime/CPU compatibility checks.

The package includes pinned upstream archives and lockfiles. Registry crates,
all system packages, and npm dependencies are not fully vendored. Network access
is required for a clean build. The retained guest toolchain archive is included
because the existing upstream extraction script expects it; the guest ELF is
not rebuilt for this run.

## Receive, authenticate, and initialize

Transfer `transfer.tar` and the small trusted `server/transfer_bundle.py`
separately. Obtain both expected hashes from the local `receipt.json`, through
the trusted local session. Do not derive trust from a checksum inside the
received archive. Choose fresh directories on the intended scratch filesystem:

```bash
python3 -B /trusted/transfer_bundle.py unpack \
  --archive /data/incoming/transfer.tar \
  --archive-sha256 '<local receipt archive_sha256>' \
  --manifest-sha256 '<local receipt manifest_sha256>' \
  --output /data/zisk-package-001

python3 -B /data/zisk-package-001/server/host_preflight.py \
  --work-directory /data/zisk-run-001 \
  --output /data/host-preflight-001.json

python3 -B /data/zisk-package-001/server/initialize_run.py \
  --package /data/zisk-package-001 \
  --manifest-sha256 '<local receipt manifest_sha256>' \
  --run-root /data/zisk-run-001
source /data/zisk-package-001/server/server_env.sh /data/zisk-run-001
test ! -e "$P/host-preflight-001.json"
cp /data/host-preflight-001.json "$P/host-preflight-001.json"
cmp /data/host-preflight-001.json "$P/host-preflight-001.json"
```

The preflight reports physical memory, available memory, visible cgroup limits,
CPU flags, disk, and tool availability. Swap is reported separately. It performs
no installation or allocation experiment. Initialization authenticates all
payloads, restores two source trees, and copies the fixture into the fresh run.
It does not run setup or prove anything.

`$RUN/sources` is the recursive bridge with exactly two registration files
changed from the frozen phase-2 snapshot. `$RUN/registration-support` contains
the previously reviewed v2 leaf/acceptance drivers. Use `$OT` for those drivers;
the historical helpers in the base recursion snapshot retain historical pins.
Absolute paths in old receipts are provenance, not commands to replay blindly.

## Schedule one stage at a time

`schedule LABEL COMMAND...` records each command, executable identity, selected
environment, stdout/stderr, and GNU time output in a fresh receipt directory.
It holds one cooperative lock shared by this Unix user's server runs. Never run
another proof or benchmark concurrently, including jobs outside this helper.
Keep failed receipts; choose a new label after diagnosing a failure.

Run long stages in a persistent terminal session. The recorder passes its lock
descriptor to the synchronous command. HUP, TERM, and INT record a shutdown
request but defer exit until that command finishes; Ctrl-C does not cancel the
proof. This avoids killing an outer helper while a nested prover continues in
another session. Cancellation requires inspecting and stopping the complete
owned process tree before releasing the scheduling boundary. Commands that
detach or close inherited descriptors need separate supervision.

The examples below are separately scheduled stages, not a script to paste and
leave unattended. Inspect the acceptance result at each boundary. Native builds
are limited to two jobs; the initial prover uses four OpenMP/Rayon workers.

```bash
schedule host-rust-identity-01 rustc +1.94.1 -Vv
schedule bridge-rust-identity-01 rustc +nightly-2026-05-01 -Vv
schedule system-packages-01 dpkg-query -W
schedule upstream-extract-01 bash "$TOOLS/zisk_sources.sh" "$PACKAGE/downloads" "$ZISK_REBUILD_WORK"
schedule upstream-git-01 bash "$TOOLS/zisk_git_metadata.sh" "$ZISK_REBUILD_WORK"
schedule npm-01 python3 -B "$TOOLS/zisk_prerequisites.py" --work "$ZISK_REBUILD_WORK" --preserve "$P"

# Build and validate the source-pinned fixed-data generator, then install its outputs.
schedule fixed-01 python3 -B "$TOOLS/fixed_generators.py" all \
  --zisk "$ZISK_REPO_DIR" --proofman "$PROOFMAN_DIR" \
  --work "$P/fixed-generators" --rustc "$(rustup which --toolchain 1.94.1 rustc)" --cxx g++
schedule compile-pil-01 bash "$TOOLS/zisk_setup_local.sh" compile-pil "$SETUP_ROOT"
schedule setup-01 bash "$TOOLS/zisk_setup_local.sh" setup "$SETUP_ROOT"
```

This starts a fresh setup on the server. Do not copy or resume the suspended
laptop setup. In particular, none of its live helper redirects belongs here.
The fresh server uses its local filesystem for generated helpers.

```bash
schedule setup-prepare-01 python3 -B "$TOOLS/zisk_setup_acceptance.py" prepare \
  --setup-root "$SETUP_ROOT" --receipt-dir "$ACCEPT" --cli "$CLI" \
  --zisk-source "$ZISK_REPO_DIR" --proofman-source "$PROOFMAN_DIR" \
  --threads 4 --minimum-available-gib 12
schedule setup-check-01 bash "$TOOLS/zisk_build_limits.sh" \
  python3 -B "$TOOLS/zisk_setup_acceptance.py" check --receipt-dir "$ACCEPT"
schedule setup-finalize-01 python3 -B "$TOOLS/zisk_setup_acceptance.py" finalize --receipt-dir "$ACCEPT"

schedule frontend-build-01 bash "$TOOLS/zisk_frontend_build.sh"
schedule frontend-export-01 bash "$TOOLS/zisk_build_limits.sh" \
  python3 -B "$CORE/final_compressed/export_frontend.py" \
  "$CARGO_TARGET_DIR/release/proofman-setup" "$PROOFMAN_DIR" "$KEY" "$EXPORT"
```

The setup validator checks generated metadata, tree roots, sizes, and hashes.
Inspect the actual disk/memory geometry before `setup-check`. The registered
R1CS digest is `3e349d39d65704f43ea162f236b35e26614e5fc028183c17ed861a880b90fc4b`.
The source loader and acceptance gate require that exact R1CS. Keep its full
export manifest and the fixed metadata checks, not just the R1CS file.

## Build the bridge and count before proving

Once prerequisites are installed, bridge compilation can be scheduled before
the long setup. It must still be serialized with other heavy work.

```bash
schedule bridge-test-01 env RUSTFLAGS='-C target-cpu=native' \
  cargo +nightly-2026-05-01 test --release --locked \
  --manifest-path "$BRIDGE_SOURCE/Cargo.toml" -- --test-threads=1
schedule bridge-build-01 env RUSTFLAGS='-C target-cpu=native' \
  cargo +nightly-2026-05-01 build --release --locked --manifest-path "$BRIDGE_SOURCE/Cargo.toml"
schedule bridge-count-01 "$BRIDGE" \
  --source "$EXPORT/build/vadcop_final_compressed.r1cs" --profile "$PROFILE" --count-only
```

Count-only compiles the real relation without preprocessing or proving. It
reports rows before padding/blinding. Use this count to estimate padded rows,
column geometry, memory, and the standard recursion count before scheduling a
full wrapper run. Do not infer Plonky2 rows from source wires or Hypercat rows.

## Generate and accept the genuine source witness

The extractor's locked SDK and the explicit rebuilt registration are mandatory.
The extractor build expects a native CPU environment with generic `RUSTFLAGS`
unset. The fixture ELF/input/statement are the preserved bytes, not newly built
equivalents.

```bash
schedule extractor-prepare-01 bash "$TOOLS/zisk_extractor_build.sh" prepare \
  "$CORE/proof_fixture" "$P/extractor" 1.94.1
schedule extractor-fetch-01 bash "$TOOLS/zisk_extractor_build.sh" fetch \
  "$CORE/proof_fixture" "$P/extractor" 1.94.1
schedule extractor-build-01 bash "$TOOLS/zisk_extractor_build.sh" build \
  "$CORE/proof_fixture" "$P/extractor" 1.94.1

schedule leaf-prepare-01 python3 -B "$OT/zisk_leaf_local.py" prepare --work "$LEAF" \
  --cli "$CLI" --zisk-source "$ZISK_REPO_DIR" --zisk-home "$ZISK_HOME" \
  --proving-key "$KEY" --setup-key "$KEY/zisk/vadcop_final/vadcop_final.verkey.json" \
  --setup-receipt "$ACCEPT/setup-validation-receipt.json" \
  --elf "$FIXTURE/monad-zkvm-zisk" --guest-input "$FIXTURE/guest-input.bin" \
  --statement "$FIXTURE/expected-statement.bin" \
  --monad-source "$RUN/registration-support/monad" --profile "$PROFILE" --threads 4
schedule leaf-setup-01 bash "$TOOLS/zisk_build_limits.sh" \
  python3 -B "$OT/zisk_leaf_local.py" setup --work "$LEAF"
```

Require the fresh official-program-key crosscheck before proving. Re-run the
host preflight immediately before the large proof. Run the resource observer
in a separate session before the proof recorder creates its process file; the
observer is read-only and is not a second benchmark.

```bash
python3 -B "$TOOLS/monitor_linux_resources.py" \
  --pid-file "$LEAF/commands/prove/process.json" --out "$LEAF/resource-observer-01" \
  --wait-seconds 600 --interval-seconds 2 --max-seconds 172800
# In the scheduling session, after the observer reports ready:
schedule leaf-prove-01 python3 -B "$OT/zisk_leaf_local.py" prove --work "$LEAF"
schedule leaf-verify-01 python3 -B "$OT/zisk_leaf_local.py" verify --work "$LEAF"
schedule leaf-extract-01 python3 -B "$OT/zisk_leaf_local.py" extract --work "$LEAF" \
  --extractor "$P/extractor/bin/monad-zisk-proof-fixture"
schedule leaf-negative-01 python3 -B "$OT/zisk_leaf_local.py" negative-bindings --work "$LEAF"
schedule leaf-raw-01 python3 -B "$OT/zisk_leaf_local.py" raw-witness --work "$LEAF" \
  --library "$EXPORT/provingKey/zisk/vadcop_final_compressed/vadcop_final_compressed.so" \
  --dat "$EXPORT/provingKey/zisk/vadcop_final_compressed/vadcop_final_compressed.dat" \
  --r1cs "$EXPORT/build/vadcop_final_compressed.r1cs" --manifest "$EXPORT/circuit-artifacts.json"
```

Build the source-equation validator from the registered adapter, then run the
reviewed acceptance gate. This is a binary build and validation, not a WHIR proof.

```bash
schedule validator-build-01 env RUSTFLAGS='-C target-cpu=native' \
  cargo +1.94.1 build --release --locked --no-default-features \
  --features small-wrapper-v2,profile-internals --bin monad-zisk-relation \
  --manifest-path "$RUN/sources/monad/zkvm/wrapper/adapter/Cargo.toml"
schedule source-accept-01 python3 -B "$OT/phase1_acceptance.py" \
  --phase1 "$P/phase1" --profile "$PROFILE" \
  --setup-key "$LEAF/inputs/setup-key.json" --program-key "$LEAF/inputs/program-key.json" \
  --proof "$LEAF/vadcop-final.proof" --elf "$FIXTURE/monad-zkvm-zisk" \
  --source-validator "$CARGO_TARGET_DIR/release/monad-zisk-relation"
```

Raw witness generation is not acceptance by itself. Require independent original
proof verification, the statement/program/setup bindings, negative checks, and
all source-equation checks before proceeding.

## Recursive application proof and public replay

After reviewing the actual count and available memory, use the chosen standard
recursion count. The example retains the synthetic run's two standard layers;
it is a candidate until the real circuit geometry is measured.

```bash
schedule bridge-prove-01 "$BRIDGE" \
  --source "$EXPORT/build/vadcop_final_compressed.r1cs" --profile "$PROFILE" \
  --raw "$LEAF/raw-witness/raw-witness.bin" --statement "$FIXTURE/expected-statement.bin" \
  --standard-rounds 2 --terminal-profile size37-v1 --out "$P/recursive-proof-001"
```

Record and authenticate the resulting circuit registration from the trusted
build/proving session. Copy just `final.submission.bin` and `final.verifier.bin`
into a fresh public replay directory. Invoke the verifier with that authenticated
digest and the independently expected statement:

```bash
schedule bridge-replay-01 "$BRIDGE" --profile "$PROFILE" \
  --verify-only "$P/recursive-public-001" --submission-only \
  --trusted-verifier-sha256 '<authenticated application verifier digest>' \
  --statement "$FIXTURE/expected-statement.bin"
```

Do not reuse the synthetic terminal verifier digest as an application
registration. Recompute the complete byte ledger and bound from the actual
application verifier. The prior 36,609-byte measurement and 37,359-byte bound
apply to the synthetic terminal geometry. The conditional security obligations
in the bundled recursion plan remain unchanged.

## Preserve before treating remote work as complete

Copy back checkpoint evidence after each major stage, not just after the final
proof. The local source package is the recovery input; remote paths are not a
backup. Keep private witnesses/proofs outside Git.

Required result artifacts include the run initialization, every command receipt
and log (including failures), compiler/package inventories, actual binaries,
setup metadata and validation manifests, program-key crosscheck, source export
with `.r1cs/.dat/.so`, original proof, SDK extraction and negative checks, raw
witness and acceptance receipts, expected statement/ELF, recursive proof and
verifier, and fresh public replay inputs/results. Full generated setup trees
can be preserved separately or explicitly marked for regeneration from the
pinned recipe. Do not imply their hashes are a backup of their contents.

Use `collect_results.py` to select and pack the run evidence. It excludes the
regenerable setup/build caches and records those exclusions. After downloading,
use the trusted `transfer_bundle.py unpack` with the separately recorded archive
and manifest hashes. Its read-back verification must succeed on this laptop
before the remote stage is considered preserved. Hash verification establishes
artifact identity, not cryptographic proof validity; retain both receipts.

```bash
python3 -B "$PACKAGE/server/collect_results.py" \
  --run-root "$RUN" --output /data/zisk-results-checkpoint-001
# Transfer bundle/transfer.tar plus its receipt to private local storage.
# Add --full-setup when preserving the generated setup payloads too.
```

Subsequent execution results are in the sealed baseline linked above. Preserve
any new run's changes and artifacts off its host before declaring it complete.
