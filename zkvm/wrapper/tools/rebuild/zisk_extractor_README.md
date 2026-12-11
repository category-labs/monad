# Pinned proof-fixture extractor build

Run the three stages separately under the root scheduler. The shared Cargo
target is `/root/zisk-wrapper-rebuild-2026-12-03/cargo-target`; private sources,
logs, receipts, dependency archives, and the final binary live on Windows:

```bash
scripts=/mnt/c/Users/peter/repo/monad/zkvm/wrapper/tools/rebuild
source=/mnt/c/Users/peter/repo/monad/zkvm/wrapper/tools/proof_fixture
work=/mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/extractor
bash "$scripts/zisk_extractor_build.sh" prepare "$source" "$work" 1.94.1
bash "$scripts/zisk_extractor_build.sh" fetch   "$source" "$work" 1.94.1
bash "$scripts/zisk_extractor_build.sh" build   "$source" "$work" 1.94.1
```

`prepare` copies the extractor's exact manifest, lockfile, source, documentation,
and launch scripts. `fetch` uses `cargo fetch --locked`, then resolves metadata
offline and checks every resolved package against the lock. It checks the ZisK
Git checkout at `306a9c934ba4947b1d586d69b67120f8b4c41466`, rejects a dirty tracked
SDK tree, and records its source identity. The four native ProofMan registry
crate archives are copied and checked against their Cargo.lock checksums.

`build` runs Cargo offline, with the process-local bounded make wrapper. Its
native make lock is shared with the frontend build. Cargo jobs and native make
jobs default to two and can be set by the scheduler. The final executable is
copied out of the disposable target directory. Cargo's native library paths,
library hashes, and executable hash are recorded. A usage/exit-code check and
`ldd` verify runtime loading; no proof verification or benchmark runs here.

## CPU selection and dependencies

The extractor disables the `zisk-common` default feature, which removes its
jemalloc selection. It does not remove the transitive ProofMan/native library
or MPI dependencies. The pinned `zisk-common` does not expose a CPU-only feature.
The original extractor manifest and lock are preserved, so this script uses
the native build script's normal CPU selection and refuses to proceed if
`/usr/local/cuda/bin/nvcc` or a `nvcc` command on PATH is present.

The downloaded native `build.rs` must match the inspected build script before
compilation. Cargo must then report `STARKS_BUILD_MODE=CPU`. If either check
fails, stop for a reviewed build configuration; do not hide an installed CUDA
toolchain or substitute a different native library.

The pinned ZisK Git tree has no submodules. The inspected ProofMan build script
only initializes native Git submodules for GPU builds. Its registry source
crate contains the required native source. MPI's Rust binding needs libclang;
the default is `/usr/lib/llvm-19/lib`. System prerequisites also include MPI,
pkg-config, GCC/C++, NASM, nlohmann-json headers, libsodium, GMP, OpenSSL, and
OpenMP. The provisioning stage owns their installation. Generic guest bindgen
or Rust flags are rejected to avoid contaminating the host build.

## Reuse boundary

The frontend is a patched, local ProofMan workspace. This extractor locks ZisK
as a Git dependency and ProofMan as checksummed registry crates. These are
different Cargo source identities. Matching registry dependencies may be reused
through the shared Cargo target; the frontend's path-based `libstarks.a` is not
silently copied or linked into this SDK build. Expect a separate native build,
serialized by the shared make lock. Build time and peak memory remain unmeasured.

After compilation, use the extractor with independently supplied setup/program
keys and the native/emulator-validated statement, as specified in its original
README. The build receipt itself makes no cryptographic verification claim.
