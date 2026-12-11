# Local repaired-wrapper execution

The runner selects `small-wrapper-v2,profile-internals` with default Cargo
features disabled. This resolves to
`monad-zisk-small-wrapper-indexed-v2-uniform30`: 659 outer private mask values,
724 packed static values, addressed Merkle trees, and 57 uniform 30-bit tickets.
It does not select the archived masking protocol or the public-second extension.
The complete compact-submission bound is 118,760 bytes under the documented
conditional accounting; successful replay does not prove that accounting or ZK.

The root scheduler owns execution. Run one prover or benchmark at a time,
including across WSL and Windows. Native Windows uses shared byte-range file
locks, and WSL uses the existing two `flock` paths. These operating-system locks
do not by themselves serialize jobs across the Windows/WSL boundary. The runner
does not stop WSL, change pagefiles, create swap, or install a toolchain.

## Freeze and preserve sources

After all source owners have finished their edits, create a new private bundle:

```powershell
$tools = 'C:/Users/peter/repo/monad/zkvm/wrapper/tools/rebuild'
$private = 'C:/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03'
python "$tools/wrapper_snapshot.py" --repos-root 'C:/Users/peter/repo' `
  --output "$private/wrapper-source"
```

The snapshot includes the four Hypercat workspace members, ignored native BLST
source, native kernels, all required Cargo manifests and locks, the adapter,
Phase 1 metadata, conditional ledger, rebuilding tools, and exact output checkers.
Dirty and untracked source files are included. Every archive member is read back
and compared with its source SHA-256. The historical 1,048-file archive is not
used as an overlay. No raw witness enters this source archive.

## Run on native Windows

The accepted Phase 1 layout must exist in a private directory. It includes:

- `final-compressed-export/build/vadcop_final_compressed.r1cs`;
- `monad-l2-proof-poseidon2/raw-witness/raw-witness.bin` and its receipt/report;
- `monad-l2-proof-poseidon2/extracted/report.json`;
- `final-compressed-flag-map/leaf-flag-map.json`;
- `monad-l2-fixture/expected-statement.bin`.

The raw witness is exactly 336,368 canonical Goldilocks words (2,690,944 bytes),
and the statement is 209 bytes. The R1CS must match the registered SHA-256.
The independent original-proof verification receipt and generator provenance
are checked before invoking the wrapper.

```powershell
$common = @(
  '--source-bundle', "$private/wrapper-source",
  '--phase1', "$private/phase1",
  '--work-root', 'C:/Users/peter/.cache/zisk-wrapper-rebuild/wrapper',
  '--preserve-root', "$private/wrapper",
  '--toolchain', '1.94.1', '--cpu-list', '0'
)
python "$tools/run_wrapper.py" @common --through prepare
python "$tools/run_wrapper.py" @common --through build
# After the ZisK/WSL work is finished and memory is available:
python "$tools/run_wrapper.py" @common --through preserve
```

Native Windows avoids WSL's configured 15-GiB RAM/4-GiB swap ceiling. The
default proving gate requires 48 GiB of available Windows commit, measured by
`GlobalMemoryStatusEx.ullAvailPageFile`, and 20 GiB free on the preservation
volume. On Linux it checks available RAM plus free swap. These are planning
thresholds, not a certified peak-memory upper bound; explicit overrides are
recorded in the attempt's resource receipt.

The old AES run measured 38,980,624 KiB peak RSS (37.17 GiB), with two proofs in
359.41 seconds on its execution host. Neither value predicts local runtime
under paging or the repaired ticket schedule. Current large allocations alone
sum to about 30.19 GiB: 13.25 GiB MulPerm bitplanes/cache, 10.75 GiB outer
workspace, 3.5 GiB source commitments/tree, 2.1875 GiB destination commitments/
trees, and 0.5 GiB witness/instance. This excludes RS scratch and prepared
tables, circuit/permutation/selectors, reduction buffers, masks, and allocator
overhead. A 48-GiB guard leaves headroom but does not establish an analytic bound.
Windows commit capacity includes its existing pagefile; no extra swap allocation
is needed merely to run this orchestration.

## Stages and recovery

`--through` selects `prepare`, `build`, `inputs`, `prove`, `verify`, or `preserve`.
Its default is `prepare`. Each later stage first validates completed predecessors.
Build always executes the small full-geometry test and checks that it really ran;
`--regression-tests` additionally runs the backend suites sequentially. Select
that option consistently for the run because it is bound into its configuration.

Every attempt has new filenames, retained stdout/stderr, exact commands,
environment, timing, and an immutable SHA-256 receipt. Successful attempts are
copied into Documents and read back before their completion state is recorded.
Re-running a stage checks all receipts and output hashes. It can finish an
interrupted preservation copy without repeating a completed proof. Failed
attempts are retained separately. An unexpected leftover child-process marker
must be inspected before another run; this prevents a scheduler restart from
silently overlapping a still-running native process.

The prover emits two independent proofs. Verification creates a separate
public-only directory, then starts four processes: compact verification with
negative checks, second compact verification, and both full-reference
verifications. The historical checker validates the exact geometry and ledger,
observed file sizes, nonce/ticket inventory, fresh roots, rejection tests, the
118,760-byte bound, and the strict 128-KiB target. Full-reference proofs are not
subject to the compact size target.

The Documents copy retains frozen sources, the exact executable, commands,
logs, receipts, all four proof samples, public verifier material, and the final
summary. Build caches are omitted. Phase 1 regeneration separately preserves
the raw witness and generated native bundle. Unix files/directories are created
under umask 077; Windows inherits the chosen parent's ACL. This is verified
local preservation on the same computer, not an off-machine backup.

For WSL execution, use `run_wrapper.sh` with Linux paths and a `/mnt/c/...`
preservation root. GNU `time` reports peak RSS. Native Windows reports elapsed
time and, when the process query succeeds, peak working set and peak process
commit. Those memory measurements are distinct quantities.
