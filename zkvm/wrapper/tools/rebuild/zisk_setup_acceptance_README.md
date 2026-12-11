# Accept the regenerated Poseidon2 setup

This gate supplies `VALIDATED_SETUP_RECEIPT` to the leaf pipeline. Run it only
after the pinned setup has finished writing `SETUP_ROOT/provingKey`. The target
is the original registered setup, with 134 CPU constant trees and 80 recursive
witness libraries. It performs no proof or witness generation.

```sh
TOOLS=/mnt/c/Users/peter/repo/monad/zkvm/wrapper/tools/rebuild
WORK=/root/zisk-wrapper-rebuild-2026-12-03
PRIVATE=/mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03
SETUP_ROOT="$PRIVATE/phase1/poseidon2-key-parallel"
ACCEPTANCE="$PRIVATE/phase1/poseidon2-setup-acceptance-v1"

# CPU_CARGO_ZISK_DEV is the actual rebuilt CPU-compatible executable.
python3 -B "$TOOLS/zisk_setup_acceptance.py" prepare \
  --setup-root "$SETUP_ROOT" --receipt-dir "$ACCEPTANCE" \
  --cli "$CPU_CARGO_ZISK_DEV" \
  --zisk-source "$WORK/upstream/zisk" \
  --proofman-source "$WORK/upstream/pil2-proofman" \
  --threads 2 --minimum-available-gib 12

bash "$TOOLS/zisk_build_limits.sh" \
  python3 -B "$TOOLS/zisk_setup_acceptance.py" check --receipt-dir "$ACCEPTANCE"

python3 -B "$TOOLS/zisk_setup_acceptance.py" finalize --receipt-dir "$ACCEPTANCE"

VALIDATED_SETUP_RECEIPT="$ACCEPTANCE/setup-validation-receipt.json"
```

Root schedules these commands sequentially with all other proofs and benchmarks.
The check stage holds the shared Linux benchmark lock; this is not a Windows
byte-range lock. The bounded build environment supplies the established library
and executable paths. No frozen build/environment script is modified here.

`prepare` checks the original SHA-256 digests of `pilout.globalInfo.json` and the
three `vadcop_final` files (`verkey`, `starkinfo`, `verifierinfo`), plus the four
original setup-key limbs. It follows `GlobalInfo::get_air_setup_path` and
`SetupsVadcop::new` to enumerate basic, compressor, recursive1, recursive2, and
the uncompressed final stage. The original global-info bytes were recovered by
changing only `hash` to `Poseidon2` and `hasCompressedFinal` to `false` in the
retained public setup metadata. The result exactly matches the original
`e10f950d...165c1d0` SHA-256 and retains `setupVersion: 1.3.1-alpha`.
Thus the 134 trees are 54 basic, 24 compressor, 54 recursive1, one recursive2,
and one final. The 80 nonbasic stages have witness libraries. Recursive1
borrows its group's recursive2 geometry. The
derived inventory must contain precisely 134 constant files and 80 `.so` files,
with each required `.dat` and `.exec`. Any different registration fails rather
than updating the expected values.

Preparation requires no existing `.consttree` or `.consttree_gpu` files. It
records all original key files with full SHA-256 hashes and snapshots the
relevant pinned checker source. It does not erase a cached tree to make this
condition pass. If a previous attempt exists, retain it and schedule explicit
recovery; the script neither overwrites receipts nor silently reruns a failed
checker.

`check` records the exact CLI, arguments, environment, source-script snapshots,
stdout, stderr, exit code, and GNU `time -v` resource report. Its command is
`cargo-zisk-dev check-setup --proving-key KEY`; aggregation remains enabled and
neither GPU nor PLONK is selected. `Setup::new` loads every required witness
library, resolves `initCircuit` and `getTotalSignalNo`, initializes its `.dat`
data, checks `.exec`, and optionally prepares its scatter map. These checks
establish loadability and initialization, not the correctness of a generated
witness.

The stock checker creates missing CPU trees. It does not compare a newly
computed root against the key after writing that tree. `finalize` therefore
checks every tree's exact expected byte count and last four Goldilocks values
against its corresponding verification key, applying the same canonicalization
as C++ `Goldilocks::toU64`. It hashes every key file again,
requires all original files to be unchanged, and requires the only new files
to be the 134 expected trees. The resulting receipt attests fresh generation by
the pinned checker followed by size/root checks and complete read-back hashes;
it does not claim a second, independent Merkle implementation.

The accepted full manifest is `key-accepted.json`. It records this local build;
its hash is not required to equal the historical whole-key manifest because
rebuilt shared-library bytes may differ. The final public metadata and setup key
must match their original registration exactly. Both manifests, all command
receipts, and the actual key should remain in the Windows private directory.

## Memory and disk

The CPU `ProofMan::check_setup` path does not call `set_device_buffers` and does
not allocate the approximately 24.7 GiB proving auxiliary pool. It retains the
loaded setup/circuit contexts and processes constant trees sequentially. For a
tree with base size `N`, extended size `E`, and `c` constant columns, the helper
records these principal buffers:

`8Nc + tree_bytes + 8Ec + 20E` bytes.

They account for base constants, the serialized tree allocation, extended NTT
scratch, and conservative NTT table storage. Saved public geometry gives about
4.464 GiB for its largest such sum. The actual generated setup is measured from
its own metadata during preparation; that is the applicable value. Loaded
library/circuit data, parsed JSON/expression contexts, allocator overhead and
thread scratch are additional. The formula is not a hard peak-memory bound.

Consequently, the 48 GiB WSL configuration is conservative headroom for this
check, not a prerequisite caused by the prover workspace. The default gate
requires 12 GiB of `MemAvailable + SwapFree`, records the observation, and can be
raised explicitly. Swap availability is capacity, not a performance prediction.
The disk gate requires the exact total tree bytes plus 2 GiB free on the key
volume. Manifest hashing reads the complete key before and after validation;
it does not keep another complete key copy in memory or on disk.
