# Frozen genuine ZisK 37 KB baseline

Frozen on 2026-12-08 as `zisk-plonky2-size37-v1-20261208`. This records a measured
application proof, its exact sources, and the recovery evidence. It does not
certify zero knowledge or recursive soundness.

| Quantity | Frozen value |
| --- | ---: |
| Complete submission | 36,759 bytes / 35.8975 KiB |
| Deterministic complete bound at this geometry | 37,359 bytes / 36.4834 KiB |
| Separately registered verifier | 1,099 bytes |
| Submission plus verifier | 37,858 bytes |
| Wrapper elapsed time, including circuit construction | 141.016 seconds |
| Wrapper peak resident memory | 22.66 GiB |

The submission includes the 209-byte statement and 60-byte envelope. Only the
terminal proof is submitted. The separately registered verifier is authenticated
outside the submitted package. Timing excludes upstream ZisK proving and is one
observed run, not a statistical benchmark.

The chain has a ZK-enabled leaf, three standard recursive layers, a rate-1/128
layer, and a rate-1/2048 terminal layer. Their padded row counts are
`524288 → 8192 → 8192 → 4096 → 4096 → 4096`. The terminal uses `size37-v1`:
seven queries, 24 grinding bits, folds `[3,3]`, cap height zero, and 25-byte
Keccak digests. Proof arithmetic uses Goldilocks and a quadratic extension.
The source verifier's cubic arithmetic is represented in base-field coordinates.

## Identity and preservation

The private directory is
[the sealed baseline](C:/Users/peter/Documents/zisk-wrapper-private/baselines/zisk-plonky2-size37-v1-20261208/README.md).
It contains 21 payload files totaling 9,606,470,079 bytes. Three independent
archive copies retain the initial package, final checkpoint, and local recovery
evidence. Every copied file was read back and checksum-verified. The copied
archives match their previously authenticated identities.

| Object | SHA-256 |
| --- | --- |
| Freeze `MANIFEST.json` | `c9fc3425e1c3463dc7c1252ca369b91441cd9fe76284325578cfdb037a618914` |
| Freeze `baseline.json` | `47cadef207b932f183585d80023a50237c9fc524cf5f5170540b234aa7c6809a` |
| Input package archive | `2af53d262dd4e274f419750550b3b2b1e4ad8e1e493f153fec18642ea719d432` |
| Checkpoint 006 archive | `c9e966c5dfe9832d92e7aeec2e006be1ae89b2931da51a790059558d320b0b28` |
| Recovery evidence archive | `f8a1e8315431a5800097b1d1b7c46ab433e13c043de197ff1e1667243c71c33f` |
| Exact source inventory | `d7ce67f23e8a10eec4e1ca7264026fed5e807a3808e1c7f82d4f6f32933d9c0e` |
| Application R1CS | `6f0e13ff0c7e7d655bf8681fa03ed8a366be99a6688d80cc168835314f541312` |
| Application profile | `439f3931e799a7c54d9cd46108b352d9472520ae718fa5e2f20bf8ebc3da6755` |
| Final submission | `5c568f798d4230677f614d5f4e64e5dac82f38abaf6e115ab4a612751fbee8f5` |
| Registered verifier data | `3ec9ff731a7d95681ffef50edee8a3062afb8759409135c0d85e6d8f5e037716` |

The registration is `monad-zisk-l2-rebuild-20261208-r1cs6f0e13ff0c7e`.
It is distinct from the lost historical fixture. No equivalence to that
unavailable R1CS is claimed. The 1,414-file source inventory includes dirty
sources, path dependencies, lockfiles, and four authenticated historical
overlays. A checkout revision or the current workspace alone does not identify
this build. The exact post-overlay tree is inside the recovery archive at
`run/portable-build-01/source-restoration/sources/`.

Private witnesses, proof files, source archives, dependencies, toolchain
archives, scripts, logs, binaries, and tested runtime libraries remain outside
Git. The copy is independent of the execution server and WSL disks. It remains
on this laptop; an off-machine backup is not claimed. The seal detects changes;
the storage is not write-once. New source or parameter changes require a new ID.

Generated full ZisK setup and fixed bulk data totaling 87,612,368,488 bytes were
excluded. The retained `COLLECTION.json` enumerates them. Their pinned recipes
and inputs are saved; their contents must be regenerated. Standard Linux build
tools and an OS remain prerequisites.

## Demonstrated recovery

A fresh local checkpoint extraction authenticated all 1,856 files. The original
server-native executable failed on the laptop with `SIGILL`. An offline, locked
build from the saved source and dependency archives produced a compatible
verifier without algorithm changes. Its hash is
`e47d7d8db82fe6e924a79dd8c06ae27c237df080cf5db6809915a8c5821547c5`.

Two positive replays matched the original report. Four controlled negative
cases rejected incorrect verifier identity, incorrect expected statement, and
missing verifier/profile files. Replay used a disconnected network namespace
and an unprivileged minimal chroot. Both failures and the successful build are
retained. This demonstrates offline verifier recovery and unchanged-proof replay;
it does not repeat full proof generation or establish universal CPU portability.

Use [the freeze script](tools/freeze_recursion_baseline.py) only with a new private
output directory. Restore archives with the saved `transfer_bundle.py`, using
the pins in `baseline.json`. Historical launchers contain recorded absolute
paths; adapt paths in a fresh working copy, never inside the freeze.

Review cross-checked the sealed loose reports, profile, proof, and verifier
against the authenticated run. The repository's capture script additionally
pins those small evidence files for future copies; the script used for the
original capture remains inside the seal. On Windows, use a parent directory
with private ACLs: Unix mode requests do not establish Windows access control.

The [application milestone](PLONKY2_RECURSION_PHASE3.md) records the measured
chain. The [security audit](PLONKY2_SECURITY_AUDIT.md) governs security claims.
