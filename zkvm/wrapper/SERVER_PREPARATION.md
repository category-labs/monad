# Replacement Peach run package

The input package was prepared locally on 2026-12-04. On 2026-12-08, it was
authenticated and restored on `prindal@slc-011.devcore4.com:9022`. The laptop's
original ZisK setup remains suspended and untouched.

The replacement host exposes 16 CPUs, 122.7 GiB RAM, and about 1.6 TiB free on
`/var`. The run uses `/var/tmp/prindal-zisk-run-001`; `/tmp` is a RAM filesystem.
The account has no sudo. Private Conda toolchains supply GCC 15.3, Node 22,
MPI and native dependencies; Rust 1.94.1 and nightly-2026-05-01 are installed
under a private prefix. The make shim now accepts an explicit `ZISK_REAL_MAKE`
path; five Linux tests and the native dependency compile/run check passed.
This host adaptation does not change the circuit or proof protocol.

Fresh fixed-data generation and writer equivalence passed. The compiled PIL
matches `ee53a560863f9b9211d28af335e7d3b57598ea624cd6e9b05c023733e6ed2a5e`.
At 2026-12-08 16:25 UTC, setup was running with 10 of 80 witness libraries
generated. The genuine source proof and recursive application proof have not
run. This is a dated progress snapshot, not a claim that setup is complete.

Private run records and continuation scripts live at
`C:/Users/peter/Documents/zisk-wrapper-private/peach-run-2026-12-08`.
The laptop-side `continue_to_count_v2.py` follows setup, validates it, exports the
registered R1CS, builds/tests the bridge, and counts the actual relation. It
copies checksum-verified checkpoints back before advancing and stops before
proof generation for review of the real geometry. Its 25 mocked failure and
continuation tests passed. V2 uses null stdin for unattended SSH/SCP; the original
watcher was stopped and its logs preserved without touching the server job.
Keep the laptop awake for this controller; an
interrupted controller must be recovered from its recorded state, not launched
again blindly. Remote setup itself runs independently of the SSH connection.

A recorded reporting-only overlay adds distinct-constant counts and the pinned
builder's padded-row prediction. It changes neither circuit construction nor
proof parameters; its existing compiler proof test checks prediction against
the built degree. Clang 19 resource headers were also installed in a separate
private prefix, and the exact locked MPI C header passed a libclang parse with
zero diagnostics. These additions are preserved under the private run root.

Checkpoint 001 is already copied back and read-back verified: 534 files,
62,233,682 bytes. Its archive SHA-256 is
`666179a7e4ada8a150ace0d459b2c3dd900c3482c0ec782d331cc512b0f43590`.
The 4,845,409,708 excluded setup/fixed-data bytes are explicitly regenerable.

The private input package is
`C:/Users/peter/Documents/zisk-wrapper-private/server-prep-2026-12-04/package/transfer.tar`.
It contains **435 files**, with **788,686,544 payload bytes** and a
**789,125,120-byte archive**. The [server runbook](tools/server/README.md) gives
the explicit provisioning, setup, count-only, proof, verification, and copy-back
sequence. The package includes its own copy of that runbook and its tools.

| Identity | SHA-256 |
| --- | --- |
| Transfer archive | `2af53d262dd4e274f419750550b3b2b1e4ad8e1e493f153fec18642ea719d432` |
| Transfer manifest | `aec32959bc744902add98372a51f8dce066dc06fa63728b502f7267580404841` |
| Registered recursive source archive | `abc7ac36252300d4b107f2b27da2e763145ce6919cd4dc253edd980899b44c98` |
| Registered recursive source inventory | `a201ba476efce406f74c3806ae8d69a26cf3aa879b28f9edbb88e075ad23cfee` |

The recursive source derives from the frozen phase-2 archive. Exactly two files
change: the adapter's four program-key constants and its matching application
profile. Both changes reproduce the previously reviewed rebuilt-guest
registration. All circuit/setup hashes, source checks, and protocol parameters
remain fixed. The historical sources and the synthetic result are preserved.

The package includes the pinned upstream downloads, exact rebuilt ELF, input
and expected statement, native/emulator comparison, reviewed registration
evidence, Linux helper provenance, source archives, and orchestration scripts.
It excludes the partial live setup, helper redirects, generated constants and
trees, and large object/dependency caches. Locked Rust/npm dependencies and OS
packages still require network access; this is not a fully offline installation.

Validation completed:

- **24 release Rust tests passed** from the private registered source tree on
  Windows, including source compiler, bindings, recursive verification and codec.
- **23 Python tests passed on local Linux**, covering preflight parsing, cgroup
  headroom, private archive restoration, regeneration exclusions, and process
  locking through the actual nested-session pattern.
- The archive was read back, authenticated, unpacked into a new private
  directory, and used to initialize fresh source trees and fixture storage.
  This checks portability of the stored inputs, not a new Linux prover build.

The server recorder defers HUP/TERM/INT until its synchronous stage finishes,
retaining the scheduling lock. Those signals do not cancel a proof. Use a
persistent terminal session; cancellation requires inspecting the complete
owned process tree. The per-user lock is cooperative, so other users or commands
outside this scheduler still require coordination.

Prefer Linux x86-64 with AVX2, 128 GB-class RAM, and at least 150 GiB free scratch
after staging. A 64 GB-class host requires a favorable preflight and measured
headroom; no peak-memory guarantee is claimed. The pinned CPU extractor rejects
a detectable CUDA compiler, so a CUDA-equipped host requires an appropriate CPU
build environment or runtime validation of the saved CPU executable.

After the continuation reaches the genuine count, inspect padding, memory and
recursion geometry before generating the source proof and selecting the full
recursive run. The actual application proof and its final size remain unmeasured.

Every completed remote stage must have its required artifacts copied back and
read-back hashes checked locally. The collector explicitly identifies omitted
regenerable setup payloads; their hashes are not a backup of their contents.
