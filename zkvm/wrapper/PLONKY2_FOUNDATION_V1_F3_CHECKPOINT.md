# F3 checkpoint — 2026-12-08

The [F3 proof](PLONKY2_FOUNDATION_V1_ALGEBRA.md) closes the public-coin
algebraic implication from F1–F2-compatible raw lists to the registered
gate/copy relation. Exact public inputs additionally require the explicit
Poseidon collision-resistance reduction. This does not close the full
wrapper theorem, ZK, recursive soundness, or application correspondence.

No backend or parameter changes were made. No native proof, benchmark,
parameter search, or remote job was run.

The fixed F2 example has n=8192, N=16777216, d_0=8256, and A=420148.
F3 retains strict raw degree 8246 (inclusive degree 8245), including 54
degrees of slack above n-1. The common-support list bound is 180; the
residual degree bound is 74205. For the explicitly illustrative G=123,
the separate algebraic errors are approximately 3.207e-31 (permutation),
9.498e-33 (scalar combinations), and 3.925e-32 (DEEP).
These are per-public-coin-experiment terms, not a complete security level.
The actual application registration and its G have not been certified.

Validation:

* The [exact checker](tools/check_foundation_algebra_f3.py) produced the
  [saved certificate](results/plonky2-foundation-v1-algebra-certificate.json).
* All 221 backend files matched the pinned source manifest.
* A separate clean local restore verified all archive member checksums,
  rechecked the 221 sources, and reproduced identical certificate JSON.

The durable local bundle is
`C:/Users/peter/Documents/zisk-wrapper-private/baselines/zisk-foundation-v1-algebra-f3-20261208-01.zip`.
Its SHA-256 is
`34e432fdfb667575bd963e9be53df0c88761959555ae07c47a9c414a46a3716c`.
It contains 236 members (1,434,844 bytes), including all pinned source files,
the foundation notes, both checkers, their saved inputs and certificates,
the retained F2 paper, a member manifest, and replay instructions. No server
or original worktree is needed for the F3 replay. This bundle is not a
complete native build environment and contains no application witness.

The preservation script, clean restore, replay JSON, and validation record
are under
`C:/Users/peter/Documents/zisk-wrapper-private/foundation-algebra-f3-20261208-01`.
The bundle embeds `preserve.py`; the post-restore validation record is beside
the archive's assembly directory rather than recursively inside the archive.

Next work: close F4's weighted acceptance-to-agreement implication using the
proved F2 transfer and F3 extraction. Keep the architecture and parameters
fixed. F5–F9 remain explicit later obligations.
