# F4 checkpoint — 2026-12-08

The [F4 proof](PLONKY2_FOUNDATION_V1_ACCEPTANCE.md) closes the weighted
acceptance reduction for fixed received words. On F2's good event, passing
path fraction at least the saved final threshold yields a compatible raw
tuple on the required common support. If that tuple does not exist, the
fresh query/work event is bounded. The adaptive trial lemma is conditional
on the frozen-word and fresh-oracle interface that F5 must still establish.
The complete soundness and ZK theorem remains open.

The proof uses exact weights of original paths, including partially
successful fibers. Reversing fold i loses at most b_i/v_{i+1} weight;
reversing the initial batch loses at most ten original positions. Degree
slack and all thresholds are unchanged. In the saved example:

* Initial recovered agreement: at least 420168 positions.
* Common raw support after batch reversal: at least 420158 positions.
* F2 requires 420148 positions.
* For t=13 and w=32, the joint work/query coefficient is approximately
  3.599100464238366e-31 per activated trial, before the trial budget and
  all separate algebraic, commitment, and public-input binding terms.

Validation used the [exact checker](tools/check_foundation_acceptance_f4.py)
and [certificate](results/plonky2-foundation-v1-acceptance-certificate.json).
It checked every link pattern in an eight-position, two-fold finite model
(16384 patterns), 480 capped support/deletion cases, and 49026 bit-reversal
index cases. These finite checks supplement the universal mathematical
argument; they are not a formal verification of it.

All 221 backend files matched the source manifest. A clean local restore
reproduced the F2, F3, and F4 certificate JSON exactly. No backend change,
parameter change, optimization, native proof job, benchmark, or remote job
was performed.

The durable local bundle is
`C:/Users/peter/Documents/zisk-wrapper-private/baselines/zisk-foundation-v1-acceptance-f4-20261208-01.zip`.
SHA-256:
`811044632c37ac1092dda30fb0bcce63852228ffbb33ce89a76f26404f775bb2`.
It contains 239 members (1448337 bytes): the F1–F4 notes, all pinned backend
source files, three checkers and their dependencies, saved certificates,
the retained F2 paper, a member manifest, preservation script, and replay
instructions. Every member checksum was verified before replay.

The preservation script, clean restore, replay certificates and logs, and
post-restore validation record are in
`C:/Users/peter/Documents/zisk-wrapper-private/foundation-acceptance-f4-20261208-01`.
No server, original worktree, private witness, or generated proof is needed
to reproduce these checks. This package is not a native build environment
or an application registration. This checkpoint record is written after
verification and is not itself recursively included in the bundle.

Next work: close F5, starting with a consistent frozen-word extractor and
first-touch challenge grouping for the actual hash transcript. Keep the
architecture and parameters fixed; then address F6–F9 separately.
