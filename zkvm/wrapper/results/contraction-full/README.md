# Integrated sparse contraction: complete proof records

See [CONTRACTION_INTEGRATION.md](../../CONTRACTION_INTEGRATION.md) for the
measured result: 209.90 seconds mean proving time and acceptance of both
submissions by the unchanged verifier.

This run applies the sparse contraction to the registered ZisK wrapper and
checks new submissions with the accepted uninstrumented verifier binary.
The input ZisK proof and its verified raw witness already exist. Timings
cover the complete outer wrapper, not regeneration of the source ZisK proof.

The production policy is `GoldilocksQuadraticMulPermKernel`. Preprocessing
builds its sparse plan once from the checked copy permutation. The second
sumcheck dispatches to it only for the four-group, seven-bit group round;
other rounds retain the portable path. The existing equality table is reused.
The plan is prover-only and excluded from parameter hashing and proof encoding.

The run holds the existing Phase 3 host lock, pins the process to CPU 0,
and produces two proofs sequentially with fresh masks. Internal timers are
enabled; no CPU sampler runs. The original verifier receives only the public
package and submissions in a separate directory. It checks the first proof
with its rejection suite and verifies the second normally.

The outer parameter and package IDs can differ between runs because fixed
commitments use fresh hiding randomness. Compatibility is checked using the
same registered circuit, relation, PCS parameter ID and byte-identical security
ledger, followed by actual acceptance by the original verifier. Absolute
package-ID equality across fresh preprocessing runs is not required.

Records:

- `prove-report.json`, `profile-0.json`, `profile-1.json`, and `prove.time`
  contain proof sizes, stage timings, kernel dispatch counts, and process RSS.
- `verify-and-test-0.json` and `verify-1.json` contain original-verifier receipts.
- `summary.json` is derived by `python summarize.py`; it distinguishes proof
  calls, time to first written submission, and whole-process wall time.
- `source-files.sha256` and `source-overlay.tar.gz` identify the exact 15-file
  overlay on the prior profile source snapshot. `source-audit.json` checks all
  793 baseline files locally; `remote-audit.json` checks them on Peach.
- `binaries.sha256`, `host.txt`, and the build/test logs preserve provenance.
- `report-files.sha256` binds the exported remote records to their transfer
  manifest. `reports.tar.gz` is the original transfer bundle.
- `run-peach.sh` and `export-peach.sh` record the exact hosted workflow.

The private run cache is `~/.cache/zisk-wrapper-contraction-full` on Peach.
Proof binaries, witnesses and private input receipts remain there. Two
individual proof calls are not benchmark medians. Nested profile counters
overlap their parent counters and must not be added across categories.
No source changes were committed or pushed.
