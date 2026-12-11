# First-sumcheck message reduction records

[FIRST_MESSAGE_REDUCTION.md](../../FIRST_MESSAGE_REDUCTION.md) gives the
polynomial transformation, identity-skip justification and complete-run result.

Both complete proofs passed the unchanged verifier. Mean proving time was
157.419 seconds, versus 174.099 seconds in the preceding integration.

The isolated actual-index harness checked all seven coefficient slots in all
26 rounds. Copy-message times were 25.086 seconds for the original expansion,
13.592 seconds for the balanced dense kernel, and 8.446 seconds with public
identity skips. It skipped 24,265,486 pair evaluations. This harness uses a
deterministic synthetic witness and challenges with the production mask
schedule; it does not include gate composition or generate a proof.

- `actual.jsonl` records all three timings, shared folding time and skipped
  pair counts per round. `actual.time` also includes mapping/table preparation.
- `prove-report.json`, `profile-0.json`, `profile-1.json`, and `prove.time`
  record full wrapper calls, stage timings, proof sizes and peak RSS.
- `verify-and-test-0.json` and `verify-1.json` record public-only verification
  by the original accepted binary. The first also runs the rejection suite.
- `summary.json`, derived by `python summarize.py`, compares full calls with
  the preceding flattened-variable optimization and the original baseline.
  It subtracts the new nested gate counter from first-message time to report
  the permutation component. The previous profile did not split these costs.
- `source-overlay.tar.gz` and `source-files.sha256` preserve the 22-file
  measured overlay. Local and remote audits check all 793 original profile
  source files. The overlay audit also records the delta from the preceding
  overlay; `profiling.rs` is new to that overlay but already existed in the
  baseline source tree.
- `host.txt`, executable/input hashes, and build/test logs preserve provenance.
  `report-files.sha256` binds exported records to the transfer manifest;
  `reports.tar.gz` is the original transfer bundle.

`run-peach.sh` records the sequence: tests and builds, the isolated comparison,
two full proofs, and original-verifier checks. It holds the existing Phase 3
host lock and runs all benchmarks and proofs serially on CPU 0. Full proving
starts only after the candidate matches every round and improves total time
over both the reference and the balanced dense candidate. Internal timers
are enabled; no CPU sampler runs.

The cache is `~/.cache/zisk-wrapper-first-message-full` on Peach. Its source
base was copied from the preceding accepted run before applying the overlay.
Witnesses, private receipts and proof binaries remain on that host. Timings
exclude generating the underlying ZisK proof. Two proof calls are not
benchmark medians. Nested counters overlap their parents.

The security ledger and proof format are unchanged. New fixed commitments
randomize the package identity, so verification uses the new manifest digest.
Nothing was committed or pushed.
