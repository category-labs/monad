# Accepted prover profile records

See [PROFILING.md](../../PROFILING.md) for the measured bottlenecks and next
implementation recommendation. The two profiled proofs both passed the
accepted uninstrumented verifier.

- [summary.json](summary.json) derives mean timings and shares from the two
  profiles and records the root audit. Nested details overlap their parents.
- [profile-0.json](profile-0.json) and [profile-1.json](profile-1.json) contain
  raw HyperPlonk and WHIR timer values and call counts.
- [prove-report.json](prove-report.json) records proof sizes and stage times.
- [perf-self.txt](perf-self.txt), [perf-source.txt](perf-source.txt) and
  [perf-callers.txt](perf-callers.txt) contain aggregate cycle-sampling results.
- [perf-stats.txt](perf-stats.txt) and [perf-events.txt](perf-events.txt)
  record sample counts and event configuration.
- [verify-and-test-0.json](verify-and-test-0.json) and
  [verify-1.json](verify-1.json) establish separate public-only verification
  by the original uninstrumented binary.
- [ledger.json](ledger.json) is byte-identical to the Phase 3 security ledger.

[source-delta.json](source-delta.json) identifies the three changed files
relative to the accepted baseline. Source manifests, build/host provenance,
CPU policy, binary hashes and exact shell scripts preserve the measured
configuration. [report-files.sha256](report-files.sha256) binds the 26
exported records; `summary.json` is derived locally after their validation.

All runs were serial. The profiles are two individual calls, not benchmark
medians. Internal timers cover the prover call; `perf` additionally covers
preprocessing and teardown. Do not sum nested counters or compare inclusive
caller percentages to flat self percentages as if they shared accounting.

Raw `perf.data`, proof binaries, input statements, witnesses and private
receipts remain on Peach. Only aggregate profiling and public provenance
were exported. The scripts are records of the private-cache execution;
the general invocation is documented in `PROFILING.md`.
