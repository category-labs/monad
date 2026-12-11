# AES grinding accounting and benchmark records

See [the accounting](../../AES_GRINDING_ACCOUNTING.md) and
[benchmark report](../../AES_GRINDING_BENCHMARK.md). This records the isolated
primitive experiment before [the default integration](../../AES_GRINDING_INTEGRATION.md).

- `accounting.py`, `accounting.json`: conditional query-budget envelope using
  the recorded grinding-margin ledger coefficient.
- `incoming.tar.gz`, `source-files.sha256`: exact Rust benchmark source and
  Cargo lockfile. The maintained prototype is in the adjacent Hypercat checkout
  at `exploration/aes-grinding-bench`.
- `run-peach.sh`: serialized tests and benchmarks under both project locks.
- `tests.log`, `windows-tests.log`, `build.log`: validation and build evidence.
- `*-controlled.jsonl`: seven fixed-work samples per backend.
- `blake3-control-after.jsonl`: ending control for temporal drift.
- `*-search.jsonl`: actual eight-event nonce searches and verification results.
- `key-setup.jsonl`: separate key-expansion measurement.
- `host.txt`, `binaries.sha256`, `report-files.sha256`, `reports.tar.gz`:
  host, binary and result-transfer identities.
- `summarize.py`, `summary.json`: equal-work stream checks and measurements.
- `initial-clz/`: preserved first implementation/results before replacing the
  per-candidate leading-zero test with an equivalent prepared mask.

The final remote cache is `~/.cache/zisk-wrapper-aes-grinding-mask` on Peach;
the initial run remains in `~/.cache/zisk-wrapper-aes-grinding`. Unpack the
incoming bundle into the final cache and run `bash run-peach.sh` to reproduce.
It builds with Rust 1.94.1, pins execution to CPU 0, and runs one benchmark
process at a time. Source hashes are checked both before and after the run.
Replay into a fresh directory if preserving an existing measurement.

After retrieving and hash-checking the reports, run `summarize.py` and
`accounting.py`. The calculations do not claim a full-system Fiat–Shamir theorem
or substitute sample statistics for a conservative proof-size bound.
