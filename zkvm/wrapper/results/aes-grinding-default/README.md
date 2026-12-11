# Default AES grinding integration records

The wrapper's default `aes-grinding` feature selects transcript-keyed AES-256
and the fixed-storage 24/26-bit schedule. The registered profile is
`monad-zisk-conditional-full-rate-direct-selectors-aes256-v1`.
The [accounting](../../AES_GRINDING_ACCOUNTING.md) remains conditional on the
classical ideal-cipher/ideal-transcript model and inherited compiler premises.

The source overlay adds the validated VAES-256/AES-NI kernels, an independent
RustCrypto checker and fallback, and a transcript type that binds the predicate.
It generalizes the Goldilocks codec over the transcript type without changing
its bytes. Legacy BLAKE3 transcript types retain their predicate and framing.

The remote cache is `~/.cache/zisk-wrapper-aes-default` on Peach. The archived
`incoming.tar.gz` includes the exact overlay and execution scripts. The scripts
copy the accepted grinding-margin source snapshot, check its complete baseline
manifest, then apply and check this overlay. Do not substitute a Git commit for
the pinned sources: both local checkouts contain existing work.

From that remote cache, unpack `incoming.tar.gz`, run
`bash incoming/run-peach.sh`, then `bash incoming/export-peach.sh`.
The runner holds both shared benchmark locks and executes every test, proof
and verification sequentially. Proving and verification run on CPU 0.
It preserves the accepted private Phase 1 inputs in their existing cache and
exports receipts rather than raw witness data.

The workflow generates two independent proofs, verifies their compact/full
encodings in separate public-only processes, runs rejection checks, replays
the BLAKE3 baseline with frozen/rebuilt binaries, and checks profile rejection
in both directions. A default AES verifier is deliberately not a legacy-profile
dispatcher; replay uses `--no-default-features --features grinding-margin-experiment`.

Records include:

- `source-overlay.tar.gz`, `source-files.sha256`, `baseline-files.sha256`,
  `archive.sha256`, `snapshot.py`, `source-audit.json`: source provenance.
- `run-peach.sh`, `export-peach.sh`: complete commands and receipt checks.
- `crypto-test.log`, `hypercat-test.log`, `outer-test.log`, `adapter-test.log`,
  `baseline-test.log`: Linux validation.
- `windows-*.log`: local default and legacy-profile tests.
- `prove-report.json`, `prove.time`, `profile-*.json`: complete proving
  measurements, memory and nested grinding timers.
- `verify*.json`, `frozen-baseline.json`, `rebuilt-baseline.json`,
  `wrong*-profile.log`: public verification and registration checks.
- `audit_wire.py`, `compare_pairs.py`, `wire-audit.json`, `pair-audit.json`:
  independent byte accounting and paired-encoding comparison.
- `summarize.py`, `summary.json`: reconciliation with the BLAKE3 comparison.
- `host.txt`, `binaries.sha256`, `remote-audit.json`, `report-files.sha256`:
  execution and transfer identities.

After retrieving and checking the report hashes, run `python summarize.py`.
Proof samples use different transcript keys, nonces and randomness. Their
timings measure the integrated path; equal-work primitive throughput is in
the [separate benchmark](../../AES_GRINDING_BENCHMARK.md).
