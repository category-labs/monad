# Latency-size profile experiment

The `latency-size-experiment` adapter feature selects the three-source,
five-claim schedule projected at 134.65 KiB. It uses initial log blowup 3,
mask log blowup 12, fold/query grinding 20/21, round queries `[28,14,11]`,
twelve final queries and seven mask queries. The profile name and PCS domain
are distinct from the accepted default. No feature means the accepted default.

The run builds both variants, generates two sequential candidate proofs on
Peach CPU 0, and verifies compact and paired full encodings using only public
registration material. It holds the existing host benchmark lock throughout.
The archived baseline binary and rebuilt default binary replay the accepted
baseline proof. Each profile rejects the other profile's registration.

The computation proves the same accepted ZisK verifier relation and supplied
witness. Source ZisK proving is excluded. Timings are internally profiled proof
calls, not benchmark medians or complete L2 batch measurements.

## Replay and provenance

- `snapshot.py`, `source-overlay.tar.gz`, `source-files.sha256`, `archive.sha256`
  pin the changed sources against the accepted source base.
- `audit-sources.py`, `source-audit.json` reconcile local sources with the
  793-file original source manifests and the accepted direct-selector overlay.
- `run-peach.sh` runs tests, builds both variants, validates input receipts,
  generates proofs, checks public verification and rejection, and audits bytes.
- `export-peach.sh` checks the remote source tree and exports receipts and logs.
- `windows-tests.log`, `windows-profile-tests.log` record local adapter checks.
- `hypercat-test.log`, `outer-test.log`, `adapter-test.log`, `baseline-test.log`
  record Linux checks. Build logs record their exact feature selections.
- `prove-report.json`, `prove.time`, `profile-0.json`, `profile-1.json` record
  proof size, elapsed time, peak RSS and nested diagnostic counters. Fold/query
  nonce timers wrap whole searches and are absent from nonprofiling builds.
- `verify-and-test-0.*`, `verify-1.*`, `verify-full-0.*`, `verify-full-1.*`
  record separate-process verification; the first includes rejection checks.
- `frozen-baseline.*`, `rebuilt-baseline.*`, `wrong-profile.log`,
  `wrong-baseline-profile.log` record baseline replay and profile separation.
- `audit_wire.py`, `wire-audit.json`, `compare_pairs.py`, `pair-audit.json`
  account for complete bytes and compare paired encodings. They are byte
  auditors, not cryptographic verifiers.
- `summarize.py`, `summary.json` reconcile all receipts and the prior projection.
- `binaries.sha256`, `host.txt`, `remote-audit.json`, `report-files.sha256`
  identify the binaries, execution environment and exported results.

The remote cache is `~/.cache/zisk-wrapper-latency-size`. It is separate from
`~/.cache/zisk-wrapper-direct-selectors`, whose proofs and binary are preserved.
Run `bash incoming/run-peach.sh` from the experiment cache after copying the
recorded incoming bundle; run `bash incoming/export-peach.sh` after successful
completion. A replay creates fresh run directories. Run the local
`summarize.py` after downloading and hash-checking the exported records.

The security ledger remains the conditional 100-bit comparison model,
including its full-rate agreement conjecture and interactive/HV qualifications.
The experiment does not implement the planned 128-bit security profile.
