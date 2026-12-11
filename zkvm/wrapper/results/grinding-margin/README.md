# Fixed-storage grinding experiment

This experiment increases grinding while retaining the source and mask domains
of `latency-size-experiment`. The selected schedule uses fold/query grinding
24/26, switch queries `[26,13,9]`, seven final queries and seven mask queries.
The initial source codewords remain 3 GiB. Initial/mask log blowup remains 3/12.

`grinding-margin-experiment` is an explicit adapter feature that includes the
latency experiment feature and selects its own profile name and PCS domain.
Selecting only `latency-size-experiment` reproduces the prior profile; selecting
neither reproduces the original default.

## Search

`size_sweep --grinding-refine` searches 72 schedules: fold bits 20 through 28
and query bits 21 through 28, with every other shape parameter fixed. Of these,
54 pass the implemented conditional security and geometry checks. The selector
chooses minimum expected nonce work among schedules projecting at most 126 KiB,
breaking ties by smaller expected bytes and then smaller fold grinding.
The selected expectation is about 124.86 KiB. An expected margin is not a
worst-case guarantee.

From the Monad repository root:

```powershell
cargo run --release --locked --manifest-path zkvm/wrapper/adapter/Cargo.toml --bin size_sweep -- --grinding-refine > zkvm/wrapper/results/grinding-margin/sweep.jsonl
python zkvm/wrapper/results/grinding-margin/select_schedule.py
```

`sweep.jsonl`, `frontier.json` and `selected.json` retain all attempts, rejection
reasons, the selection rule and exact chosen projection. The source overlay
pins the sweep implementation and complete selected prover parameters.

## Full run and provenance

The remote cache is `~/.cache/zisk-wrapper-grinding-margin` on Peach. The run
holds the existing host benchmark lock, pins proof execution to CPU 0, generates
two fresh proofs sequentially, and verifies compact and paired full encodings
in a directory containing only public material. It replays the previous latency
profile with both its frozen binary and a rebuilt latency-profile binary, and
checks cross-profile rejection in both directions. The default profile is
also covered by local adapter tests.

- `snapshot.py`, `source-overlay.tar.gz`, `source-files.sha256`, `archive.sha256`:
  exact source overlay against the previous latency experiment.
- `audit-sources.py`, `source-audit.json`: local reconciliation against the
  original 793-file manifests and the previous overlay.
- `run-peach.sh`: tests, builds, input receipt checks, proofs, verification,
  rejection checks and independent byte audits.
- `export-peach.sh`: remote source audit and result export.
- `windows-tests.log`, `windows-default-tests.log`: local candidate/default tests.
- `hypercat-test.log`, `outer-test.log`, `baseline-test.log`, `adapter-test.log`:
  Linux tests of the unchanged backend, prior profile and selected profile.
- `prove-report.json`, `prove.time`, `profile-0.json`, `profile-1.json`: size,
  timing, peak RSS and nested diagnostic counters.
- `verify-and-test-0.*`, `verify-1.*`, `verify-full-0.*`, `verify-full-1.*`:
  separate-process public verification and rejection receipts.
- `frozen-baseline.*`, `rebuilt-baseline.*`, `wrong-profile.log`,
  `wrong-baseline-profile.log`: prior latency-profile replay and profile separation.
- `audit_wire.py`, `wire-audit.json`, `compare_pairs.py`, `pair-audit.json`:
  complete byte accounting and paired full/compact comparison; not verifiers.
- `summarize.py`, `summary.json`: receipt reconciliation and projection checks.
- `host.txt`, `binaries.sha256`, `remote-audit.json`, `report-files.sha256`:
  execution and transfer provenance.

Replay `bash incoming/run-peach.sh` from the remote cache after copying the
recorded incoming bundle, then `bash incoming/export-peach.sh` after success.
Run `summarize.py` locally after downloading and hash-checking the records.
Fresh run directories preserve previous proofs and results.

These are internally profiled wrapper calls with a supplied accepted ZisK
proof/witness, not benchmark medians or complete L2 batch latency. The security
scope is the conditional 100-bit comparison profile, with the existing
full-rate agreement conjecture and interactive/HV qualifications.
