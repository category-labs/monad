# Compression integration records

These records cover the fold-16 compression profile with source groups `[3,5]`.
The public circuit, source ZisK proof and witness are the same as in
`../first-message-full/`. The PCS parameters, registered fixed roots and
verification package identity change.

`run-peach.sh` holds the existing host lock, builds and tests the pinned source,
checks the accepted input receipts, generates two proofs sequentially on CPU 0,
and verifies them in separate processes using only the registered public files.
The first verification runs the rejection suite. Both old/new profile cross-checks
must reject. No other benchmark runs concurrently.

- `source-overlay.tar.gz`, `source-files.sha256` and `source-audit.json` pin the
  measured source overlay relative to the accepted Phase 3 base. The source
  audit covers all 793 original source files. Four files newly listed in this
  overlay already existed in the base; they are not new modules.
- `hypercat-test.log`, `adapter-test.log`, `format.log`, `build.log` and
  `default-check.log` record Linux validation. `windows-adapter-test.log`
  records the 23-test Windows adapter suite.
- `prove-report.json`, `profile-0.json`, `profile-1.json` and `prove.time`
  record full proof calls, stage timings and process peak RSS.
- `verify-and-test-0.json`, `verify-1.json` and their logs/times record
  verification with the new public-only compression verifier. They do not
  assert acceptance by the old pinned verifier.
- `cross-profile-old.log` and `cross-profile-new.log` record intentional
  rejection across registration/profile versions.
- `wire-audit.json` counts all bytes using `../communication/audit_wire.py`.
  The outer proof prefix remains 10,024 bytes; the application framing and
  statement contribute 269 bytes. The auditor does not verify cryptography.
- `summarize.py` checks matching package IDs, sizes, ledgers and acceptance
  receipts and writes `summary.json`.
- `host.txt`, `binaries.sha256`, the transfer manifest `report-files.sha256`
  and `remote-audit.json` preserve provenance. `reports.tar.gz` is the
  original exported report bundle.

The remote cache is `~/.cache/zisk-wrapper-communication-full` on Peach.
Proof binaries and private witness material remain there.
Only public metadata and aggregate profiles are exported. Timings exclude
source ZisK proof generation. Two calls are not benchmark medians. Cold
process time includes preprocessing; per-proof timing excludes it.

No commits or pushes were made.

`post-measurement-doc-fix.json` records a subsequent one-line doc-comment
correction from “one to three” to “one to five” columns. No executable code
changed. The archived overlay and source audit describe the exact measured
build, before that documentation correction.
`post-measurement-format-fix.json` records import ordering in the codec test
module. This also leaves production executable code unchanged.
