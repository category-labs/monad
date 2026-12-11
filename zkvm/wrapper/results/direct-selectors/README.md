# Direct-selector integration records

This run builds the direct-selector Hypercat mode against the accepted compact
source base. It generates two sequential complete wrapper proofs on CPU 0 and
verifies them in a separate directory containing only public registration files
and submissions. A host lock excludes concurrent wrapper benchmarks.

The new outer tags are HZG3 (full) and HZG4 (compact). Both encode the same new
protocol, with three witness source polynomials, five private claims and no
fixed-selector PCS claims. The ten-claim capacity and prior query schedule are
retained. Full encodings are paired measurement controls, not required advice.

- `snapshot.py`, `source-overlay.tar.gz`, `source-files.sha256`, `archive.sha256`:
  exact source overlay. The base manifests cover all 793 original source files.
- `audit-sources.py`, `source-audit.json`: local source/overlay reconciliation.
- `run-peach.sh`: tests, build, accepted-input receipt checks, two proofs,
  public-only verification and rejection checks, plus full-format controls.
- `export-peach.sh`, `remote-audit.json`: remote source audit and result export.
- `hypercat-test.log`, `outer-test.log`, `adapter-test.log`: Linux checks;
  `windows-outer-tests.log`: Windows outer/direct-selector tests.
- `prove-report.json`, `profile-0.json`, `profile-1.json`, `prove.time`:
  proof sizes, internally profiled timings and process peak RSS.
- `verify-and-test-0.*`, `verify-1.*`: compact verification; the first includes
  rejection checks. `verify-full-0.*`, `verify-full-1.*`, `verify-full-new.*`:
  the new verifier checking paired full encodings.
- `frozen-baseline.*`: the previous frozen verifier checking its original
  compact proof and registration. It does not verify the changed protocol.
- `audit_wire.py`, `wire-audit.json`: full byte accounting for all four encodings.
- `compare_pairs.py`, `pair-audit.json`: structural agreement between full and
  compact forms. These scripts count/compare fields; they are not verifiers.
- `summarize.py`, `summary.json`: cross-check receipts, exact wire counts and
  numeric security bounds. Size differences against previous runs also include
  randomized Merkle path variation.
- `binaries.sha256`, `host.txt`, `report-files.sha256`, `reports.tar.gz`:
  execution and transfer provenance.

Remote cache: `~/.cache/zisk-wrapper-direct-selectors` on Peach. Input witness
and proof binaries remain on the host. Source ZisK proving is excluded from the
wrapper timings. Two internally profiled calls are not benchmark medians.
No commits or pushes were made.
