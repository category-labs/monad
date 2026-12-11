# Public-selector evaluator experiment

This experiment adds a direct evaluator and a public-circuit probe. It does not
modify the wrapper proof protocol. See [the report](../../PUBLIC_SELECTORS.md).

The source base is the accepted `compact-values` remote tree, checked against
its 28-file source overlay manifest. `source-overlay.tar.gz` adds the evaluator
and probe and registers the module in `lib.rs`. `source-files.sha256` pins those
three files. The unchanged base and original full-source manifests are recorded
in the compact-values experiment. No unrelated local Hypercat edits were copied.

`run-peach.sh` checks hashes, holds the existing exclusive benchmark lock, runs
formatting and all adapter library tests, builds the release probe, and measures
it pinned to CPU 0. The probe checks the pinned public R1CS and relation identities.
It does not load witnesses or proofs. The remote directory is
`~/.cache/zisk-wrapper-public-selectors`.

- `probe.json`: graph structure, retained storage, compilation time, all 128
  evaluation timings, three dense cross-check timings and public-value hashes.
- `probe.log`, `probe.time`: progress, elapsed process time and peak RSS.
- `test.log`, `build.log`, `format.log`: final-source validation.
- `binary.sha256`, `host.txt`: executable identity and host/toolchain details.
- `source-check.log`, `base-source-check.log`: source overlay validation.
- `report-files.sha256`, `reports.tar.gz`: transferred result integrity.
- `summarize.py`, `summary.json`: verified records and selector payload accounting
  from the two prior compact proofs. Remainders are explicitly marked as
  subtraction-only estimates, not new proof sizes.

Run `python summarize.py` to verify and reproduce the summary. It also checks
that the local experiment sources still match the measured overlay. `snapshot.py`
is for deliberately creating a new overlay; running it changes the source record.
