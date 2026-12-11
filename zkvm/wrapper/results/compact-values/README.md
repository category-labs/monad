# Compact fresh-value records

This run keeps the accepted compression profile and changes only the proof
encoding. Each proof call emits a compact submission and a full-format control
from the same proof object. The full controls are measurement artifacts, not
additional data required by a compact submission.

`run-peach.sh` holds the existing host lock and runs all work sequentially.
It checks input receipts, source hashes, WHIR and outer-proof tests, adapter
tests, formatting and builds before generating two proofs on CPU 0. The new
verifier checks both compact submissions with registered public material only;
the first also runs the rejection suite. The frozen compression verifier checks
both full controls. The new verifier additionally checks one full control.

- `source-overlay.tar.gz`, `source-files.sha256` and `source-audit.json` pin
  the exact measured source relative to the accepted Phase 3 base. The audit
  covers all 793 original source files. Files newly listed in an overlay
  already existed in the original source tree unless explicitly noted.
- `hypercat-test.log`, `outer-test.log`, `adapter-test.log`, `format.log`,
  `build.log` and `default-check.log` record Linux validation.
- `windows-adapter-test.log` records the final 23-test Windows adapter run.
- `prove-report.json`, the two internal profiles and `prove.time` record full
  proof timings, both wire lengths and peak memory. Reference serialization
  has a separate timing field.
- `verify-and-test-0.json` and `verify-1.json` record compact verification.
  `verify-full-0.json` and `verify-full-1.json` record acceptance by the frozen
  verifier; `verify-full-new.json` records new-verifier full-format acceptance.
- `audit_wire.py` counts the pinned outer prefix and all PCS wire fields for
  both versions. It does not verify cryptography or output field values.
- `compare_pairs.py` checks equal outer data, equal nonfresh PCS data and
  authentication siblings, omitted fresh-mask arrays, retained fresh-main
  values in order, and exact byte differences. The actual transcript-derived
  omission positions and authentication are checked by the verifier, not this
  structural audit. `pair-audit.json` records its result.
- `summarize.py` reconciles all paired sizes, hashes, package IDs and verifier
  receipts and checks that the security ledger matches the preceding profile.
- `report-files.sha256`, `reports.tar.gz`, `binaries.sha256`, `host.txt` and
  `remote-audit.json` preserve transfer and execution provenance.

The remote cache is `~/.cache/zisk-wrapper-compact-values` on Peach. Proof
binaries and private witness material remain there. Timings exclude source
ZisK proving; two sequential calls are not benchmark medians. Cold process
time includes preprocessing. No commits or pushes were made.
