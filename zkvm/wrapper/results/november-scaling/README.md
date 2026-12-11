# Native-ZK scaling sweep and larger proof

See [the report](../../NOVEMBER_SCALING.md).

- `scaling.json`: modeled quadratic/cubic profiles at row logs 6, 10, 12,
  16, 20, and 24, for common and hypothetical per-stage domains.
- `rows-4096/proof-full.bin`, `rows-4096/proof-compact.bin`: two encodings
  of the same actual 4,096-row outer/inner fixture proof.
- `rows-4096/report.json`: measured size components and matching model.
- Logs record all 23 tests, proof generation, verification of both formats,
  and rejection under the wrong expected profile.
- `validation.json` records observed results and limitations.
- `manifest.json` hashes artifacts and source trees, including the adapter
  parameter file supplying the actual target geometry.

Only the 4,096-row fixture was executed. The `2^24` dimensions are modeled,
and the shrinking-domain schedule is hypothetical. These artifacts do not
establish the full wrapper's security or target communication.
