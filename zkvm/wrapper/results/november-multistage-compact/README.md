# Exact compression of the saved 659-element fixture

See [the report](../../NOVEMBER_OUTER_COMPACT.md).

`proof-compact.bin` compresses the proof from `../november-multistage` without
changing the transcript. Its expanded bytes equal the original proof.
`statement.bin` is unchanged, so proof plus statement still totals 141,748
bytes. `report.json` records the proof components and original digest; the
verification log records acceptance in a separate process.

This fixture has synthetic claims. The actual outer integration is in
`../november-outer-compact` and uses a different, smaller mask pool.
