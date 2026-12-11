# Fixed outer circuit and compact inner proof

See [the report](../../NOVEMBER_OUTER_COMPACT.md).

`proof-full.bin` and `proof-compact.bin` encode the same complete experimental
outer/inner proof. `report.json` gives exact byte components and the inner-only
interactive ledger. Logs record proving, all 20 tests, and separate-process
verification of both formats. `validation.json` records the scope of observed
checks; `manifest.json` hashes the artifacts and relevant source trees.

The circuit has 64 rows, three witness tables, and 141 private mask elements.
The proof is not an execution of the full ZisK wrapper. Fresh private seeds
are not included in these artifacts.
