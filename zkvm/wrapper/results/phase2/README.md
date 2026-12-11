# Phase 2 accepted relation

[relation.json](relation.json) records the actual compiled relation: 8,983,395
rows, a 2^24 domain, degree three, three witness columns, five fixed columns,
one instance column, and complete gate/copy validation on the Phase 1 fixture.
It includes per-family row counts, copy density and memory components.

[build-provenance.json](build-provenance.json) identifies the accepted binary,
toolchain, source manifests, tests and diagnostic run.
[adapter-source-tree.sha256](adapter-source-tree.sha256) binds the exact
adapter build inputs and registered public profile. Paths are relative to
a directory containing sibling `monad` and `hypercat` repositories.
[hypercat-source.json](hypercat-source.json) describes the dependency snapshot,
including existing local changes and the BLST source dependency.
[hypercat-source-tree.sha256](hypercat-source-tree.sha256) binds its files.

All of these files contain public circuit/build metadata. The raw witness,
application statement and their acceptance receipt remain in the private
cache on Peach. The relation digest is computed exclusively from arithmetic
rows, logical wire IDs and public placement; it does not depend on the witness.

See the [acceptance report](../../PHASE2_STATUS.md) for the checked claims and
their limits, and the [adapter guide](../../adapter/README.md) to reproduce.
