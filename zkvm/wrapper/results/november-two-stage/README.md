# Two-stage prototype run

See [the implementation report](../../NOVEMBER_TWO_STAGE_PROTOTYPE.md).

- `statement.bin`: canonical public statement, 704 bytes.
- `proof.bin`: canonical proof, 172,656 bytes; contains individual Merkle paths.
- `report.json`: executable geometry and all seven local event bounds.
- `standalone-verifier.log`: fresh-process verification and replay digest.
- `tests.log`: nine tests, including the full-view rank and negative control.
- `validation.json`: observed checks and their scope.
- `manifest.json`: hashes of artifacts and implementation sources.

The source is `C:/Users/peter/repo/hypercat/exploration/november-zk-iop`.
The artifacts contain no secret seed. This is an isolated reference IOPP core;
the full wrapper has not been migrated, and the reported interactive bound is
not a certification of the compiled proof's security.
