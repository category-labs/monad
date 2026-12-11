# Repeated-stage reference run

See [the implementation report](../../NOVEMBER_MULTISTAGE_PROTOTYPE.md).

- `statement.bin`: explicit public common-point claims, 53,204 bytes.
- `proof.bin`: two fold/switch iterations and terminal blind, 234,592 bytes.
- `report.json`: layout, 13 interactive events, proof component accounting.
- `prover.log` and `standalone-verifier.log`: matching replay digests.
- `tests.log`: all 15 release tests and both privacy rank schedules.
- `validation.json`: observed verification results and their scope.
- `manifest.json`: artifact/source hashes and repository revisions.

The files contain no private entropy seed. Application data in this fixture
is deliberately synthetic. Neither this run nor its interactive error ledger
certifies the production wrapper or compiled proof security.
