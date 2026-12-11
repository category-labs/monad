# November two-stage prototype: implemented and replayed

The isolated implementation lives in Hypercat at
`exploration/november-zk-iop`. It runs a two-variable masked fold, a code
switch carrying the complete folded witness, and a terminal blind. These are
two committed code stages, not two successive fold/switch iterations.

The application interface contains 32 main and eight private auxiliary
extension-field elements. The auxiliary data is separate from all structured
sumcheck masks and encoding randomness. The verifier consumes only a public
linear relation, roots, proof messages, and authenticated rows.

The default proof was generated, encoded, decoded, and accepted by a verifier
in a fresh process. The independent prover and verifier replay digests match:

    a4fb0ac157d9c330bb62c9199dfdb30ab99598e8a69fdfe5f8dce6243cf45248

| Item | Result |
| --- | ---: |
| Proof | 172,656 bytes / 168.6094 KiB |
| Public statement | 704 bytes |
| Domain rows per code | 2,048 |
| Queries per stage | 144 |
| Source / terminal strict degree bounds | 156 / 302 |
| Capacity conjecture | None |
| Grinding | None |
| Conservative interactive event union | 101.1167 bits |

This proof size is for a small reference instance with individual Merkle
paths, not an estimate for the full ZisK wrapper. Sibling digests alone account
for 152,064 bytes. The prototype prioritizes a reviewable protocol boundary;
compact multiproofs and production-size tuning are not implemented.

## What was checked

All nine tests passed:

- RS/FFT codewords agree with direct generator evaluation.
- The two-variable structured mask has the expected rank five at all 16
  tested challenge pairs.
- The full ideal-oracle field view has randomness rank 35 at two fixed coin
  schedules. Appending all 39 statement-preserving witness directions leaves
  that rank unchanged, including every private auxiliary direction.
- An intentionally invalid auxiliary-as-mask layout increases rank, detecting
  the disclosure the new interface is meant to prevent.
- Independent prover/verifier replay and canonical codec round trips agree.
- Changes at 13 proof boundaries, the public auxiliary covector, and the
  public claim are rejected.
- Noncanonical field encodings, truncation, trailing bytes, and parameter
  mismatches are rejected.
- Fresh randomness changes the roots and transcript while preserving the
  public scalar claim.
- All seven random-transition groups appear in the event ledger.

The finite rank checks are regression evidence, not a universal ZK proof.
The protocol specialization follows the November paper's structured-mask,
private OOD, and fresh-output composition arguments. The detailed encoding,
chronology, local bounds, and remaining obligations are in Hypercat's
`exploration/november-zk-iop/README.md`.

The 101.1167-bit number belongs to the interactive proximity-relation event
ledger. It excludes a completed Fiat-Shamir/Merkle compilation argument and
the private randomness-expansion assumption. It must not be reported as a
certified security level for the emitted proof or the application wrapper.

## Artifacts and reproduction

`results/november-two-stage/` contains the public statement, proof, event
report, standalone-verifier log, test log, validation summary, and source
hash manifest. From the Hypercat repository:

```powershell
cargo test --release --manifest-path exploration/november-zk-iop/Cargo.toml -- --nocapture
cargo run --release --manifest-path exploration/november-zk-iop/Cargo.toml -- prove OUTPUT_DIRECTORY
cargo run --release --manifest-path exploration/november-zk-iop/Cargo.toml -- verify OUTPUT_DIRECTORY
```

Proof generation samples fresh OS entropy, so regenerated roots and replay
digests differ. The fixed-shape byte counts remain the same. `Cargo.lock`
pins the prototype's dependency resolution. Building the existing Hypercat
dependency emits pre-existing warnings; the prototype tests pass.

## Next milestone

Extend the reference to repeated fold/switch stages, carrying an explicitly
typed auxiliary layout through each stage. Then specify the outer private
common-point handoff against that layout. The 659-element application pool
must remain auxiliary witness data rather than structured sumcheck randomness.
An adapter retaining 8-byte initial sources requires a separate mixed-field
argument. The current wrapper and its production registration remain unchanged.
