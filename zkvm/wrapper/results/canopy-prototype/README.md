# Verified standalone cap-opening baseline

The prototype works, but this standalone construction misses the communication
target. The best of the four tested full-size configurations adds 413.86 KiB
of cap-protocol data. Its projected wrapper submission is 503.19 KiB, compared
with the accepted 124.20–124.70 KiB baseline.

These are actual serialized cap proofs over random prehashed leaf fixtures
with the wrapper's fourteen tree shapes. They are not integrated Zisk proofs.
The complete wrapper sizes below retain the accepted first submission's
67,472 non-path bytes and add the measured bottom paths and cap protocol.
The projection retains existing wrapper framing and adds the prototype's
framing conservatively; an integrated codec could remove some duplicated
metadata. That small difference does not affect the conclusion.

| Retained bottom height | Cap PCS bytes | Net added cap protocol | Projected wrapper |
|---|---:|---:|---:|
| 2 | 493,735 | 482.33 KiB | 556.03 KiB |
| 3 | 470,023 | 459.17 KiB | 536.78 KiB |
| 4 | 463,655 | 452.96 KiB | 534.47 KiB |
| 6 | 423,618 | 413.86 KiB | 503.19 KiB |

At height four the earlier budget allowed 18.49 KiB of added data for a
100 KiB wrapper. This implementation requires 452.96 KiB. The budget model
was a threshold for the missing protocol, not a forecast of its size.

## Construction and measured bottleneck

Each cap digest becomes five injectively encoded Goldilocks elements. Each
tree has its own grouped commitment containing those five polynomial columns.
The implementation pads smaller cap vectors to the largest cap dimension,
because the existing grouped PCS requires a common dimension. All fourteen
commitments precede fixture query sampling. The fixture's chronology is
explicitly simpler than the outer wrapper's interleaved commitment schedule.

The verifier reconstructs cap entries from deduplicated bottom paths. Boolean
evaluation points select their message coordinates. Hypercat's existing
grouped hiding PCS proves all 625 limb claims in a single proof over seventy
polynomials. The private masks use OS entropy. Queries are transcript-derived;
the implementation does not transmit prover-selected indices.

Every full-size run sends exactly 245 KiB of values in the cap proof's first
query stage:

    14 commitments * 5 limbs * 28 queries * 16 field values * 8 bytes
      = 250,880 bytes.

The cap height does not change this term. Padding also increases the trees
used to authenticate the smaller inputs. At height six, the first stage adds
another 122.94 KiB of Merkle siblings. The remaining cap proof occupies
45.75 KiB. Thus these first-stage values and paths account for about 89% of
the compact cap PCS proof.

A two-B128-element digest encoding would reduce raw digest payload from
40 to 32 bytes, a 20% saving at equal query and folding geometry. It would
not remove this first-stage authentication cost. This experiment does not
justify switching fields as the next implementation step.

The next design should connect the cap reduction to the outer WHIR stages
and explicitly account for their shared recursive proof. It must avoid
paying this additional seventy-polynomial opening stage. A heterogeneous
layout can remove padding, but removing padding alone does not establish
that the initial opening values disappear. Model that exact transcript
before implementing another complete prover. The present result evaluates
this standalone construction, not a lower bound on Canopy or its authors'
integrated construction.

## Security scope

The profile retains conditional full-rate agreement and transcript-keyed AES
grinding at 24/26 bits. It searches transparent targets 105–116 and two
terminal dimensions, then checks the existing **hiding** ledger against a
104-bit cap target. The smallest projected full-format cap proof among
accepted candidates determines the profile. Compact encoding is measured
after proving; the search is bounded and is not an optimality claim.

The achieved cap coefficients range from 105.07 to 105.51 bits. Their
conditional union with the existing wrapper coefficient and a 128-bit
authentication term remains above 100 bits. The ledger already budgets
625 opening claims; this experiment adds no separate ad hoc claim-batching
challenge. These coefficient calculations still depend on the inherited
soundness and Fiat–Shamir premises.

The cap proof uses the existing hiding PCS, rather than revealing ordinary
WHIR linear combinations of hidden cap entries. A complete simulator and
soundness composition for replacing the outer wrapper's commitments remain
unproved. The prototype is not a production ZK wrapper.

## Validation and reproduction

All four full-size proofs and the smaller smoke proof passed:

- verification after encoding and decoding the compact proof;
- verification in a separate process using only the serialized packet;
- rejection after changing a cap root, leaf digest, bottom sibling, PCS
  payload, height, or parameter ID;
- rejection of truncation and trailing bytes.

The bottom-frontier test exhaustively checks every nonempty subset of an
eight-leaf tree at heights one and two, including exact frontier consumption.
The digest-encoding test checks all 256 basis bits and the all-ones boundary.
The Windows build check and Rust formatting check pass. Existing backend
warnings remain in the build logs.

[`wire-audit.json`](wire-audit.json) independently reconciles every serialized
byte and exposes the first-stage cost. It is a byte counter, not a second
cryptographic verifier. Run it with:

```powershell
python zkvm/wrapper/tools/canopy_audit.py `
  zkvm/wrapper/results/canopy-prototype/h2/proof.bin `
  zkvm/wrapper/results/canopy-prototype/h3/proof.bin `
  zkvm/wrapper/results/canopy-prototype/h4/proof.bin `
  zkvm/wrapper/results/canopy-prototype/h6/proof.bin
```

Build and run the prototype from the Monad repository root:

```sh
cargo build --release --locked --manifest-path zkvm/wrapper/adapter/Cargo.toml --bin canopy
cargo test --release --locked --manifest-path zkvm/wrapper/adapter/Cargo.toml --bin canopy
zkvm/wrapper/adapter/target/release/canopy prove 4 0 3 OUTPUT_DIRECTORY
zkvm/wrapper/adapter/target/release/canopy verify OUTPUT_DIRECTORY/proof.bin
```

Arguments after `prove` are bottom height, fixture scale, initial log inverse
rate, and output directory. Scale zero uses the actual tree shapes. The smoke
run uses height four and scale four. Use fresh output directories.

[`run-prototype.sh`](run-prototype.sh) records the Peach commands. It uses an
isolated copy of the accepted AES-default source snapshot and acquires both
existing benchmark locks before building or running. All five runs were
serial. Timing fields include fixture generation and have not been used to
make performance claims.

The archive hash is recorded in `archive.sha256`; proof hashes are in
`artifact-files.sha256` and each report. The tested prototype source overlay,
backend file hashes, binary hash, host information, build logs, and separate
verification receipts are retained here. The default wrapper and Hypercat
production sources were not changed by this experiment.
