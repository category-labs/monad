# Verify and extract a Phase 1 proof fixture

Run this host utility on the machine with the private fixture. From the
repository root, pass the saved ZisK proof, independently sourced setup and
program keys, and the exact 209-byte L2 statement:

```sh
cargo run --release --locked --manifest-path zkvm/wrapper/tools/proof_fixture/Cargo.toml -- \
  fixture.proof vadcop_final.verkey.json expected-program-key.json \
  statement.bin /private/cache/extracted
```

Use the pinned ZisK `Proof::save` format, such as the file written by
`cargo-zisk prove --output`. Both key files must be JSON arrays of four
canonical Goldilocks limbs. Each limb can be a JSON integer or a decimal
string. The setup key is the trusted uncompressed Poseidon2
`vadcop_final.verkey.json`. Obtain the expected program key separately from
the authorized ELF and Poseidon2 program-key setup.

The tool loads the proof with the pinned SDK, requires an uncompressed
Poseidon2 leaf, and checks the exact 69 public words against the program key
and statement. It invokes the upstream verifier with both trusted keys.
Successful verification creates a new output directory. Its parent must
already exist and be private. On Unix the tool creates the directory with
owner-only permissions. The tool uses the SDK proof loader and is intended
for a locally generated fixture.

- `publics.bin` contains the 69 little-endian u64 public words, with the leaf
  flag first. It is the public-vector input to the [mapping checker](../README.md).
- `generator-input.bin` contains those same public words followed immediately
  by the STARK words. Keep this file private with the original proof and
  witness artifacts.
- `report.json` records the upstream verification result, word counts,
  SDK revision, and SHA-256 hashes of the input and output files. The digest
  of the saved proof covers the private snapshot consumed by the SDK. Keep
  this receipt private with the proof. The [raw witness runner](../raw_witness/README.md)
  uses it to check the generator input before calling Circom.

The checked-in lockfile was resolved from the pinned ZisK workspace
lockfile. Preserve the input files and the lockfile with the fixture
provenance. The expected keys and statement must come from independent
sources for the verification to establish the intended claim.
