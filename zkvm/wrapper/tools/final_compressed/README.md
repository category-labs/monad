# Export the FinalCompressed frontend

Use ProofMan revision `8db05c95d94d40ddb08547afc6b96d36a541a869` in a
separate checkout. Apply the export patch and build the host CLI with the
locked dependency set:

```sh
git -C /path/to/proofman apply /absolute/path/to/proofman-frontend-only.patch
cargo build --release --locked --manifest-path /path/to/proofman/Cargo.toml \
  -p pil2-stark-setup --bin proofman-setup
```

From the Monad repository root, pass the patched binary, its source
checkout, and the matching uncompressed Poseidon2 proving key:

```sh
python -B zkvm/wrapper/tools/final_compressed/export_frontend.py \
  /path/to/proofman/target/release/proofman-setup /path/to/proofman \
  /private/cache/setup/provingKey /private/cache/final-compressed
```

The script creates a fresh directory and copies the four uncompressed
setup metadata files that determine the generated verifier. ProofMan then
exports the Circom sources, extended R1CS, generated C++, witness data, and
witness library. The patch stops the standalone command before
`plonk2pil` and preserves the wait for witness library generation.

`circuit-artifacts.json` records the input and generated artifact hashes,
the binary and Circom compiler identities, and the exact source diff
written alongside it. Pass this manifest to the [raw witness runner](../raw_witness/README.md).
Run the [census](../README.md) on the exported R1CS.
