# Generate the private raw Circom witness

Run from the repository root on the Linux host that built the pinned
`FinalCompressed` witness library:

```sh
python -B -m zkvm.wrapper.tools.raw_witness \
  vadcop_final_compressed.so vadcop_final_compressed.dat \
  vadcop_final_compressed.r1cs circuit-artifacts.json \
  /private/cache/extracted/report.json \
  /private/cache/extracted/generator-input.bin \
  /private/cache/raw-witness.bin
```

The circuit manifest comes from the same frontend export. Give it lowercase
SHA-256 strings under `library_sha256`, `dat_sha256`, and `r1cs_sha256`.
Keep the compiler and helper version and hashes in the export provenance.
Load only the trusted shared library from that export.

The runner obtains the expected input count directly from the generated
`get_main_input_signal_no()` export in the Linux C++ shared library. It checks
the private verification receipt, the input digest, exact byte length, and
canonical Goldilocks encoding before passing the buffer to `getWitness`.
After generation, it matches the returned wire count and the 68 public
outputs against the pinned R1CS header and input. It writes a new owner-only
file of canonical little-endian u64 words in original R1CS wire order. The
runner canonicalizes lazy private wire values returned by Circom. It
requires exact canonical values for the constant and public wires and
for every input word. Keep the output with the proof and generator input
in the private fixture cache.

The runner compares the Circom `.dat` witness-to-signal map with the
R1CS wire-to-label section. The generated `get_main_input_signal_start()`
symbol identifies the first signal filled by `getWitness`, which receives
the verified leaf flag. `leaf_flag_signal_label` records that signal ID and
`leaf_flag_wires` lists its raw witness wire indices. An empty list means
the input signal has no direct entry in those maps. Every listed wire must
hold the exact value 1.

The pinned helper's `Fr_neg(0)` returns the modulus, and `getWitness` copies
the generated signal value directly. A generated Main recursive circuit
assigns `Fr_neg` results directly to signal slots. The runner subtracts the
modulus once where needed, after FFI returns and only on private witness
wires. [Goldilocks arithmetic helper](https://github.com/0xPolygonHermez/pil2-proofman/blob/8db05c95d94d40ddb08547afc6b96d36a541a869/setup/circom/fr.hpp#L329), [witness accessor](https://github.com/0xPolygonHermez/pil2-proofman/blob/8db05c95d94d40ddb08547afc6b96d36a541a869/setup/circom/calcwit.hpp#L61).

Keep the stdout report private. It records the number of normalized private
wires and marks semantic validation as false.
