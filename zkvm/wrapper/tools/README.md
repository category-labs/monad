# Phase 1 artifact tools

Run the Python commands below from the repository root with Python 3.
The linked Rust utilities have their own build instructions.

Use the tools in this sequence after generating the pinned uncompressed
Poseidon2 proof. Keep the proof, generator input, raw witness, and private
receipts in the private artifact cache.

| Step | Tool | Result |
|---|---|---|
| 1 | [Verify and extract](proof_fixture/README.md) | Upstream verification against independent setup/program keys; exact public vector and private generator input. |
| 2 | [Check public mapping](#check-the-l2-statement-mapping) | All 69 public words agree with the expected key and 209-byte statement. |
| 3 | [Export the verifier frontend](final_compressed/README.md) | Matched Circom, extended R1CS, C++, data, and witness library. |
| 4 | [Count the circuit](#count-the-generated-circuit) | Ordinary constraints, linear-combination terms, and custom-gate histogram. |
| 5 | [Generate the raw witness](raw_witness/README.md) | Canonical private raw wires, matching compiler/R1CS maps, and flag-wire identity. |
| 6 | [Estimate rows and memory components](../FEASIBILITY.md) | Conservative three-column construction budget from the census. |
| 7 | [Project complete proof bytes](size_projection/README.md) | Explicit parameter scenarios using the Hypercat source ledger. |

The census and witness-generation checks do not validate custom-gate semantics.
The row and byte estimates are not compiled or serialized wrapper proofs.

The [Phase 2 adapter](../adapter/README.md) consumes these artifacts to
compile and validate the complete relation, including custom gates and copies.

The end-to-end fixture also uses the [pinned proof extractor](proof_fixture/README.md),
the [FinalCompressed frontend export](final_compressed/README.md), and the
[private raw witness runner](raw_witness/README.md).

## Check the L2 statement mapping

```sh
python zkvm/wrapper/tools/check_public_mapping.py statement.bin publics.bin expected-program-key.bin
```

- `statement.bin` contains the exact 209-byte application statement documented
  in the [source inventory](../INVENTORY.md).
- `publics.bin` contains the 69 public Goldilocks words extracted using the
  pinned ZisK SDK. Encode each word as an unsigned little-endian 64-bit value,
  starting with the leaf flag. Omit any wrapper, count prefix, and proof data.
- `expected-program-key.bin` contains the four program-key words from the
  independently authorized profile in the same encoding. Obtain these words
  independently of the public vector under test.

The check requires leaf flag 1, exact canonical field encodings, equality to
the expected program key, and equality to all 64 output slots. It zero-extends
the entire statement to 256 bytes before splitting it into little-endian
32-bit values. On success it prints a JSON report with
`cryptographic_verification: false`. Run upstream proof verification separately
against the independently pinned setup and program keys. A mismatch exits
with status 1 and a diagnostic on standard error.

## Count the generated circuit

```sh
python zkvm/wrapper/tools/r1cs_census.py vadcop_final_compressed.r1cs
```

The tool prints a JSON census of the Goldilocks R1CS header, ordinary
constraint count, custom-gate definitions and applications, and application
counts by template, parameters, and signal arity. For each ordinary A/B/C
linear-combination position it also counts stored terms, nonconstant nonzero
terms, and the largest stored combination. These counts inform preliminary
lowering estimates; they are not a compiled Hypercat row count. Duplicate
wire terms are counted as stored, without algebraic simplification. The tool
checks the binary structure and reports `semantic_validation: false`.

Apply the documented [three-column budget](../FEASIBILITY.md) to the saved
census with `estimate_rows.py CENSUS_JSON --binding-rows N`. Supply N explicitly
for public bindings and any other reserved rows. The result is a conservative
arithmetic construction budget, not a compiled circuit, peak-memory estimate,
or complete-proof size. It rejects unsupported gate names, parameters, and
arities. Encoding and masking domains require separate checks.

## Run the synthetic fixture tests

```sh
python -B -m unittest discover -s zkvm/wrapper/tools -v
```
