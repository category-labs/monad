# Complete wrapper driver

The `wrapper` executable connects the Phase 2 relation to Hypercat's
Goldilocks/quadratic ZK-HyperPlonk and ZK-WHIR implementation. Proving
consumes a private raw verifier witness. Verification consumes only a
registered public package and the complete submitted proof and statement.

Build it from the sibling Monad/Hypercat source snapshot recorded for the
run:

```sh
cargo build --release --locked --manifest-path zkvm/wrapper/adapter/Cargo.toml --bin wrapper
```

The default registration uses transcript-keyed AES-256 grinding with the
24-bit fold / 26-bit query schedule. Proving selects VAES-256 when available,
then AES-NI, then RustCrypto's portable-capable backend. All paths compute
the same predicate; verification uses the independent RustCrypto implementation.
The BLAKE3 transcript and Merkle commitments remain in use.

Historical BLAKE3 registrations require `--no-default-features`:

| Build features after disabling defaults | Registration |
|---|---|
| none | Original direct-selector profile |
| `latency-size-experiment` | 20/21-bit latency profile |
| `grinding-margin-experiment` | 24/26-bit BLAKE3 profile |

For example, append `--no-default-features --features grinding-margin-experiment`
to the build command to replay the BLAKE3 size-margin proofs. The AES profile
has a distinct name, PCS domain, parameter identity and initial transcript
frame. Each verifier accepts its compiled registration; CPU dispatch cannot
change that registration or the accepted predicate.

Generate the package and two independently randomized proofs:

```sh
wrapper prove circuit.r1cs raw-witness.bin expected-statement.bin profile.json fresh-output-directory
```

The directory must not exist. The driver checks the registered circuit,
generates and checks its witness placement, prepares the public selectors,
and checks the complete comparison-profile ledger before proving. The two
proofs reuse the same public preprocessing and allocations, with fresh
OS-seeded randomness. It checks that both the witness commitment and early
mask commitment change between proofs. This is a randomness-use check,
not a proof of zero knowledge.

The output directory contains stage and size reports and a private input
receipt. Its `public/` subdirectory contains the distributable artifacts:

- `circuit.r1cs` and `profile.json`: the registered public relation and
  program/statement interface.
- `manifest.json`: the circuit/profile identities, parameter identities,
  selector digest and an empty fixed-commitment list for direct selectors.
- `ledger.json`: the preprocessing security report. The verifier recomputes
  the ledger and does not trust this informational file.
- `submission-0.bin` and `submission-1.bin`: complete proof submissions.

Obtain the manifest's SHA-256 digest from trusted preprocessing or the
application's registry. Pass that independently registered digest to a
separate verifier process:

```sh
wrapper verify public-package-directory trusted-manifest-sha256 submission-0.bin
wrapper verify-and-test public-package-directory trusted-manifest-sha256 submission-1.bin
```

An attacker-selected manifest and its matching digest do not establish
registration. The trusted digest authenticates the parameters and selector
digest as well as the circuit name. The driver checks it before reading the other package
files. It then reconstructs an owned public verifier key from the pinned
R1CS and registered selectors. It never loads a raw witness, inner proof, private
input receipt, prover commitment state or dense prover MulPerm bitplanes.
The public package is not an additional per-batch payload once registered.

## Complete encoding

The submission is a 60-byte header, the exact 209-byte application statement,
and the canonical complete HyperPlonk proof. Header fields are:

| Bytes | Field |
|---|---|
| 0..8 | Magic/version `MZKWP001` |
| 8..40 | Independently registered manifest SHA-256 |
| 40..48 | Proof byte length, little-endian u64 |
| 48..52 | Statement length 209, little-endian u32 |
| 52..60 | Eight required zero bytes |

All header bytes are checked. The parser requires exact total length, with
no trailing bytes, and bounds the proof to 16 MiB before allocation. The
compact Goldilocks proof uses `HZG4` framing with an `HZW2` PCS suffix;
the paired full encoding uses `HZG3` and `HZWG`. Each field
limb must be canonical. The decoder fills a parameter-derived proof shape
and bounds all query-dependent counts by that shape. Verification also
requires decode/reencode equality.

The package identity enters the transcript. HyperPlonk additionally binds
its parameter identities, fixed roots, witness commitment and full instance.
The verifier derives the instance from the registered program key and all
statement bytes; the prover does not supply a separate instance vector.

`verify-and-test` performs the positive verification, then checks an altered
ABI-valid statement, program key, four proof locations, truncated/trailing
proofs, and a wrong registration. A final positive replay checks that failed
decodes/verifications have not left a sticky failure in reused workspaces.
These checks supplement the isolated codec and relation tests.

## Comparison-profile accounting

`prover_parameters.rs` fixes the 2^24-row, three-witness/five-fixed-column
profile. The default PCS uses folding arity and leaf group size 16, initial inverse
rate 8, terminal log dimension 8, and mask inverse rate 4096. The selected
query counts are 26, 13 and 9 at the switches, seven in the base case, and seven
mask queries. It reserves the actual 659 private coefficients and checks
this against Hypercat's compiled MulPerm shape.

Both prover and verifier require a conditional ledger coefficient of at least
100 bits and at least 100 modeled bits of honest-verifier privacy. The ledger assumes
conditional full-rate agreement and a global BLAKE3 authentication error
bound of 2^-128. It reports the interactive ideal-primitive privacy bound
separately. Its AES section records the classical ideal-cipher query-budget
bound from [the accounting](../AES_GRINDING_ACCOUNTING.md). Grinding credit is
computational; the coefficient is not an unconditional failure probability.
This comparison profile does not establish the 128-bit security profile or
discharge the inherited complete-system Fiat–Shamir compiler premises.

Reports separate relation/index construction, witness placement, preflight
validation, PCS preparation, preprocessing, proving, serialization, public
key loading, decoding and verification. The memory fields are retained
workspace components; the process peak is measured separately. Cold key
reconstruction and validation runs are not warm proving benchmarks.

Keep the raw witness, original statement fixture, inner proof, random seeds
and private receipts outside the public package. The submission necessarily
contains the public application statement; it contains no inner proof or
raw witness.
