# ZisK relation adapter

This crate imports the captured Poseidon2 FinalCompressed verifier and
compiles it into Hypercat's three-column arithmetic relation. It generates
lowering intermediates from the raw Circom witness and checks the compiled
gate program and copy permutation. The separate [complete wrapper driver](WRAPPER.md)
connects that relation to the prover, canonical codec and public verifier.

The wrapper defaults to transcript-keyed AES-256 grinding on the 24/26-bit
schedule. [Build options](WRAPPER.md) retain explicit BLAKE3 registrations
for replay; disabling defaults is required when selecting those profiles.

The registered fixture is Anne's guest and setup from
[Phase 1](../PHASE1_STATUS.md). The importer binds the generated circuit by
SHA-256, checks the optimized flag alias, fixes the constant and leaf flag
to 1, and binds all 68 exposed values to the registered program key and the
209-byte application statement. Changing the guest or setup requires an
explicit profile update and new artifact evidence.

## Build and run

Use the sibling Hypercat checkout identified by the accepted source
provenance. The dependency contains existing local changes; its Git commit
alone does not identify the build. The adapter requires the full Hypercat
feature because that contains the multilinear PLONK compiler. Its BLST
build dependency does not introduce a curve assumption into this relation.

```sh
cargo test --locked --manifest-path zkvm/wrapper/adapter/Cargo.toml
cargo build --release --locked --manifest-path zkvm/wrapper/adapter/Cargo.toml
```

The acceptance executable takes five paths:

```sh
monad-zisk-relation \
  vadcop_final_compressed.r1cs \
  raw-witness.bin \
  expected-statement.bin \
  profile.json \
  new-private-receipt.json > public-relation-report.json
```

The expected statement is independently obtained, not extracted from the
raw witness. The profile is the registered Phase 1 public profile. The
private receipt path must not exist. The executable writes only public
structural counts, validation results and a witness-independent relation
digest to stdout. Its private receipt also hashes the exact raw witness
and statement. Keep that receipt and all input artifacts in a private cache.

The acceptance driver checks every ordinary source equation and custom
application, constructs the index, materializes three witness columns,
and evaluates every compiled row and copy equation, including padding.
It rejects altered expected publics, constant/flag cells, selected custom
output cells, and a gate-preserving but copy-inconsistent assignment.

## Relation and placement

For row r, the compiled gate enforces

```text
qM[r] A[r] B[r] + qL[r] A[r] + qR[r] B[r]
              + qO[r] C[r] + qC[r] - I[r] = 0.
```

There are three committed witness columns, five committed fixed coefficient
columns, and one verifier-known instance column. Including the fixed
coefficient factor, the compiled gate has degree three. Each arithmetic
operation occupies its own row; unrelated equations are never combined
using a fixed sum.

The first two rows constrain raw wire 0 and the registered flag wire 85 to
1. The next 68 rows bind raw wires 1 through 68 to the instance. Its first
four values are the registered program key. Its remaining 64 values are
little-endian u32 chunks of the complete statement followed by 47 zero
bytes. All other instance entries are zero. No application byte or padding
slot is omitted.

`Relation.rows` is the deterministic placement map. Each row stores its
three logical wire IDs and five coefficients. IDs below `raw_wire_count`
refer to the original R1CS witness. Later IDs identify intermediate values
defined in increasing order. Assignment rows have qO = -1, so the witness
adapter computes their output directly, without inversion or a generic
callback. `UNUSED` denotes a zero expression; the bridge removes any
monomial using such a cell, so the proved relation never depends on the
honest prover filling an otherwise unconstrained cell with zero.

Every repeated logical wire becomes a copy equivalence class. The bridge
builds these classes with flat count/offset tables and asks Hypercat to
compile the canonical permutation. It checks that permutation separately
from gate equations. Padding rows have zero coefficients and instance;
unused padded cells map to themselves.

The index and placement are currently in-memory library objects. Their
row definition has a canonical digest independent of witness values.
Persisted verifier material and the complete proof codec belong to Phase 3.

## Source semantics and checks

- `r1cs.rs` reads all five sections with explicit limits, canonical field
  decoding, checked ranges and supported gate/parameter validation.
- `lower.rs` lowers ordinary equations and all seven observed custom
  families. [GATES.md](GATES.md) records their exact input/output order.
- `gates.rs` independently evaluates source equations with canonical
  integer modular arithmetic. In particular, its cubic multiplication uses
  polynomial convolution rather than the lowering's six-product formula.
- `hypercat_bridge.rs` checks the actual compiled Hypercat gate program
  and permutation, not just the intermediate row generator.
- `profile.rs` constructs verifier-known public values and rejects an
  unregistered setup, program, circuit or interface.

Differential tests mutate every custom output coordinate, including EvPol4's
two exposed intermediate vectors, and mutate lowering intermediates
consistently across their copy positions. Selector tests use equal candidates
to make non-Boolean keys pass the interpolation equations unless the explicit
bit constraints are present. Separate tests cover ordinary multiplication,
constants, empty and repeated terms, copy-only tampering, fixed coefficients,
public bindings, deterministic placement and resource limits.

The real-witness output-cell mutations are integration checks: they may fail
through a downstream equation or copy constraint. The isolated differential
tests provide the gate-specific rejection evidence. Successful evaluation is
implementation evidence; it is not a formal proof of compiler correctness
or a security analysis of the outer proof system.

The default limits are a 64-MiB encoded R1CS, at most 2^24 compiled rows,
and at most 2^24 logical wires in the bridge. Domain rounding and limits
are checked before dense index allocation. Goldilocks encoding and masking
domains must be checked separately when Phase 3 selects PCS parameters.

Next, attach the validated relation to the complete ZK-HyperPlonk path,
keeping the registered public-value constructor on the verifier side.
