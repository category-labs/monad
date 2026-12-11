# Quadratic Goldilocks ZisK bridge

This crate compiles the registered Phase 1 FinalCompressed verifier directly
into Plonky2 arithmetic gates. It includes the ordinary R1CS equations and all
seven custom gate families. It does not pass through Hypercat's three-column
relation. One target per source wire preserves shared-wire constraints.

The genuine rebuilt input has 336,368 wires, 167,454 ordinary constraints, and
18,202 custom-gate applications. On 2026-12-08 its full recursive chain produced
a **36,759-byte complete submission** with a **37,359-byte bound**, independently
verified against a 1,099-byte registered verifier. Wrapper time was 141.016
seconds and peak RSS was 22.66 GiB. See the [application result](../PLONKY2_RECURSION_PHASE3.md),
[sealed baseline](../PLONKY2_BASELINE_FREEZE.md), and [security audit](../PLONKY2_SECURITY_AUDIT.md).

The measured registration is `monad-zisk-l2-rebuild-20261208-r1cs6f0e13ff0c7e`,
with R1CS SHA-256 `6f0e13ff0c7e7d655bf8681fa03ed8a366be99a6688d80cc168835314f541312`.
Use the frozen post-overlay sources and profile to reproduce that build.
The workspace's historical [`profile.json`](../results/phase1/profile.json)
pins `3e349d39d65704f43ea162f236b35e26614e5fc028183c17ed861a880b90fc4b`;
it must not be paired with the rebuilt witness. The original fixture was lost
with Peach; equivalence to its unavailable R1CS is not claimed.

## Circuit and statement

All source arithmetic uses the native Goldilocks base field. ZisK's cubic
extension uses three base-field targets with `u^3 = u + 1`. Plonky2's own proof
extension has degree two. The source's width-16 Poseidon2 is compiled using its
pinned constants; it is distinct from Plonky2's width-12 Poseidon hash.

The leaf fixes source wire 0 and leaf-flag wire 85 to one, fixes the four program
key words, and exposes all 68 source public words. Before proving, the input
loader checks the registered source hash, canonical witness encoding, constant
and flag values, public mapping, every ordinary equation, and every custom gate
with the adapter's independent evaluator. The verifier derives the expected
68 values from the registered profile and a separate 209-byte statement.

The measured application chain has three standard layers and uses `size37-v1`.
The CLI default chain is a ZK-enabled leaf, two ordinary recursive proofs, a
rate-7 shrinking proof, and a terminal Keccak proof. Each recursive circuit
contains its child's verifier key as constants and carries all 68 public words.
The terminal proof uses rate bits 8, ten queries, 20 grinding bits, cap height
zero, and FRI folds `[3,3]`. Rate bits 9 selects nine terminal queries.

## Local build and validation

Sibling checkouts are expected at `repo/hypercat` and `repo/plonky2`. The latter
must be pinned to `5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f`; the Cargo lockfile
pins registry dependencies but does not pin local path dependencies. Retain
the source snapshots and build provenance with any result.

From this directory in PowerShell:

```powershell
$env:RUSTFLAGS = '-C target-cpu=native'
$env:RAYON_NUM_THREADS = '8'
cargo +nightly test --release --locked -- --test-threads=1
cargo +nightly build --release --locked
```

Run one proof or benchmark at a time. Tests cover native custom-gate vectors,
changed outputs and selector values, ordinary linear combinations, source-wire
bindings, public-input mutations, recursion, and serialized verification.
They are synthetic correctness checks, not a replacement for the registered
ZisK fixture or a cryptographic security proof.

On 2026-12-03 the release build and all 14 tests passed locally. The source
checksums, commands, CLI rejection check, and logs are recorded in
[`../results/plonky2-bridge-local/validation.json`](../results/plonky2-bridge-local/validation.json).

## Synthetic full-chain harness

The separate `--synthetic` mode builds scaled valid extended-R1CS relations
using the same native compiler and all seven custom gate families. It carries
68 public words derived from a 209-byte statement and a distinct fixed
synthetic program key. The statement changes witness values, not circuit
construction. This mode does not load or relax the registered ZisK profile.

```powershell
$bridge = '.\target\release\monad-zisk-plonky2-bridge.exe'
& $bridge --synthetic --repetitions 8 --statement-seed 1 `
  --standard-rounds 2 --final-rate-bits 9 `
  --out 'C:/Users/peter/Documents/zisk-wrapper-private/synthetic-chain-001'
```

`--synthetic --count-only` reports source and native constraint counts without
proving. Repetitions range from 1 to 64. The full run proves and verifies every
stage in both encodings and records exact component byte counts plus a compact
bound derived from the actual common circuit data. Byte counts include all
serialized public words. The complete submission codec described below replaces
that public-input suffix with the application statement and envelope.

For a fresh public-only replay, copy only `final.compact.bin`,
`final.verifier.bin`, and `statement.bin` into a separate directory, then run:

```powershell
& $bridge --synthetic --verify-only $publicDirectory `
  --statement "$publicDirectory/statement.bin" --compact-only `
  --trusted-verifier-sha256 $independentlyTrustedVerifierHash
```

Compact-only replay requires the trusted digest before decoding the verifier
data. It checks the complete statement and canonical encoding, and reads no
raw proof, witness, or generation report. Trust in this digest means trust in
that circuit; the synthetic registration is not a ZisK application registration.
The pinned decompressor can panic when malformed proofs change transcript query
indices. This CLI catches unwinding panics at the compact-input boundary and
returns an error; the upstream panic hook may still log the rejected input.

[`run_plonky2_synthetic.py`](../tools/run_plonky2_synthetic.py) serializes one
generation and its public replay, checks all 68 public-input mutations, and
requires controlled rejection of changed statements, proof bytes, verifier
digests, trailing bytes, and a noncanonical public-field encoding. It preserves
commands, logs, artifacts, and read-back hashes in a fresh private directory.
Run different cases one at a time. This is correctness and size evidence, not
a performance comparison or a security certificate.

On 2026-12-04, four full-chain cases (1, 8, 32, and 64 repetitions) passed
compact-only replay and all negative checks. Their final compact proofs range
from 42,566 to 43,316 bytes, with a 43,766-byte stock codec bound including all
68 public words. See the [phase 1 record](../PLONKY2_RECURSION_PHASE1.md) for
counts and preservation. The complete codec and smaller terminal were then
validated in [phase 2](../PLONKY2_RECURSION_PHASE2.md).

## Complete submission and experimental small terminal

`--terminal-profile size37-v1` selects rate 1/2048, seven queries, 24 grinding
bits, cap zero, and folds `[3,3]`. The named `rate8-v1` and `rate9-v1` controls
retain their previous parameters. Choose a named profile or `--final-rate-bits`,
not both. The default stays at rate 8.

Proving writes `final.submission.bin` as well as the stock proof encodings.
The submission has a 60-byte versioned header, the 209-byte statement, and
the stock compact body without its 544-byte public-input suffix. The verifier
reconstructs every public word from the statement and its trusted program
registration, then verifies the canonical stock proof. The package identifier
binds the format, synthetic/registered statement domain, and externally trusted
SHA-256 digest of the complete verifier data. The net saving relative to the
stock proof with public inputs is 275 bytes, including statement and framing.

Public replay needs only `final.submission.bin` and `final.verifier.bin`:

```powershell
& $bridge --synthetic --verify-only $publicDirectory --submission-only `
  --trusted-verifier-sha256 $independentlyTrustedVerifierHash
```

An optional `--statement EXPECTED.bin` also pins the application's expected
statement; otherwise replay verifies the statement carried by the submission.
Registered replay uses `--profile` instead of `--synthetic`. The embedded
package identifier cannot establish trust in its own verifier definition.

A lightweight preflight can project the measured terminal geometry and exercise
the stock maximum-size codec with placeholder values, without allocating LDEs:

```powershell
& $bridge --preflight-only $savedRate9Directory --terminal-profile size37-v1 `
  --trusted-verifier-sha256 $independentlyTrustedRate9VerifierHash
```

Preflight is not a circuit build or valid proof. It reports allocation lower
bounds, not a peak-memory guarantee. The larger encoding domain needs substantial
memory even though the final proof is small. Use the complete-submission
[runner](../tools/run_plonky2_submission.py) for serial proving, two-file replay,
negative checks, and read-back preservation. Its source-manifest and successful
build-receipt arguments record the build provenance.

The local 64-repetition synthetic run emitted a **36,609-byte complete
submission**, with a **37,359-byte deterministic bound** including statement
and envelope. Fresh two-file replay and all eleven negative replay checks
passed. The registered verifier definition is 1,099 bytes separately. The
[phase 2 record](../PLONKY2_RECURSION_PHASE2.md) includes the component ledger,
source/executable hashes, memory observations, and remaining security and
genuine-ZisK integration obligations.

## Regenerated application fixture

Use a build from the sealed post-overlay sources and its matching profile, with
the regenerated R1CS, raw witness, and independently obtained statement. The
paths below are placeholders in a fresh restored working directory. The example
uses Linux, matching the demonstrated recovery platform:

```bash
BRIDGE=/fresh/build/monad-zisk-plonky2-bridge
FIXTURE=/fresh/private/accepted-fixture
PROFILE=/fresh/sources/monad/zkvm/wrapper/results/phase1/profile.json
"$BRIDGE" --source "$FIXTURE/vadcop_final_compressed.r1cs" --profile "$PROFILE" --count-only
"$BRIDGE" --source "$FIXTURE/vadcop_final_compressed.r1cs" --profile "$PROFILE" \
  --raw "$FIXTURE/raw-witness.bin" --statement "$FIXTURE/statement.bin" \
  --standard-rounds 3 --terminal-profile size37-v1 --out /fresh/private/proof-001
```

`--count-only` constructs the native constraint graph without circuit
preprocessing or a witness. Its row count excludes build-time padding and ZK
blinding rows. Proof output requires a fresh private directory outside Git.
The output contains raw and compact final proofs, final verifier data, and a
report. It omits raw witness values, intermediate proofs, and leaf prover data.

Fresh-process replay uses no raw witness:

```bash
"$BRIDGE" --verify-only /fresh/private/proof-001 --submission-only \
  --profile "$PROFILE" --statement "$FIXTURE/statement.bin" \
  --trusted-verifier-sha256 '<hash authenticated for this registration>'
```

The verifier data is a trusted circuit definition. A hash in the neighboring
report does not establish that the circuit is the registered ZisK verifier.
Submission-only replay requires `--trusted-verifier-sha256`. Generic raw replay
can omit it and assumes the verifier file was already authenticated; that mode
is unsuitable for an uploader-controlled directory. Authenticate the complete
registration/profile/verifier association. Pin the expected statement when the
application requests a particular transition.

## Security and preservation boundary

These are experimental hash-based proofs. The upstream configuration target
is 100 bits under its conjectured FRI accounting; its default Poseidon has an
approximately 95-bit security claim. Quadratic Goldilocks does not establish
128-bit security. Enabling the leaf's upstream ZK option and successfully
verifying recursion does not prove privacy of the complete composition.
The [frozen implementation audit](../PLONKY2_SECURITY_AUDIT.md) records the exact
masking, transcript, index-canonicality and recursive extraction obligations.
Simulation, oracle compatibility, and recursive knowledge composition remain
separate proof obligations.

Treat execution hosts as disposable. Preserve the source and lockfiles, actual
dependency revisions, complete commands, compiler identities, setup metadata,
private input bundle, final verifier/proof files, and verification receipts
off the execution host, with SHA-256 read-back verification. Keep witnesses and
private proof artifacts outside Git. The generic local snapshot utility is
[`../tools/preserve_local.py`](../tools/preserve_local.py); its directory mode
excludes build/cache trees, so include required generated artifacts explicitly.
A second copy on this computer is not an off-machine backup.
