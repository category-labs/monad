# Complete recursive submission: 36,609 bytes

2026-12-04. The experimental `size37-v1` profile produced and independently
verified a **36,609-byte (35.7510 KiB) complete submission**. Its deterministic
codec bound is **37,359 bytes (36.4834 KiB)** at the emitted circuit geometry.
Both counts include the 209-byte statement and 60-byte envelope. The bound has
2,641 bytes of margin below the 40,000-byte target.

This is a full five-proof recursive chain over a synthetic ZisK-shaped source
relation. It exercises every supported source gate family and all 68 public
words. It is not a genuine ZisK execution or a certification of the chain's
security. The separately authenticated verifier definition is 1,099 bytes and
is excluded from per-submission communication.

## Parameters and measured chain

The terminal uses Goldilocks with a quadratic proof extension, rate 1/2048,
seven queries, 24 grinding bits, cap height zero, folds `[3,3]`, and 25-byte
Keccak digests. The leaf enables upstream ZK; later stages are ordinary
recursive proofs. The intermediate layers use native Goldilocks Poseidon.
There are no curve assumptions or nonnative Poseidon computations.

The fixture has 7,319 source wires, 1,281 ordinary constraints, and 512 custom
applications across seven gate families. Its 64 repetitions are source-fixture
repetitions, not ZisK transaction counts. Each statement seed has a
deterministically constructed satisfying witness.

| Stage | Rows before build | Padded rows | Stock compact bytes |
| --- | ---: | ---: | ---: |
| ZK native-source leaf | 13,566 | 32,768 | 142,246 |
| Standard recursion 1 | 4,448 | 8,192 | 124,896 |
| Standard recursion 2 | 3,974 | 4,096 | 117,197 |
| Rate-1/128 shrinking layer | 3,800 | 4,096 | 65,600 |
| Terminal Keccak layer | 3,270 | 4,096 | 36,884 |

Only the terminal submission is transmitted. The intermediate byte counts
describe stock compact encodings; recursion passes proof objects internally.
The terminal has 135 wires, 37 routed wires, six constant columns, two
challenges, quotient factor eight, and 68 public inputs. Its raw proof is
40,838 bytes.

## Complete byte ledger

The stock compact proof contains a 544-byte suffix for the 68 public field
words. The submission replaces this suffix with the statement and envelope:

```text
36,884 - 544 + 209 + 60 = 36,609 bytes.
37,634 - 544 + 209 + 60 = 37,359 bytes (derived maximum).
```

| Component | Measured bytes | Bound |
| --- | ---: | ---: |
| Initial Merkle authentication | 13,600 | 14,100 |
| FRI fold authentication | 5,225 | 5,475 |
| Initial queried values | 11,424 | 11,424 |
| Opening claims | 3,296 | 3,296 |
| FRI fold values | 1,568 | 1,568 |
| Terminal polynomial | 1,024 | 1,024 |
| Commitment roots | 125 | 125 |
| Grinding witness | 8 | 8 |
| Stock compact framing | 70 | 70 |
| Application statement | 209 | 209 |
| Submission header | 60 | 60 |
| **Complete submission** | **36,609** | **37,359** |

The 750-byte difference comes from authentication-path sharing. The bound is
derived from this verifier's actual common circuit data. Before proving, a
maximum-frontier shape reached the 37,634-byte stock bound using the pinned
serializer and passed decode/re-encode equality. Its values were placeholders;
that preflight was a codec check, not a valid proof. The generated proof then
confirmed the projected terminal geometry and the complete-submission bound.

The rate-9 control also passed the complete codec. It emitted 42,891 bytes,
with a 43,491-byte complete bound. We ran one control and one rate-11 proof;
there was no retry-until-small selection. These samples do not estimate a size
distribution. The deterministic bound supplies the target guarantee for this
fixed geometry, independent of favorable query positions.

## Submission verification

The 60-byte header contains an eight-byte versioned magic, a 32-byte package
identifier, a body length, a statement length, and eight reserved zero bytes.
The package identifier hashes the version, statement kind, and externally
trusted SHA-256 digest of the verifier definition. It does not establish trust
in a verifier key supplied by an untrusted prover.

Fix an authenticated verifier key, a statement kind, and its public-input
mapping `M`. The 209-byte statement determines 64 padded little-endian u32
words; the registration determines four program words. For statement `s` and
compact body `b`, replay reconstructs

```text
P = b || LE64(M(s)),  where M(s) contains all 68 public field words.
```

Acceptance requires valid framing, canonical encodings, size checks, and stock
verification of `P`. An optional independently supplied statement must match
`s` exactly. Without that extra input, replay verifies the embedded statement
under the trusted circuit.

For admissible canonical stock proofs from the pinned codec, wrapping and
reconstruction are inverse operations. Arbitrary stock encodings need not be
accepted: the wrapper additionally rejects trailing, oversized, or noncanonical
encodings. The statement was already recoverable from the public inputs, so
this representation does not add witness information for the final verifier.
The verifier needs no raw proof, source witness, or generation report.

## Validation

The release suite passed **24 tests**. These include codec round trips, all
480 single-bit header mutations, truncations and trailing data, length bounds,
all 68 omitted-public-word mismatches, and a noncanonical zero representation.
The existing compiler, statement-binding, recursion, and byte-meter tests also
passed.

Both full-chain cases passed generation-time verification and a fresh public
replay directory containing exactly `final.submission.bin` and
`final.verifier.bin`. The verifier digest was supplied separately. Replay also
passed with an independently supplied matching statement. All 68 altered
public inputs were rejected in each chain.

Each case rejected eleven replay mutations with controlled errors: magic,
version, package identifier, reserved bytes, body length, statement length,
trailing bytes, proof body, embedded statement, trusted key digest, and expected
external statement. The pinned stock decompressor can panic on malformed query
maps; the CLI catches unwinding panics at this untrusted-input boundary.

The independent codec review found no acceptance bypass. This is implementation
review and test evidence, not a formal security proof.

## Memory and execution

The terminal LDE domain has 2^23 positions. The four initial oracles have
43, 135, 10, and 16 columns. Source accounting identifies about 15.06 GiB of
retained tree storage and a 20.33 GiB lower bound on allocations during wire
transposition. Those figures exclude other allocations and are not peak-RSS
upper bounds.

The local run completed on the 32 GB Windows host with paging. Periodic samples
recorded about 17.08 GB peak working set and 19.34 GB private memory for the
prover; sampling is not a complete peak measurement. The generation command
took 155.2 seconds, including setup, proving, serialization, and internal checks.
Terminal proving reported 109.2 seconds. These are diagnostic timings from a
single noisy run, not a performance benchmark. No other proof or benchmark was
run concurrently; the older ZisK setup remained suspended.

## Security scope and next gate

The terminal's upstream heuristic score is `7*11 + 24 = 101`. This is not a
composed security bound. The inner default Poseidon has the previously recorded
approximately 95-bit caveat. Quadratic Goldilocks and the terminal Keccak layer
do not establish 128-bit security or remove the inner assumptions.

The [security obligations in the plan](RECURSION_PLAN.md#security-obligations)
still apply: compiler equivalence, leaf privacy and oracle compatibility,
recursive knowledge composition, and per-stage soundness accounting. The
codec changes communication only; it does not settle those obligations.

The next implementation gate is a genuine rebuilt ZisK FinalCompressed bundle.
Validate its source equations and program/setup keys, introduce an explicit
rebuilt registration, and count its compiled leaf before running this chain.
The historical registration remains strict. The application may require a
different standard-recursion count; the terminal size bound must be recomputed
from the actual resulting verifier data.

## Reproduction and preservation

Private evidence root:
`C:/Users/peter/Documents/zisk-wrapper-private/recursion-phase2-2026-12-04`.
The collection contains the source snapshots, executable, compiler/environment
record, test/build/preflight logs, control, final proof, public replay inputs,
negative cases, and memory samples. Proofs remain outside Git. This is durable
local storage, not an off-machine backup.

| Artifact | SHA-256 |
| --- | --- |
| `source-bundle-02/sources.tar.gz` | `46558aa2fae5eb9cf161b60f92f6b34c92d142ebaf35e0e0b8f2ee8b26849abe` |
| `source-bundle-02/source-files.json` | `5c71e26acaf2cbc2a310996295311e0386464c4045abc2b37b4f5ea8e846bdc7` |
| `binary/monad-zisk-plonky2-bridge.exe` | `a5b421dfabd5b4d5611f68af2b59615eb61ee743a2f4a603007ac66bcb783981` |
| `control-rate9-reps01-seed00/MANIFEST.json` | `98ffc128f26937158887f6aa162987da4fdd3267ee4928a48c9af6f88d7d1d06` |
| `size37-reps64-seed04/MANIFEST.json` | `959afb5a26b99f3255bc726db75b23ec47439dce4f08079baa5f2a7697624eaa` |
| Final submission | `d0929fc3ac50d9f6b6cf8573fe20179dbd351f705ef24976ce343341f208c4e2` |
| Registered terminal verifier | `ff7da8af2fd78aaf45c61b3c76c37be63cd08b02d17464dea08d79470c3bef33` |

The snapshot preserves 1,414 source files in the original sibling-repository
layout, including dirty path dependencies and lockfiles. It does not vendor the
Rust toolchain or registry packages. The executable receipt associates the
archive with the successful build and test receipts; this is recorded local
provenance, not an independently attested reproducible build.

To repeat the same profile, use a new output directory and run one job at a time:

```powershell
$saved = 'C:/Users/peter/Documents/zisk-wrapper-private/recursion-phase2-2026-12-04'
python -B zkvm/wrapper/tools/run_plonky2_submission.py `
  --bridge-exe "$saved/binary/monad-zisk-plonky2-bridge.exe" `
  --source-manifest "$saved/source-bundle-02/source-files.json" `
  --build-receipt "$saved/build-01/result.json" `
  --out 'C:/Users/peter/Documents/zisk-wrapper-private/recursion-repeat-001' `
  --repetitions 64 --statement-seed 4 --terminal-profile size37-v1
```

Fresh prover randomness can change authentication-path sharing and the emitted
bytes. The 37,359-byte bound applies to the pinned terminal geometry. The runner
checks both the actual size and derived bound against 40,000 bytes, verifies the
two-file public submission, and seals the case only after payload read-back.
