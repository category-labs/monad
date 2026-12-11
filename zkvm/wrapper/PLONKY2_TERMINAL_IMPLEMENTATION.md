# Terminal masking implementation and local replay

The revised terminal prover generates and verifies complete small proofs with
powers or affine batching and folding. It has its own transcript, polynomial
protocol, Merkle commitments, FRI checks and compact codec. The frozen
36,759-byte application packet is unchanged. The new backend has not yet proved
the complete ZisK terminal circuit.

The implementation lives on `codex/zisk-terminal-zk` at
`C:/Users/peter/.codex/worktrees/zisk-terminal-zk/plonky2`, based on
`5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f`. The source snapshot includes the frozen
builder overlay and the new changes. Default native and recursive proof methods
retain their existing behavior. `terminal_zk::Prover::build` opts into the
separate terminal protocol.

## Implemented protocol

The builder appends 32 ordinary random rows and 240 pairs after public-input
hashing and constant placement. Each routed pair has an actual `connect`
constraint and one random assignment to the shared witness partition. The
test inspects all 240 pairs in the resulting sigma table.

The prover uses one quadratic permutation pair, both coordinates of its six
boundary/chunk equations, two base-field quotient combinations, nine overlapping
chunks per quotient, and an independent quadratic polynomial for FRI masking.
The initial FRI batch includes both raw polynomials and DEEP divided differences.
Tensor-coordinate evaluation preserves both permutation equations at the
extension point.

Tagged Keccak binds the registration, statement, nonce, tree, position and
round. Private initial leaves include four field salts. Field sampling tries
at most eight independent rejection counters; DEEP sampling tries at most eight
quadratic candidates. Exhaustion returns an error. The work role is separate
from the query roles, with a bounded first-success search.

The compact codec derives query positions and frontier lengths from the
registration and transcript. It shares paths and repeated leaves, reconstructs
one extension value per FRI leaf, and authenticates the entire reconstructed
leaf. It rejects noncanonical field limbs, truncation and trailing bytes.
`Verifier::verify_bytes` decodes and checks all polynomial equations and FRI
transitions. `Proof::from_bytes` alone does not establish validity. The caller
must authenticate the verifier registration. Registration fields are private
and exposed through read-only getters, so external callers cannot change the
parameters while retaining a previously pinned identifier. Construction computes
the identifiers from the complete bound data. A serialized key loader is not
implemented; any future loader must validate those data and recompute the IDs.

## Affine variant

The `Batching::Affine` registration selects nine equal-degree affine levels
over 512 padded raw and divided-difference words. An asymmetric final level
adds the uniform mask with coefficient one. Every fold uses affine combinations
in the child coordinate. Each group derives its independent extension challenges
at one fixed prefix, then absorbs them. No prover message intervenes.

The prover and verifier use explicit strict degree bounds and retain the
registered power-of-two FFT domains. For example, a 4,096-row circuit with
folds `[3,3]` uses bounds `[4136,520,68]`. The parameter validator rejects a
bound that reaches its domain size. The quotient overlap grows to `queries+2`,
with at most 15 queries under the current privacy argument. The codec uses the
exact final coefficient count and authenticates each reconstructed fold leaf.
The powers registration and wire encoding remain unchanged.
[Protocol and finite-bound argument](PLONKY2_AFFINE_TERMINAL_ARGUMENT.md).

## Evidence and limits

Sixteen terminal unit tests pass in release mode, run sequentially. They cover
actual sigma swaps, quotient reconstruction, two distinct witnesses for one
statement, native and encoded verification, mutated proof components, malformed
encodings and an exhaustive small-tree check of the Merkle frontier ceiling.
The affine checks additionally compare polynomial and pointwise batching,
every slot at each supported fold arity, minimal integral degree schedules, enlarged quotient masks,
and rejection of invalid degree/domain combinations.
The tests do not establish zero knowledge or adversarial soundness.

The standalone `terminal_zk_smoke` example saved a 26,118-byte packet for a
1,024-row multiplication circuit. A separate process rebuilt the registration
and verified those saved bytes against the fixed statement `42`. Its parameters
are rate bits 3, seven queries, four work bits and folds `[3,3]`. It has four
constant columns and 206 extension openings. This is a reduced-parameter toy
test; its size and security are not those of the ZisK application.

The affine example saved a 47,952-byte packet for the same 1,024-row toy circuit,
with 15 queries, rate bits 3, four work bits and folds `[3,3]`. Its strict degree
schedule is `[1064,136,20]`. A separate process rebuilt the affine registration
and verified the saved bytes. The backend also replays the saved powers packet.
These are reduced-parameter correctness checks, not equal-security comparisons.

### Derived fixed columns

`FixedColumns::Derived` binds the ordered canonical fixed coefficient bytes
directly into a distinct registration. The immutable key shares these
polynomials with the prover. The prover does not build the additional terminal
fixed Merkle tree; its existing circuit builder still constructs the stock
index before that tree is discarded. Removing the stock indexing cost is
separate work.

The packet omits fixed openings, initial rows and authentication paths. The
decoder derives the fixed openings before absorbing the full opening vector,
then derives the fixed rows before reconstructing the first FRI leaves. The
byte verification path reuses that prepared state. Object verification and
encoding independently check caller-supplied fixed values against the key.
Only the fixed authentication branch is omitted. Every private tree and FRI
block retains its authentication check.

The fixed-row evaluator deduplicates indices and uses a compile-time-sized
Horner batch for each supported query count. The tests compare its bit-reversed
LDE values against the original FFT/Merkle index, check the changed-data paths,
and reject using a packet with the other registration format. The saved derived
powers and affine toy packets contain 21,216 and 39,601 bytes. Separate processes
verified these and the two older packets. Each toy key has 335,872 bytes of fixed
coefficients. [Current validation](results/plonky2-terminal-derived-local-validation.json).

For the projected application geometry, the Rust codec ceiling agrees with the
independent Python ledger:

| Rows | Folds | Terminal payload ceiling | With existing 269-byte application envelope |
| ---: | --- | ---: | ---: |
| 4,096 | `[3,3]` | 37,980 B | 38,249 B |
| 8,192 | `[4,3]` | 39,576 B | 39,845 B |

These use six constant columns, 208 extension openings, rate bits 11, seven
queries and 24 work bits. The compact codec saves 70 framing bytes relative to
the previous ledger. The application envelope is a projection: bridge
integration and an emitted application packet remain pending.

The [privacy audit](PLONKY2_TERMINAL_PRIVACY_AUDIT.md) checks the joint masking
argument against the source. The [terminal knowledge argument](PLONKY2_TERMINAL_KNOWLEDGE.md)
states a single-stage classical-ROM extraction bound. The current seven-query
profile gives roughly 61-bit coefficients before multiplying by adversarial
query budgets; this is not a 100-bit soundness certificate. Exact public-input
extraction also requires binding of the concrete Poseidon public-input hash.
The accepted recursive-hash interfaces support the separate
[conditional chain theorem](PLONKY2_CONDITIONAL_RECURSIVE_SECURITY.md).
The tabulated frozen inner terms still have an approximately 55.27-bit coefficient
sum before quotient-combination terms, budgets and hash/binding errors. A stronger terminal profile alone does not
strengthen those stages.

The full-size prover has substantial memory requirements. At 8,192 rows and
rate bits 11, one 135-column wire evaluation array is 16.875 GiB. The current
transpose temporarily keeps column and row arrays. No full-size run is claimed
from the local smoke test.

## Reproduce locally

From the source root, run:

```powershell
cargo test --locked --release -p plonky2 terminal_zk --lib -- --nocapture --test-threads=1
cargo run --locked --release -p plonky2 --example terminal_zk_smoke -- prove C:/private/new-terminal-smoke
cargo run --locked --release -p plonky2 --example terminal_zk_smoke -- verify C:/private/new-terminal-smoke
```

Pass `--affine` after the directory in both example commands for the affine
variant. The archived replay script reads the mode from each saved report and
verifies all `smoke-*` directories sequentially.
Add `--derived-fixed` to both commands to use the derived-column registration.

The `prove` command requires a new directory. Proofs use fresh randomness, so
packet bytes, query overlap and measured size vary between runs. The `verify`
command verifies the existing packet without generating another proof.

The original powers archive was also extracted into a new directory. All 6,007 archived members
passed read-back verification. With Cargo offline and dependencies supplied
only by the restored vendor directory, the seven tests passed and a separately
built executable verified the saved 26,118-byte packet. No existing target
directory or remote server was used for that replay.

Local evidence is under
`C:/Users/peter/Documents/zisk-wrapper-private/terminal-zk-local-20261208-01`.
The reproducibility archive retains source, dependency lockfile, vendored
dependencies, tests, logs and the saved packet outside Git. Its receipt records
archive and member read-back checksums. This is local preservation, not an
off-machine backup.

Affine evidence is under
`C:/Users/peter/Documents/zisk-wrapper-private/terminal-affine-local-20261208-01`.
It includes the affine packet, a checksum-verified copy of the powers packet,
all locked dependency sources, and validation logs. The original frozen
application baseline remains separate.

The affine archive was independently restored into
`C:/Users/peter/Documents/zisk-wrapper-private/terminal-affine-clean-restore-20261208-01`.
All 6,021 members passed read-back checks. Starting with an empty target
directory and using only the restored vendor sources, an offline release build
passed all 13 tests. Separately invoked verification commands then accepted
the saved 47,952-byte affine packet and 26,118-byte powers packet.
The final checkpoint also retains the six-stage frozen report used by the
size calculator. [Validation record](results/plonky2-terminal-affine-local-validation.json).

Derived-column evidence is under
`C:/Users/peter/Documents/zisk-wrapper-private/terminal-derived-local-20261208-01`.
Its checkpoint includes all four packets and the locked dependency sources.
An independent restore read-back-verified all 6,029 members, built with Cargo
offline from an empty target directory, passed all 16 tests, and replayed all
four saved packets. The final checkpoint also includes the finite-profile
regeneration driver and its independent validation log.

Next, retune the inner stages from the leaf upward. The independent-coefficient
implementation task was stopped by automatic review; it is not part of the
working backend. The
[two-mode plan](PLONKY2_TWO_SECURITY_MODES.md) distinguishes capacity premises
from finite proximity bounds. Neither the toy tests nor a terminal-only size
projection settles the full chain's security or final registered geometry.
