# Experimental private common-point implementation

The old Hypercat PCS now has an opt-in `PrivateCommonPoint` opening mode. A
256-row real ZK-HyperPlonk outer proof passes the existing PCS continuation and
independent public verification in both canonical and compact encodings. This
establishes executable integration and replay, not complete zero knowledge or
a soundness bound.

Use `WhirHidingConfiguration::with_private_common_point_reduction()` on an
uncalibrated configuration. The mode binds a distinct parameter tag. The
security-parameter derivation rejects this mode rather than assigning it an
inherited security label. Existing general and public common-point modes keep
their parameter identities and transcripts.

## Implemented entry

The precommitted private pool remains group zero. Its proof record contains its
root, a canonical zero auxiliary target, no wires, and no grinding nonce. The
record preserves all continuation indices and existing codec framing. A
nonzero target, extra wire, or multiple input points is rejected.

The prover batches the public and private relations at their common point.
It combines each source polynomial once, computes the private auxiliary dot
product, and installs only the private covector in group zero. It initializes
the original-point equality constraint and enters the existing first fold with
fresh masks from group one. The verifier constructs the same covector and
joint public claim without receiving the auxiliary value separately.

The source weights omit the general reduction's terminal equality factor.
The existing code switches, mask-scale propagation, terminal joint opening,
authentication paths, and compact codec then run normally. Group zero retains
an independently generated terminal fresh mask. The experimental opening is
available through the precommitted private API; ordinary and unprecommitted
opening APIs do not select it implicitly.

The actual outer proof binds the pool root before deriving outer challenges
and checks that it matches the root carried by the PCS. Standalone callers
must preserve this early binding; precommitment allocation alone does not put
the root into a transcript.

## Additional experimental-mode repairs

The current mode also makes three changes needed by the parallel audits:

* It samples every OOD point for a switch after the roots and before absorbing
  any OOD answer. The existing answers and subsequent transcript remain bound.
* It uses two extra RS seed coefficients per active lane beyond the configured
  aggregate query budget. Main-oracle `aggregate_query_budget` remains the
  actual query budget; `randomness_rows` includes the extra two coefficients.
  Separate mask codes likewise reserve `queries * openings_per_commitment + 2`.
* It requires scalar fresh-main leaves (`FG=1`). This prevents a fresh opening
  from revealing neighboring values that were absent from the original
  query budget. The builder selects FG=1 and derivation rejects an override.

The two extra coefficients support the audit's conditional independence of two
unopened rows. They do not by themselves complete a Merkle/random-oracle
simulation proof. The width-one extension-field leaf still has at most
128 bits of value entropy. See the privacy and soundness audit reports for the
remaining compilation and event-accounting obligations.

## Emitted proof measurements

These are deterministic functional tests with two code switches and eight
queries per configured role. They are not the full ZisK fixture or performance
benchmarks. The source field is Goldilocks, the extension is quadratic, and
the hash is BLAKE3.

| Current mode | Outer private elements | Compact proof bytes | Canonical proof bytes |
| --- | ---: | ---: | ---: |
| Ordinary selectors | 141 | 21,246 | 23,390 |
| Direct selectors | 157 | 21,518 | 23,678 |

The entry-only intermediate implementation measured 20,782 and 20,798 compact
bytes. Those historical samples preceded the extra seeds, FG=1, and block OOD
sampling. They are not measurements of the current mode. The difference also
includes changed transcript-dependent Merkle path sharing.

The general reduction contributes zero wire bytes in the new mode. The
earlier 10,368-byte saving remains its structural delta at the full wrapper
geometry, but the final size projection must additionally price the current
seed and leaf changes and any remaining soundness repairs.

## Validation and reproduction

From the hypercat repository, run these commands sequentially:

```
cargo test -p hypercat --release --features experimental-native-zk private_common_point -- --nocapture
cargo test -p hypercat --release --features experimental-native-zk pcs::whir::zk -- --nocapture
cargo test -p hypercat --release --features experimental-native-zk ml_plonk::hyper::zk_snark -- --nocapture
```

The focused tests cover canonical entry framing, single-point restrictions,
extra-seed geometry, FG=1 enforcement, the OOD point block, and the real outer
proof with independent canonical/compact decoding and verification. Changing
either an early or later OOD answer leaves the sampled point vector unchanged
but changes the subsequent transcript. A malformed answer count is rejected.
The outer helper also checks repeated fresh proving, public verifier
construction, altered statements/transcripts, missing commitments, malformed
codec inputs, and invalid witness relations.

The regression filters exercise the existing general and public common-point
paths as well. All **3 focused tests, 52 WHIR tests, and 10 outer tests passed**;
the focused tests overlap the two regression filters. Formatting and diff
whitespace checks passed. Logs and source hashes are saved under
`results/private-common-point-implementation/`. No benchmark, full-size wrapper
run, or attack against a deployed system was performed.

## Packed static container checkpoint

An additional opt-in builder,
`with_packed_static_masks(private_elements, 4, 16)`, packs the pool and all
independent folding masks into one paired commitment before the outer protocol.
For the full target shape the pool occupies coordinates 0 through 658, coordinate
659 is padding, and four 16-element mask blocks occupy coordinates 660 through
723. The four-lane code therefore has 181 message coefficients per lane. With
20 queries and two spare seed coefficients it has strict degree 203 on 2^16
rows. Dynamic switch masks retain separate paired roots on that same domain.

The existing sumcheck kernels consume immutable copies of their blocks. Their
logical coefficient covectors remain separate during execution. At the terminal
step those covectors address slices of the single blinded static message.
Only the physical static and dynamic containers are revealed and authenticated.
They share one sampled query tuple. Virtual stage proof slots must be empty;
tests reject payloads in those slots. Every stage root must equal the early
static root. This first codec retains duplicate root descriptors and empty
vector framing, which the size target must include.

The packed mode passes real outer proofs, both codecs, and independent public
verification with 256 rows, N=2^16 mask rows and 20 mask queries:

| Packed mode | Compact bytes | Canonical bytes |
| --- | ---: | ---: |
| Ordinary selectors | 35,342 | 37,390 |
| Direct selectors | 37,390 | 39,438 |

The mask domain and query budget are deliberately much larger than required by
this toy input, so these sizes should not be compared as an optimized toy
profile. The full-target model uses these mask settings for its separate
soundness reasons. The packed checkpoint passed 54 WHIR and 11 outer regression
tests. Historical logs are in `results/packed-static-implementation/`; the
source hashes below identify the later integrated checkpoint.

## Indexed commitments and challenge tickets checkpoint

The packed implementation also supports four independent source-batch weights,
addressed Merkle commitments, and challenge-prefix tickets. These features remain
explicit opt-ins; the parameter object still reports `ExplicitlyUncalibrated`.
Passing the tests below establishes agreement between the implemented prover,
verifier and codecs on those inputs. It does not prove computational zero
knowledge or establish the soundness ledger.

The source batch validates exactly five private claims at one point. Claims 0
and 1 have no main-polynomial terms. Claims 2, 3 and 4 have unit main terms for
sources 0, 1 and 2. Four transcript field samples give weights `(u,v,1,b,c)`.
Both the combined main polynomial and every private covector use these weights.
The main polynomial is therefore `F0 + b F1 + c F2`; no alpha-power batch is
substituted for this interface.

The source commitment samples a public 256-bit instance nonce from its DRBG,
includes it in the commitment and transcript, and retains it through private-mask
precommitment. The packed path accepts one grouped source commitment. Its trees
bind the hiding parameter ID, nonce, role, and tree index. Roles distinguish the
initial source, physical mask containers, destination main oracles, and terminal
fresh main oracle. Every node additionally binds its position and shape through
the indexed Merkle policy. The verifier reconstructs the same contexts. Indexed
policies fail closed when unbound, and parameter derivation rejects a mismatch
between the configuration flag and the leaf/internal policy capabilities.

The builder `with_prefix_grinding(bits)` inserts a ticket immediately before
private batching, each masked-sumcheck combining challenge, every scalar fold
challenge, each switch constraint-batch challenge, and the terminal combination.
The existing query tickets remain controlled by the transparent schedule. The
outer proof also tickets the initial identity challenge block and the first
masked sumcheck, using the shared explicit hook before its combining challenge.
The second outer sumcheck has no added tickets; its separate soundness charge
must justify that choice. At the proposed full shape, these schedules contain
29 PCS tickets including four query tickets, and 28 outer tickets. Nonces occupy
fixed parameter-derived slots, with no new attacker-controlled vector lengths.
The opening's cached mode and difficulty must match the verifier's parameters.

The actual 256-row outer tests use four-bit prefix tickets, 20 mask queries,
2^16 mask rows, and the indexed BLAKE3 policy. The toy transparent schedule has
zero query-grinding bits. Its independently decoded proofs have these sizes:

| Indexed and ticketed packed mode | Compact bytes | Canonical bytes |
| --- | ---: | ---: |
| Ordinary selectors, private pool 141 | 35,590 | 37,638 |
| Direct selectors, private pool 157 | 36,774 | 38,806 |

These are concrete toy outputs, not full-size estimates. Different transcripts
produce different query collisions, so small differences between these rows and
previous checkpoints do not measure an optimization.

Validation passed 58 WHIR tests and 15 outer tests. The outer fixture exercises
both selector modes, fresh repeated proving, independent canonical and compact
decoding, public-verifier construction, altered instance-nonce/ticket bytes,
malformed encodings, wrong transcript/statement/mode, and invalid witnesses. A
focused test checks exact ticket-vector geometry, parameter identity separation,
legacy-policy rejection and nonce verification. A separate test rejects an
indexed source leaf wider than one folded RS row (`G != A`), because that
geometry would reveal more rows than the current seed budget counts. A default-feature `cargo check`
also passed; existing repository warnings remain. No benchmark was run.

A 65,536-row BLAKE3-grinding fixture also exercises arity 16, three code
switches, four folding stages, and all four physical mask containers. It uses
four-bit prefix tickets, zero query-grinding bits, 20 mask queries, and final
dimension one. Its copy cycle involves one witness column. Both selector modes pass the same
codec, verifier, freshness and mutation checks. Ordinary selectors use a
295-element private pool and emit 65,627 compact / 67,995 canonical bytes;
direct selectors use 311 elements and emit 66,747 / 69,115 bytes. These tests
cover the full profile's stage topology, but do not substitute for its 2^24-row
witness, 659-element private pool or 30-bit tickets.

The AES conformance fixture uses `AesGrindingTranscript<Transcript>` with a
distinct parameter domain. It also has 65,536 rows, arity 16, three switches,
and final dimension one, but enables four-bit grinding for both prefix and
query challenges. Its copy cycle spans all three witness columns. This gives
18 MulPerm variables and 20 outer tickets. After proving, the test explicitly
counts 21 sumcheck tickets, three constraint-batch tickets, one terminal-combination
ticket, and four query tickets: 29 PCS tickets and 49 tickets overall.

Both AES selector variants pass public verification, canonical/compact decoding,
fresh repeated proving, changed nonce/ticket rejection, and the shared malformed
encoding and invalid-witness checks. Ordinary selectors use a 369-element private
pool and emit 67,739 compact / 70,107 canonical bytes. Direct selectors use 387
elements and emit 68,507 / 70,875 bytes. These sizes cannot isolate the effect of
the grinding backend because the AES fixture also activates more permutation
columns and query tickets. The BLAKE3 fixtures retain their existing transcript
types, parameter domains, query schedules and measured byte counts.

Source hashes, commands, and logs for this integrated checkpoint are recorded
in `results/indexed-prefix-implementation/manifest.json`. The earlier packed
and four-coin logs are retained separately as historical checkpoints.

## Local serialization accounting

Test-only full-shape fixtures now exercise the actual PCS, outer, and
submission codecs without allocating 2^24-row codewords or prover storage.
The maximum-frontier placeholder encoding is exactly 108,291 PCS bytes,
118,491 compact proof bytes, and 118,760 complete submission bytes. This is
synthetic serialization evidence, not a cryptographic proof. The actual
65,536-row AES proofs were rerun with a generic component audit and retain
their 67,739/68,507-byte compact sizes. All component totals reconcile with
the model for their respective geometries. See
`SMALL_WRAPPER_SERIALIZATION.md` and `results/small-wrapper-serialization/`.

## Next integration step

Build the experimental Monad adapter profile with the full parameter schedule,
then run the real full-size witness through this prover, both codecs and the
public verifier. Compare its emitted component ledger with the cost model,
including the 32-byte instance nonce, all tickets, duplicate static-root
descriptors and empty virtual-stage framing. Keep the production registration
unchanged until the full profile and its separate privacy/soundness arguments
have been reviewed.
