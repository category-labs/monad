# Implementation evidence for the repaired wrapper

This audit separates the conditional protocol argument, the inspected code,
and the executions that have actually occurred. The registered full-size
application has not yet been proved with this implementation. Completion of
that execution gate requires the accepted remote Phase 1 fixture.

## Scope and evidence

The profile is `monad-zisk-small-wrapper-indexed-v2-uniform30`, selected by
the adapter feature `small-wrapper-v2`. Its source shape has 2^24 rows, three
private witness columns, five private-linear claims, and a 659-element outer
private pool. It uses Goldilocks arithmetic and a quadratic challenge field.
Its commitments and transcript use hashes; grinding uses AES. The construction
does not call a curve or discrete-log-based commitment scheme.

| Requirement | Authoritative evidence | What that evidence establishes |
| --- | --- | --- |
| Pinned application relation | `adapter/src/prover_parameters_v2.rs::Parameters::for_circuit`, the driver's relation digest, and `results/phase1/profile.json` | The adapter checks the registered circuit shape and identity. The original accepted witness is still required for the full execution. |
| Actual code degrees | `check_geometry` checks occupied message-plus-seed rows; `reed_solomon/randomized.rs` evaluates only those rows | Main strict degrees are 1,048,605; 65,551; 4,107; 266. Mask strict degrees are 203; 53; 39; 35. Dyadic allocation capacity is not substituted for the occupied degree. |
| Main-code packing domains | `powered_cosets` checks shifts `[7,2,3,4]^64`; scheduled parameter construction checks disjointness | The executable domains satisfy the inspected lifting geometry. Capacity/list and affine-MCA bounds on those domains remain mathematical hypotheses. |
| Private common-point entry | `zk/private_linear.rs`, private-common-point mode checks, and the composed outer fixtures | The outer private pool is retained as auxiliary witness data; it is not reused as the new scalar-round masks. |
| Static mask layout | `zk/packed_masks.rs` and the full-geometry regression | Outer values occupy coordinates 0..658, coordinate 659 is an unused alignment coordinate, and fresh stage masks occupy 660..723. There is one four-lane static message with 181 coefficients per lane. |
| Common mask queries | Packed branches of `zk/base_case.rs` call the first paired-mask opening with `derive_queries=true` and later ones with `false` | All four physical containers use one query-row tuple on a 2^16-row domain. Logical stage aliases do not introduce extra codeword openings. |
| Exposure budget | `derive_uncalibrated` rejects indexed `G != A` and private-common-point `FG != 1`; full-geometry regression checks every seed count | A source leaf exposes one folded row. Seed counts are source queries plus two, and the terminal fresh-main leaf exposes one extension-field element. |
| OOD chronology | Private-mode prover and verifier sample the full two-point block before absorbing either answer | The candidate-identification collision argument uses one root-bound challenge block. The two pads are covered by the switch-mask relation. |
| One source/static candidate | Four-coin batching and the backward state argument in the theorem and round-by-round note | Recovery retains one source tuple and one projected static mask candidate through the outer proof. Per-round union bounds do not reselect an unrelated witness. |
| Grinding chronology | `SMALL_WRAPPER_TRANSCRIPT_AUDIT.md` maps every prefix to its call site; proof-shape getters count actual nonce slots | The full profile has 28 outer and 29 PCS tickets. Uniform difficulty 30 is used for both prefix and query tickets. |
| Indexed commitment contexts | `merkle/indexed.rs`, source/mask/destination/fresh-main callers, and 33 Merkle tests | Node addresses bind roles, positions, depths, and one propagated instance nonce. Configuration rejects legacy policies and unsupported source-leaf geometry. |
| Canonical wire format | `zk/codec.rs`, `zk_snark/goldilocks_codec.rs`, public verifier replay, and tampering tests | The indexed grouped commitment has 68 bytes and a distinct outer format tag. Nonce layout is parameter-derived and malformed payloads are rejected. |
| Complete communication | `SMALL_WRAPPER_WIRE_BOUND.md`, `wire-bound.json`, and the executable full-geometry regression | The fixed PCS payload is 20,856 bytes, its framing is 331 bytes, the outer prefix is 10,200 bytes, and the envelope is 269 bytes. Maximum authentication is 87,104 bytes, giving 118,760 bytes in total. |
| Accepted full-size execution | `results/small-wrapper-full/run-full.sh`, input checker, and separate-process verifier commands | The run is prepared and source-pinned. No full-size output or successful verification receipt exists yet. |

The single alignment coordinate is not a hidden zero-check assumption.
Relation covectors ignore it, and the Johnson list bound already allows the
entire four-lane message space. High polynomial padding is different: the
terminal evaluators represent exactly the declared message and seed lengths,
with higher coefficients zero. The affine-MCA argument lifts arbitrary parent
words into that exact subcode, except on its charged bad event.

## Executions and their limits

The 65,536-row fixture exercises the target's 16-way folds, three switches,
and four physical mask containers. The BLAKE3 version and the AES version
both execute the composed outer proof and verify canonical and compact
encodings with public verifier material. The AES version enables four-bit
prefix and query grinding, exercising all 29 PCS ticket sites. Its smaller
outer relation has 20 outer tickets, for 49 total; the pinned 2^24-row shape
has 28 outer tickets, for 57 total.

Low test difficulty validates transcript placement and replay, not the
uniform-30 work factor. The full-size shape checks validate dimensions and
fixed bytes without allocating the large proving workspace. Neither test is
reported as a full-size application proof or a performance benchmark.

## Remaining gate

Run the source-pinned package against the accepted Phase 1 inputs. It must
produce two fresh proofs; verify both compact and full encodings in separate
public-only processes; pass statement, key, proof, registration, and framing
rejection checks; and reconcile both compact submissions with the 118,760-byte
bound. The runner holds both shared benchmark locks throughout execution.

The conditional security argument also retains its stated ideal primitive
models, randomness-expander assumption, and main-code capacity/MCA hypotheses.
Successful full-size execution will establish implementation agreement and
the measured communication; it will not prove those assumptions.
