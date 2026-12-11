# Three-repetition recursive integration

The synthetic comparison proves a blinded stock leaf, three standard recursive
stages, a high-rate recursive stage, and the separate masked terminal proof.
Both the two- and three-repetition runs completed on the local Windows machine.
A second process rebuilt the registrations and verified all six saved proofs
in each run. This is functional evidence for the new profile and terminal
integration. It is not a ZisK application run or a security-level claim.

The leaf proves multiplication and addition of the private inputs 6 and 7.
Its public vector is `[42,13]`. Every parent embeds its child's verifier key
and exposes the same public-input targets. The proving path assigns the actual
child proof to the parent witness. Replay verifies the saved proofs separately;
it does not identify the hidden child of a saved parent as the exact separately
saved byte string.

The requested pre-blinding leaf degree was 10 bits. Stock blinding and final
builder processing increased the leaf to 16,384 rows in both runs.

| Stage | Gates before build, two / three repetitions | Padded rows, two / three repetitions |
| --- | ---: | ---: |
| Leaf | 513 / 513 | 16,384 / 16,384 |
| Standard 1 | 4,229 / 4,392 | 8,192 / 8,192 |
| Standard 2 | 3,966 / 4,102 | 4,096 / 8,192 |
| Standard 3 | 3,792 / 4,102 | 4,096 / 8,192 |
| High rate | 3,792 / 4,102 | 4,096 / 8,192 |
| Masked terminal | 3,262 / 3,486 | 8,192 / 8,192 |

The five stock stages use the selected repetition count. At three repetitions
they have 30 accumulator columns and 24 quotient columns. The terminal retains
its own quadratic permutation pair and two base-field quotient combinations;
these are distinct from the three pairs and three combinations checked inside
its child-verifier circuit.

Both terminals use affine batching, derived fixed columns, rate bits 3,
13 queries, four work bits and folds `[3,3]`. Their expanded degree schedule is
`[8232,1032,132]`. The emitted terminal payloads are 41,437 bytes after the
two-repetition child and 42,312 bytes after the three-repetition child. Both have
the same deterministic 43,187-byte payload ceiling. Query-path sharing affects
the emitted size, so this difference is not a fixed cost of a third repetition.
The measurements exclude the application submission envelope and delivery of
the 2,818,048-byte registered fixed-coefficient key.

The reports count 208 logical extension openings, including 43 fixed openings
that the verifier derives. Only 165 extension openings are transmitted. This
distinction also applies to the reported fixed initial row: it is reconstructed
from the key and is absent from the packet.

## Packing the terminal's constant assignments

The terminal builder also needs rows for fixed constant assignments. With the
same three-repetition child, widening `ConstantGate` from two to eight or
16 slots per row brings the terminal down to 4,096 rows. Both variants proved
and passed fresh-process replay. The eight-slot variant is the smaller key:

| Terminal constant slots | Terminal rows | Fixed columns | Fixed coefficient bytes | Payload bytes | Payload ceiling |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2 | 8,192 | 43 | 2,818,048 | 42,312 | 43,187 |
| 8 | 4,096 | 49 | 1,605,632 | 39,663 | 40,538 |
| 16 | 4,096 | 57 | 1,867,776 | 39,788 | 40,538 |

Before final builder processing, both wider variants have 873 distinct constant
targets and 168 existing slots. The expanded terminal degree schedule becomes
`[4136,520,68]`. The eight-slot variant has 214 logical extension openings,
of which the verifier derives 49; the transmitted count remains 165. The extra
fixed columns change registration and key work but contribute no openings or
initial rows to the derived-fixed packet. These are still the same reduced
terminal parameters. A packet below 40,000 bytes here does not establish a
security-qualified 40 KB application result.

Use `--terminal-constant-slots 8` for the packed probe and its replay. The default
remains two and replays the earlier saved reports unchanged. The observed fit
does not establish that the full ZisK or future affine inner-verifier circuit
fits the same row budget.
In particular, the eight-slot fit leaves only seven padding rows. The bridge
exposes 68 public words, whereas this probe exposes two. Its longer public-input
hashing must be measured in the actual parent before selecting eight slots;
the 16-slot variant has more room for that change.

## Profile and reproduction

The opt-in domain separator is implemented in both the probe and bridge:
the bytes of `monad-zisk-inner-plonk3-v1`, followed by the stage-name byte length,
the stage's bytes, and the integer 3, each as a Goldilocks field element.
The default two-repetition path sets no new separator. Complete common data
must still be authenticated; the separator does not supply the accepted
Poseidon challenge-distribution assumption.

The bridge exposes `--inner-repetitions 2|3` for registered and synthetic input.
Its existing terminal driver still selects the stock Keccak proof. The separate
`inner_retune_probe` demonstrates the masked terminal integration. Selecting
the modified Plonky2 dependency alone does not change the bridge's terminal
entry point.

Private evidence lives in
`C:/Users/peter/Documents/zisk-wrapper-private/inner-retune-local-20261208-01`.
The [public measurement ledger](results/plonky2-inner-retune-probe.json) records
the report hashes and geometry without copying private proof artifacts into Git.
The probe is in `plonky2/examples/inner_retune_probe.rs` in the terminal worktree.
Run each profile and its replay sequentially:

```text
cargo run --locked --offline --release -p plonky2 --example inner_retune_probe -- --repetitions 3 --leaf-degree-bits 10 --out <new-private-directory>
cargo run --locked --offline --release -p plonky2 --example inner_retune_probe -- --repetitions 3 --leaf-degree-bits 10 --out <same-directory> --verify
```

The next soundness step is an affine inner-stage parameter screen that includes
the changed parent geometry. Increasing repetitions does not fix the stock FRI
coefficient: [the finite-bound analysis](PLONKY2_INNER_RETUNE_PLAN.md) explains why
query and work retuning alone cannot establish the intended bound using the
current powers-combiner theorem.

## Bridge validation and preservation

The bridge passed 27 library tests and one CLI test in an isolated sibling
source layout. A clean restore from the saved source archive, with an empty
build target and vendored dependencies, passed the same 28 tests with Cargo
locked and offline. These cover source compilation and binding, the existing
68-public-word recursion, the three-repetition row predictor and CLI guards.
They do not constitute a three-repetition full application proof.

The modified backend adds one existing package dependency, `tiny-keccak`, to
Plonky2's lock entry. No registry package version changed. An explicit
`ZeroPolyOnCoset::<F>` annotation resolves native AVX2 type inference without
changing the arithmetic. MSBuild needs a short target path: the original deep
staging path exceeded its tracking-log path limit. The saved test script
accepts the source and target directories explicitly.

The private evidence contains `bridge-source-tested.zip`, its read-back
checksum receipt, `bridge-vendor`, and `preserve-bridge.py`, `restore-bridge.py`
and `test-bridge.ps1`. The source archive has 1,424 authenticated members and
SHA-256 `4288293a5ce25b40f299a2eb4def9dee2920d375e1bd4e43d58dc8d80c711d05`.
These preserve local reproduction inputs; they are not an off-machine backup.

The complete checkpoint is
`baselines/zisk-inner-retune-prototype-20261208-02.zip` under the private storage
root. Its source-identical first archive was extracted into a new directory
after authenticating all 10,119 members. With an empty target, native CPU flags
and Cargo locked/offline, 16 terminal backend tests passed and all four saved
six-proof chains replayed against rebuilt registrations. The second archive
adds the final replay evidence and documentation. Its sibling receipt records
the archive checksum and member read-back verification. No server or old build
cache was needed for these checks.
