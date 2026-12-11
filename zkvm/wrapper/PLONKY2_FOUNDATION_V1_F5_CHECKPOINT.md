# F5 checkpoint — 2026-12-08

The [F5 proof](PLONKY2_FOUNDATION_V1_FIAT_SHAMIR.md) closes frozen-word
extraction and adaptive Fiat–Shamir accounting for one trusted, well-formed
registration in the classical random-oracle model. It supplies the
commitment/oracle interface previously left conditional in F2–F4.

The proof includes the positioned Merkle collision/late-preimage bound,
root freezing from the oracle log, speculative-prefix handling, beta-dependent
gamma grouping, exact bounded-rejection laws, and joint work/query activation
before any trial response is revealed. It gives an explicit bound with prior
adversary group budgets and the separate Poseidon public-input binding term.
No executable witness extractor or adversarial proof generator was added.

The root budget is 3+s for s folds. The field-call cap is 640+48*sum(b_i),
replacing the earlier powers-oriented draft's inapplicable 224-call cap.
For the unchanged saved example, verification caps are:

| Quantity | Conservative cap |
| --- | ---: |
| Base-coordinate sampler invocations | 122 |
| Field raw oracle calls | 976 |
| Work/query calls | 14 |
| Structured authentication calls | 1482 |
| Structured total | 2472 |
| Byte verification total | 3954 |

These caps cover one verification, not the producer's searches or grinding.
They do not approve a security level. F7 must set total adversary budgets.

The [checker](tools/check_foundation_fiat_shamir_f5.py) and
[certificate](results/plonky2-foundation-v1-fiat-shamir-certificate.json)
verify accounting and finite supporting examples: 1018 distinct canonical
addresses, grouping of an off-branch gamma request, three trial indices,
and exact finite coordinate/DEEP sampler laws. This supports the written
proof; it is not machine-checked cryptographic soundness.

All 221 backend source files matched the manifest. A separate clean local
restore reproduced all four F2–F5 certificate JSON files exactly. No backend
change, parameter change, optimization, benchmark, native proof job, or
remote job was performed.

The durable bundle is
`C:/Users/peter/Documents/zisk-wrapper-private/baselines/zisk-foundation-v1-fiat-shamir-f5-20261208-01.zip`.
Its SHA-256 is
`5d8402c3f286ad0cb63328e401ea7d044b76064c3ccefec6ab84114f26172f40`.
It contains 242 members (1465871 bytes): F1–F5 notes, all pinned backend
sources, four checkers and dependencies, certificates, the retained F2
paper, checksum manifest, preservation script, and replay instructions.
Every member checksum was verified. No server, original worktree, private
witness, or generated proof is required for replay. This is not a complete
native build environment.

Assembly, the clean restore, replay logs/certificates, and post-restore
validation are under
`C:/Users/peter/Documents/zisk-wrapper-private/foundation-fiat-shamir-f5-20261208-01`.
This checkpoint record is written after validation and is not recursively
included in the archive it identifies.

Remaining limitations are explicit: concrete Keccak is idealized as a
classical RO; Poseidon binding remains a separate assumption; registration
semantics and application projection retain their stated conditions; F6
joint ZK, F7 total budgets/completeness, F8 whole implementation correspondence,
and F9 direct ZisK application remain open. No QROM or recursive theorem is
claimed. Next: close F6 under the frozen architecture.
