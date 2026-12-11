# Johnson parameter and codec check

This evidence checks whether the current public-second backend expresses the
proposed Johnson query schedules. It does not qualify the security model and
does not produce a cryptographic proof. Each fixture fills proof vectors with
placeholder fields and digests at the maximum binary authentication frontier.

The new test calls the actual `WhirParameters::new_scheduled` and
`WhirHidingParameters::derive_uncalibrated` constructors. It checks four
arity-16 stages, main domain sizes 2^23/2^22/2^21/2^20, per-lane seeds q+2,
strict occupied degrees, and FFT capacities. It checks dynamic mask messages
q_previous+4, mask seeds q_mask+2, mask domains 2^16, and the 276-element
static container for the 211-element private pool. It uses the actual Merkle
frontier counter and round-trips the actual canonical and compact PCS codecs.
No full-size prover, circuit index, codeword or tree is allocated.

| Candidate | Main queries | Mask queries | Fixed PCS | Framing | Maximum authentication | Complete compact submission |
|---|---|---:|---:|---:|---:|---:|
| Rational fallback | 58/28/19/15 | 18 | 14,472 | 331 | 139,968 | 165,240 |
| Comparable model margin | 57/29/20/15 | 17 | 14,376 | 331 | 139,184 | 164,360 |
| Model target 102 | 54/27/18/14 | 16 | 14,136 | 331 | 130,880 | 155,816 |

Every row uses 30-bit prefix and query tickets. The outer shape remains
10,200 bytes, independently recomputed from the previously audited 616
MulPerm fields, 28 tickets, 68-byte indexed commitment, three evaluations,
and four magic bytes. The submission envelope remains 269 bytes. The
security-model values and search scope are recorded separately in
`../small-wrapper-johnson/johnson.json`.

The fixed PCS formula for these uncompressed candidates is

    1576 + 16 * (560 + q0 + q1 + q2 + q3 + 7 * q_mask).

This includes the extra dynamic-mask coefficients and final main seed
coefficients induced by larger query counts. The codec test compares that
formula against the actual derived fixed-size ledger. It also checks all
emitted value and sibling counts through the shared component auditor.

The runtime representation supports these schedules without a protocol
change. The legacy built-in `derive_with_soundness` calculator explicitly
rejects private-common-point mode; its older masking and grinding ledger
cannot certify this repaired protocol. These parameters therefore remain
`ExplicitlyUncalibrated`. Johnson accounting is a separate mathematical
review obligation, even when structural serialization succeeds.

Run from the Hypercat workspace:

```text
cargo test --release -p hypercat --features experimental-native-zk --lib public_second_johnson -- --nocapture --test-threads=1
```

Source changes are one new test file,
`hypercat/src/pcs/whir/zk/codec_johnson_tests.rs`, and its `cfg(test)` plus
`experimental-native-zk` module declaration in `codec.rs`. Existing fixture
constructors, registered parameters, and production codec behavior are
unchanged. No benchmark or actual proof run is part of this check.

`manifest.json` records source hashes, the final test result and command;
`components.json` contains the emitted component ledgers. A larger-domain
candidate is a separate parameter choice and is outside these checks.
