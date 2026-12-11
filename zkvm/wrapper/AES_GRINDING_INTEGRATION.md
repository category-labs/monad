# AES-256 grinding is the wrapper default

**Security-accounting qualification:** the [multilinear-fold audit](BCHKS_MULTILINEAR_TRANSFER.md)
leaves the shared ledger's whole-fold grinding credit unverified. The proof
verification and timing measurements below remain observations; their quoted
aggregate security coefficients should not be treated as established for the
adaptive transcript until that obligation is resolved.

The default wrapper build uses transcript-keyed AES-256 grinding and the
24-bit fold / 26-bit query schedule. Two complete proofs passed independent
public verification in both compact and full encodings. Compact submissions
measured **124.20 and 124.70 KiB**. Mean proving time was **158.25 seconds**;
grinding accounted for **0.438 seconds**.

The run used Peach CPU 0 on 2 December 2026, with boost disabled and both
shared benchmark locks held. Tests, proofs and verifier processes ran
sequentially. These are two internally profiled wrapper calls using the
accepted ZisK proof/witness, not benchmark medians or source-ZisK proving times.

## Implementation and registration

Hypercat's `crypto/aes_grinding.rs` selects VAES-256 once per event, falls back
to AES-NI, and uses RustCrypto on machines without those x86 features.
The kernels retain eight independent states, explicitly unroll all fourteen
AES rounds, and use fixed stack buffers with static dispatch. A 256-bit key
schedule is expanded once per event. The prepared predicate mask removes
per-candidate leading-zero counts. Verification uses RustCrypto independently
of the optimized kernels and accepts the same nonce on every backend.

`AesGrindingTranscript<Transcript>` selects this predicate at compile time.
Its constructor absorbs a dedicated algorithm frame into the BLAKE3 transcript.
At each existing grinding point, the prover squeezes a 32-byte key, searches
the feed-forward predicate, and absorbs the eight-byte nonce before deriving
the next challenge. The shared grinder preserves BLAKE3 behavior for the
existing transcript types.

The default adapter feature is `aes-grinding`, which includes the existing
fixed-storage grinding schedule. Its registration is
`monad-zisk-conditional-full-rate-direct-selectors-aes256-v1`.
The PCS domain and parameter identities distinguish AES from BLAKE3. The
Goldilocks codec accepts the selected transcript type without changing its
encoding. AES adds no proof bytes; eight nonces still occupy 64 bytes.

Historical BLAKE3 builds require `--no-default-features`. Selecting
`grinding-margin-experiment` reproduces the 24/26-bit BLAKE3 registration;
the other legacy profiles remain available as described in
[the driver documentation](adapter/WRAPPER.md).

## Complete measurements

| Measurement | BLAKE3 comparison | Default AES |
|---|---:|---:|
| Compact submission bytes | 127,312 / 127,824 | **127,184 / 127,696** |
| Paired full submission bytes | 133,136 / 133,648 | 133,008 / 133,520 |
| Proving seconds | 162.875 / 165.140 | **158.178 / 158.326** |
| Mean grinding seconds | 2.244 | **0.438** |
| Verification seconds after loading | 3.591 / 3.612 | **3.584 / 3.580** |
| Cold verifier load seconds | 17.888 / 17.891 | 17.538 / 17.584 |
| First submission elapsed seconds | 204.907 | 199.352 |
| Cold two-proof process seconds | 371.81 | 359.41 |
| Peak RSS GiB | 37.17487 | 37.17482 |

The AES proofs have 3,888 and 3,376 bytes of headroom below 128 KiB.
Their 128-byte reductions relative to the BLAKE3 samples come from Merkle
authentication-path variation, not a changed schedule or smaller nonce format.
Compact encoding removes exactly 5,824 bytes from each paired full proof.
Initial source storage remains 3 GiB. Retained outer field workspace remains
11,542,761,128 bytes; retained PCS workspace remains 3,861,127,223 bytes.

The observed mean proving time is 3.51% lower than the prior sample. The
measured grinding reduction explains about 1.81 of the 5.76-second difference;
other phases also vary. Different transcript keys and nonces prevent treating
the observed 5.12-fold grinding-time ratio as an equal-work speedup. The
[controlled primitive benchmark](AES_GRINDING_BENCHMARK.md) measured 6.3-fold
candidate throughput on this host.

## Validation and security scope

Linux passed 49 crypto tests, 39 WHIR tests, nine outer-proof tests, 27 default
adapter/driver/sweep tests and 26 legacy-wrapper tests. Windows passed the
default tests and all three legacy-profile selections. Kernel tests cover the
FIPS AES-256 vector, 20,480 independent block comparisons, boundary counters,
all supported predicate widths and first-valid nonce agreement. Integration
tests cover transcript agreement, changed messages/labels, invalid nonces,
fork separation and counter exhaustion.

Separate public-only verifier processes accepted both compact proofs and both
full references. Rejection checks covered changed statements and keys, altered
proof bytes, malformed lengths and wrong registration, followed by positive
replay. Frozen and rebuilt BLAKE3 verifiers accepted the previous proof.
AES and BLAKE3 registrations rejected each other in both directions.

The ledger records the [conditional AES accounting](AES_GRINDING_ACCOUNTING.md)
and its classical ideal-cipher/ideal-transcript assumptions. The baseline
coefficient remains 100.4333 bits; applying the conservative transfer at total
oracle budget 2^100 gives approximately 100.346 normalized bits. These are
query-budget coefficients, not unconditional failure probabilities. The
inherited complete-system Fiat–Shamir premises and full-rate agreement
conjecture remain. Changing the default does not discharge those obligations.

[Reproduction records](results/aes-grinding-default/README.md) pin the exact
13-file code overlay, baseline source manifest, binaries, tests, public
receipts and byte audits. The downloaded archive and every report hash were
checked. No commits or pushes were made.

Next, rerun the communication/latency sweep with measured AES grinding cost,
keeping source storage fixed. Select any stronger grinding schedule from that
frontier and validate it with complete proofs before changing the parameters.
