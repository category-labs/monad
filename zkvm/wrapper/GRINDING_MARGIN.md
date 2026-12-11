# Fixed-storage grinding reaches the 128-KiB comparison target

These are the historical BLAKE3 measurements. The current default is
[AES-256 grinding](AES_GRINDING_INTEGRATION.md); replay this registration with
`--no-default-features --features grinding-margin-experiment`.

Two complete compact submissions measured **127,312 and 127,824 bytes**, or
**124.33 and 124.83 KiB**, and passed public-only verification. Their respective
headroom below 128 KiB is **3,760 and 3,248 bytes**. Initial source codeword
storage remains **3 GiB**, and the source and mask domains are unchanged from
the preceding latency-size experiment.

The selected profile uses **24-bit fold grinding and 26-bit query grinding**.
Mean proving time was **164.01 seconds**, compared with 158.20 seconds for the
preceding profile. These two observed calls are 7.78% smaller in mean complete
size and 3.67% slower in mean proving time. They establish two successful samples,
not a maximum proof size or statistically stable latency difference.

The run took place on Peach CPU 0 on 2 December 2026, using the host benchmark
lock and the pinned accepted ZisK circuit/witness. [Reproduction records](results/grinding-margin/README.md)
include the search, exact sources, builds, receipts, profiles and byte audits.

## Selection and implementation

The shape-only search tried fold grinding 20 through 28 bits and query grinding
21 through 28 bits, fixing every other shape parameter. It accepted 54 of 72
schedules under the implemented geometry and conditional security checks.
The selection rule minimizes expected nonce trials among schedules with
expected complete compact size at most 126 KiB. Ties prefer smaller expected
bytes, then fewer fold bits.

| Expected size ceiling | Selected fold/query bits | Expected complete KiB |
|---|---:|---:|
| 128 KiB | 24/24 | 127.685 |
| 127 KiB | 21/26 | 126.033 |
| 126 KiB | **24/26** | **124.861** |
| 124 KiB | 22/28 | 123.970 |

This is a finite-grid comparison. In particular, the last row spends much more
nonce work to save less than one further KiB, making it unattractive as the
first latency experiment. The selected schedule supplies approximately
3.14 KiB of expected margin without changing the source or mask domains.

The adapter feature `grinding-margin-experiment` selects a distinct profile
name and PCS domain. It includes `latency-size-experiment` but overrides its
schedule; selecting only the latter reproduces the preceding profile. A build
with neither feature retains the original default. The circuit, relation,
source profile and selector digest are unchanged. The manifest, outer parameter
identity and PCS parameter identity distinguish the new registration.

| Parameter | Prior latency profile | Grinding-margin profile |
|---|---:|---:|
| Initial/mask log blowup | 3/12 | 3/12 |
| Fold/query grinding bits | 20/21 | 24/26 |
| Switch queries | 28, 14, 11 | 26, 13, 9 |
| Final queries | 12 | 7 |
| Mask queries | 7 | 7 |

Both use arity 16, terminal dimension 256, fresh-main leaf width four, source
grouping `[3]`, five private claims and five-claim capacity. The cryptographic
verifier and codec are unchanged. No Hypercat implementation changed in this
experiment; the nonce timers come from the previous integration.

## Complete measurements

| Measurement | Prior latency profile | Grinding-margin profile |
|---|---:|---:|
| Compact submission bytes | 138,176 / 138,496 | **127,312 / 127,824** |
| Paired full submission bytes | 144,080 / 144,400 | 133,136 / 133,648 |
| Proving seconds | 157.984 / 158.417 | **162.875 / 165.140** |
| Verification seconds after loading | 3.577 / 3.576 | **3.591 / 3.612** |
| Cold verifier load seconds | 17.562 / 17.555 | 17.888 / 17.891 |
| Cold first submission seconds | 198.958 | 204.907 |
| Cold two-proof process seconds | 359.10 | 371.81 |
| Peak RSS | 37.17474 GiB | **37.17487 GiB** |
| Retained PCS workspace bytes | 3,861,134,036 | 3,861,127,223 |

The retained outer field workspace remains 11,542,761,128 bytes. Source-domain
storage has not grown; the smaller query schedule slightly reduces PCS
workspace. Peak RSS includes other storage and should not be added to these
component counts. Proving uses the supplied accepted ZisK proof/witness; it
does not include source ZisK proving. The cold first-submission timer includes
wrapper setup, preprocessing and serialization.

Compact encoding removes exactly **5,824 bytes** from each paired full proof.
The size model predicted 127,857.513 complete bytes; the two emitted proofs
are 545.513 and 33.513 bytes below that expectation. Fixed payload and framing
match the projection exactly. Their mutual size difference is 512 bytes of
Merkle siblings. These observations do not bound variation in future proofs.

Grinding took **2.264 and 2.225 seconds**, averaging **2.244 seconds**, or
**1.37% of proving time**. Each proof performed four fold nonce searches and
four query nonce searches. The expected trial count is

    4 * 2^24 + 4 * 2^26 = 335,544,320.

Realized search time varies with the sampled nonces. The full proving-time
increase also contains variation in other phases: for example, source encoding
took 5.24 and 6.31 seconds. It would be incorrect to attribute the entire
5.81-second difference between the two-run means to grinding.

## Security and validation

The complete ledger reports **100.43332796790054 bits** of conditional
interactive knowledge soundness and **126.999999999328 bits** of statistical
honest-verifier privacy under ideal primitives. The requested 100-bit comparison
threshold is preserved. The full-rate agreement conjecture, aggregate BLAKE3
binding assumption (including selector-table binding), and Fiat–Shamir model
qualifications remain. **128 KiB is a size target; this does not implement the
planned 128-bit security profile.**

Linux passed 39 WHIR tests, nine outer-proof tests, 26 prior-profile adapter
tests and 27 candidate adapter/sweep tests. Windows passed 27 candidate tests
and 26 default-profile adapter tests. Separate public verifier invocations
accepted both compact proofs and both paired full encodings. Rejection tests
covered changed statements, changed keys, altered proof bytes, malformed
lengths and wrong registration, followed by successful positive replay.

Both the frozen prior latency-profile verifier and a rebuilt version accepted
its original proof. The prior and new profiles rejected each other's
registrations. The wire auditor accounts for every byte; the paired auditor
checks nonfresh fields and all authentication siblings. Prover and verifier
ledgers agree and reproduce the selected projection's security bound.

The exported archive and individual report hashes were checked locally. The
source overlay was reconciled against the 793-file original manifests and the
prior latency-size overlay. This change adds the new parameter selection and
search mode while preserving the existing profiles. No commits or pushes were
made.

## Next experiment

Keep this BLAKE3 profile as the measured sub-128-KiB comparison. The isolated
[transcript-keyed AES experiment](AES_GRINDING_BENCHMARK.md) measured about
6.3 times BLAKE3's candidate throughput, with benchmarks serialized. Its
[accounting](AES_GRINDING_ACCOUNTING.md) gives a conditional classical transfer
including inverse queries and key prequeries; the inherited complete-system
Fiat–Shamir premises remain to be discharged.

Next integrate a separately registered experimental AES profile and generate
a complete verified proof. At this schedule, even eliminating all grinding
would save only the measured 2.24 seconds; the larger opportunity is making
stronger grinding affordable for further communication reductions.
Retain a separate protocol identity for that experiment. Qualifying a hard
128-KiB acceptance ceiling additionally requires a conservative size bound or
an explicit policy for proofs exceeding the measured sample range.
