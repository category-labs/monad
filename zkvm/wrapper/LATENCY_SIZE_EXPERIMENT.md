# Measured latency-size profile

Follow-up: the [fixed-storage grinding experiment](GRINDING_MARGIN.md) tested
24/26-bit grinding and verified 124.33/124.83-KiB complete submissions. The
measurements below record the preceding 20/21-bit profile.

The 134.65-KiB projected schedule produced complete compact submissions of
**138,176 and 138,496 bytes (134.94 and 135.25 KiB)**. Both passed public-only
verification, as did their paired full encodings. Mean proving time was
**158.20 seconds**, compared with **157.42 seconds** for the accepted baseline.
The observed mean size reduction is **7.01%**, or **10.19 KiB**, with a 0.50%
increase in the two-call mean proving time. These small timing differences are
not established regressions or improvements from a statistical benchmark.

The experiment ran on 2 December 2026, sequentially on Peach CPU 0 with boost
disabled and the same recorded userspace governor. It retained the pinned
circuit and accepted witness. [Records and replay scripts](results/latency-size-experiment/README.md)
contain source hashes, build logs, verifier receipts, byte audits and profiles.

## Implementation and profile identity

The adapter feature `latency-size-experiment` selects the candidate at compile
time. Default builds retain the accepted direct-selector profile. The candidate
has a distinct profile name and PCS transcript domain; its manifest, PCS
parameter identity and outer parameter identity differ from the baseline.
The registered circuit, source profile, relation identity and selector digest
are unchanged.

Both configurations use arity 16, source grouping `[3]`, terminal dimension
256, fresh-main leaf width four, initial log blowup three and five actual
private claims. The candidate changes:

| Parameter | Accepted default | Experiment |
|---|---:|---:|
| Claim capacity | 10 | 5 |
| Mask log blowup | 11 | 12 |
| Fold grinding bits | 16 | 20 |
| Query grinding bits | 20 | 21 |
| Switch queries | 28, 15, 13 | 28, 14, 11 |
| Final queries | 18 | 12 |
| Mask queries | 8 | 7 |

The cryptographic verifier and encoding algorithms are unchanged. Hypercat
adds diagnostic timers around complete fold/query nonce searches. These timers
compile out without `profile-internals`; they introduce no per-nonce work.

## Measurements

| Measurement | Accepted default | Experiment |
|---|---:|---:|
| Complete compact bytes | 148,752 / 148,784 | **138,176 / 138,496** |
| Paired full bytes | 155,568 / 155,600 | 144,080 / 144,400 |
| Proving seconds | 157.334 / 157.502 | **157.984 / 158.417** |
| Verification seconds after loading | 3.654 / 3.601 | **3.577 / 3.576** |
| Cold verifier load seconds | 17.651 / 17.607 | 17.562 / 17.555 |
| Cold first submission seconds | 199.640 | 198.958 |
| Cold two-proof process seconds | 358.92 | 359.10 |
| Process peak RSS | 36.976 GiB | **37.175 GiB** |
| Retained PCS workspace | 3,651,426,135 bytes | 3,861,134,036 bytes |

The retained outer field workspace remains 11,542,761,128 bytes. These
workspace counts are components of memory usage, not additional allocations
to add to peak RSS. The cold first-submission timer includes relation setup,
preprocessing and serialization. Source ZisK proving is excluded: its accepted
proof/witness is supplied. Two internally profiled calls are not benchmark
medians or complete L2 batch measurements.

The first compact proof decomposes as follows:

| Component | Bytes |
|---|---:|
| Merkle siblings | 67,488 |
| Opened field values | 26,512 |
| Terminal disclosures | 21,824 |
| Other PCS payload and framing | 12,139 |
| Outer proof, statement and header | 10,213 |
| **Total** | **138,176** |

The second proof adds 320 bytes of Merkle siblings. Compact encoding omits
exactly 5,904 fresh-value bytes from each paired full proof. The model predicted
137,882.443 complete bytes; the measured proofs are 293.557 and 613.557 bytes
above that expectation. Fixed payload and framing match the projection exactly.
Random query positions affect shared authentication paths, so the expected
size is not an acceptance ceiling.

## Compute implications

Fold/query grinding took **0.1256 and 0.1963 seconds** in total, averaging
**0.1610 seconds**, or **0.102% of proving time**. The counters confirm four
fold searches and four query searches per proof. There was no separate
grinding timer in the archived baseline, so these measurements do not establish
a measured baseline-to-candidate grinding ratio.

Source encoding averaged 5.286 seconds and its Merkle construction 5.149
seconds. Destination encoding averaged 21.535 seconds. Fresh mask encoding
averaged 0.655 seconds, compared with approximately 0.327 seconds in the first
archived baseline proof. The doubled mask domain has a measurable local cost,
but the overall prover remains dominated by other work. Diagnostic details
overlap enclosing phases; their totals must not be added indiscriminately.

The small absolute grinding cost changes the next experiment's priority.
Prefer increasing grinding with unchanged source domains before doubling
source storage. The existing sweep contains a **127.6849-KiB** expectation at
fold/query grinding 24/24, initial log blowup three and mask log blowup twelve.
That schedule uses queries `[27,14,9]`, eight final queries and seven mask
queries. Its expected nonce-work ratio is 30.12 relative to the accepted
baseline, but that ratio alone does not predict whole-prover time.

That candidate has only about **323 expected bytes of headroom** below 128 KiB;
the observed deviations in this experiment are large enough to consume it.
The next step is a refined grinding-only search with the source domain fixed,
seeking more size margin, followed by a complete proof and verification. Keep
the doubled-source 127.08-KiB candidate as a comparison if that search fails to
provide an acceptable latency/size tradeoff. This further grinding-only candidate has not been implemented or timed.

## Security and validation

The complete ledger gives **100.13378395186186 bits** of conditional interactive
knowledge soundness and **126.999999999328 bits** of statistical honest-verifier
privacy under ideal primitives. This preserves the requested 100-bit comparison
threshold; the baseline's numeric soundness bound was 100.58120303417695 bits.
The full-rate agreement conjecture, aggregate BLAKE3 binding assumption
(including selector-table binding), and Fiat–Shamir/interactive qualifications
remain. The 128-bit security profile is still unimplemented.

Linux passed 39 WHIR tests, nine outer-proof tests, and 26 adapter tests for
each of the default and candidate builds. Windows passed 26 candidate adapter
tests with and without profiling. The separate public verifier accepted both
compact proofs and both full encodings. Rejection checks covered changed
statements, keys, proof bytes, malformed lengths and wrong registration, then
replayed a valid proof successfully.

Both the frozen accepted verifier and rebuilt default verifier accepted the
original baseline proof. Candidate and default builds rejected each other's
registered profiles. The independent wire audit accounts for every byte, and
the paired audit checks that compact and full forms agree on nonfresh fields
and authentication siblings. Prover and verifier ledgers agree and reproduce
the sweep's projected security bound.

The source audit reconciles the overlay against 793 original source files and
the accepted direct-selector overlay. No commits or pushes were made. The
default profile remains unchanged; the measured candidate is explicitly opt-in.
