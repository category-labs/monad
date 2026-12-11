# Transcript-keyed AES grinding: accounting and benchmark

AES-256 feed-forward processes grinding candidates about **6.3 times faster**
than the batched BLAKE3 comparison on Peach. Both VAES implementations achieve
approximately **1.36 ns/candidate**, versus **8.58 ns/candidate** for BLAKE3.
This is a primitive benchmark. Subsequent complete proofs and the default
integration are documented in [the integration report](AES_GRINDING_INTEGRATION.md).

The [security accounting](AES_GRINDING_ACCOUNTING.md) covers adaptive prefixes,
advance key queries, repeated keys, forward/inverse cipher queries, and both
orders of ticket/challenge exposure in the ideal-cipher/ideal-transcript model.
It is a conditional transfer of the grinding terms, not a new theorem for the
complete wrapper's Fiat–Shamir transform. That inherited compiler obligation
and the full-rate agreement conjecture remain explicit.

## Security result

Derive a 256-bit AES key from the transcript at each grinding point, then hold
it fixed during that nonce search. The predicate is the first g bits of
`AES256_K(LE64(n) || 0^64) XOR (LE64(n) || 0^64)` being zero. Expand the key
once, absorb the accepted nonce, and derive later challenges in the existing
order. A statement-only key would not bind the work to later prover messages.

Besides key prequery/collision accounting, the transfer needs an inverse-query
term: the adversary can inspect bad proof challenges first and try to complete
their tickets with inverse AES queries. For one phase with bad-challenge
probability delta, H challenge exposures, D cipher queries, D_inv inverse
queries, and at most M exposed pairs under any key, the derived bound is

    delta * [2^-g * (H+D)/(1-M/2^128) + H*D_inv/(2^128-M)]

plus the separately bounded key exception. This is stronger accounting than
treating feed-forward AES as an unrestricted random oracle.

Under the existing compiler premise, the conservative envelope for the current
24/26-bit profile has a normalized coefficient of approximately **100.346 bits**
at total oracle budget Q = 2^100, compared with the baseline coefficient
100.433 bits. The coefficient multiplies the query budget; it is not an
unconditional 2^-100 failure bound at that budget. At Q = 2^64 the inverse
relative correction is only 2^-40. The calculation includes the 256-bit key
exception term and is reproducible with `accounting.py`.

This direct target-search analysis does not impose a blanket 64-bit birthday
ceiling from AES's 128-bit block width. It also does not establish quantum
security, ordinary-model security from a secret-key AES assumption, or the
complete custom ZK protocol's Fiat–Shamir theorem.

## Measured comparison

Measurements used Peach's Ryzen 9 7950X, CPU 0, boost disabled, the userspace
governor, Rust 1.94.1 and `-C target-cpu=native`. Both project benchmark locks
were held. All runs were sequential. Each controlled sample evaluates exactly
16,777,216 candidates; the table reports medians of seven samples per backend.

| Backend | ns/candidate | Million candidates/s | Speedup over BLAKE3 |
|---|---:|---:|---:|
| Batched BLAKE3 | 8.576 | 116.6 | 1.00x |
| AES-256, AES-NI eight states | 2.475 | 404.1 | 3.47x |
| AES-256, VAES-256 eight vectors | **1.364** | **733.1** | **6.29x** |
| AES-256, VAES-512 eight vectors | 1.367 | 731.8 | 6.28x |

VAES-256 and VAES-512 are effectively tied on this host. Prefer VAES-256 for
the first integration rather than attributing meaning to their 0.2% difference.
An ending BLAKE3 control measured 8.487 ns/candidate, 1.04% below the starting
control. That temporal difference is small relative to the observed speedup.
AES-256 key expansion averaged **24.88 ns/key** across 100,000 keys.

The harness includes candidate construction, AES feed-forward or BLAKE3 hashing,
predicate checks and a checksum over every candidate. Key/seed preparation is
outside the controlled loop and measured separately. The BLAKE3 path uses the
same pinned 1.8.5 `Platform::hash_many` kernel, batch size 128 and 64-byte input
layout as the wrapper: 32-byte seed, LE64 nonce, then zero padding. Its outputs
match ordinary BLAKE3 and the archived production fixture checksum. It is not
a scalar BLAKE3 comparison.

The AES kernels retain eight independent vector states and explicitly unroll
all fourteen rounds. They have no per-nonce allocations or dynamic dispatch.
The predicate uses a prepared mask; no per-candidate leading-zero count is
needed. The initial leading-zero version is archived in `initial-clz/`; both
versions returned identical large-search nonces. No production kernel was
modified to obtain these results.

## Actual nonce searches

Each primitive also ran the same eight deterministic event seeds: four searches
at 24 bits and four at 26 bits. Every returned nonce passed verification.

| Primitive | Evaluated candidates | Total seconds | Aggregate ns/candidate |
|---|---:|---:|---:|
| BLAKE3 | 247,967,232 | 2.084 | 8.404 |
| AES-256 VAES-512 | 436,516,864 | 0.666 | 1.526 |

Different primitives have different valid nonces. AES happened to evaluate
1.76 times as many candidates in this sample; the ratio of total search times
is therefore not the equal-work speedup. The controlled test supplies that
comparison. Search timing includes key preparation and finding the stopping
position; deterministic benchmark seeds are not production entropy.

At the current profile's expected 335,544,320 trials, controlled throughput
projects **0.458 seconds for VAES-256 versus 2.878 seconds for BLAKE3**. These
are component projections, not measured complete proof timings. The accepted
wrapper's actual two-proof sample averaged 2.244 seconds grinding out of
164.01 seconds proving. Faster grinding alone will not make the whole prover
six times faster; its larger potential is enabling more grinding for fewer
authentication queries.

## Correctness, provenance and next step

Four test groups passed on Windows and Linux: the FIPS-197 AES-256 vector;
20,480 block cases against the independent RustCrypto AES-256 implementation
using 32 keys and five counter starts, including the final 128 counters;
BLAKE3 candidate-format/production-checksum agreement; and first-valid nonce
checks against the scalar verifier at small difficulties. All AES backends
agree on each controlled sample's checksum and hit count. Standards reference:
[NIST FIPS 197](https://doi.org/10.6028/NIST.FIPS.197-upd1).

The prototype lives in Hypercat's `exploration/aes-grinding-bench`. The
[records](results/aes-grinding/README.md) pin the source bundle, Cargo lockfile,
binary, host, tests, raw samples and summaries. For this isolated benchmark,
neither the production grinder nor the accepted wrapper registration changed.
No commits or pushes were made.

The subsequent default integration uses the validated VAES-256 kernel with
a distinct profile, transcript separation and complete proof verification.
Its [report](AES_GRINDING_INTEGRATION.md) records those results. Production
qualification still requires discharging the inherited compiler/transcript
premises documented in the conditional accounting.
