# Local Plonky2 terminal-compression probe

This experiment measures complete recursive proof encodings on a small arithmetic
fixture. It tests whether Plonky2's terminal-compression architecture is a useful
direction for the ZisK wrapper. The smallest observed final proof is **41,004
bytes (40.043 KiB)**. All five cases pass fresh-process verification. The
experiment does not execute the ZisK verifier circuit.

## Setup and statement

The checkout is `C:/Users/peter/repo/plonky2`, pinned to upstream commit
`5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f` on `codex/plonky2-size-eval`.
The only added source is
[`plonky2/examples/size_probe.rs`](C:/Users/peter/repo/plonky2/plonky2/examples/size_probe.rs);
upstream implementation files are unchanged. The native Windows release build
uses Rust `1.97.0-nightly (f53b654a8 2026-04-30)`,
`RUSTFLAGS="-C target-cpu=native"`, and eight Rayon threads on an Intel
i7-13700H with approximately 32 GB RAM, Windows 11 Home. See
[environment.json](results/plonky2-local/environment.json) and the build logs.
Proving runs are sequential.

The leaf proves knowledge of `x` with `x*x=y`, using witness `x=7`, public
`y=49`, and three public context values. Noop rows control its size. The default
leaf enables upstream ZK. Each subsequent circuit fixes its child's verification
key as circuit constants and carries all four public inputs forward. The chain
is leaf, ordinary Poseidon recursion, an ordinary rate-1/128 Poseidon wrapper,
then an ordinary size-optimized Keccak wrapper. The large-leaf case uses two
standard recursion stages. Normal leaves have 4,000 added noops; the large leaf
has 16,000.

The harness checks raw and compact proof round trips, decompression equality,
public-verifier-data serialization, and rejection after changing each public
input. A separate `--verify-only <directory>` invocation reads only saved final
proofs and public verifier data. That key must be trusted externally; the file
format does not authenticate it.

## Measurements

The unmodified upstream ignored test passes with **51,151 raw bytes** and
**45,313 compact bytes (44.251 KiB)**. Its whole test takes **15.45 seconds**,
including all proof stages and checks; this is not terminal proving time.
Evidence: [stock log](results/plonky2-local/stock-size-optimized.log).
Unlike the added probe, that test leaves child keys as private targets and has
no carried public statement.

| Case | Terminal rate / queries | Raw bytes | Compact bytes (KiB) | Terminal prove (s) | Chain stages (s) |
|---|---|---:|---:|---:|---:|
| ZK leaf, rate 8 | 1/256 / 10 | 51,183 | 45,345 (44.282) | 3.842 | 17.352 |
| Unmasked leaf, rate 8 | 1/256 / 10 | 51,183 | 44,595 (43.550) | 5.112 | 16.072 |
| ZK leaf, rate 7 | 1/128 / 12 | 58,721 | 50,127 (48.952) | 3.878 | 22.061 |
| ZK leaf, rate 9 | 1/512 / 9 | 47,864 | 41,004 (40.043) | 11.234 | 32.016 |
| Large ZK leaf, rate 8 | 1/256 / 10 | 51,183 | 43,995 (42.964) | 6.524 | 31.666 |

Rows by stage are **16,384 → 8,192 → 4,096 → 4,096** for each normal
ZK-leaf case; **4,096 throughout** for the unmasked leaf; and
**32,768 → 8,192 → 4,096 → 4,096 → 4,096** for the large ZK leaf.
Every terminal uses `[3,3]` folds. All rate-8 cases have the same raw size;
their compact-size differences come entirely from authentication-path sharing.

Each case directory under [results/plonky2-local](results/plonky2-local) contains
`run.json`, per-stage JSON reports, raw/compact proofs, and public verifier data.
See [summary.json](results/plonky2-local/summary.json). Chain-stage time sums
construction, preprocessing/build, and proving; it excludes checks, serialization,
and file I/O. Fresh-process compact verification takes 1.992–2.605 ms.
Timings are single observations, not statistically established comparisons.
Each emitted byte breakdown is checked against the actual serializer length.

Stock raw and the ZK-leaf/rate-8 compact proof decompose as follows:

| Component | Stock raw bytes | ZK-leaf/rate-8 compact bytes |
|---|---:|---:|
| Five commitment roots | 125 | 125 |
| Extension-field opening claims | 3,296 | 3,296 |
| Initial queried field values | 16,320 | 16,320 |
| FRI queried field values | 2,560 | 2,240 |
| Authentication digests | 27,750 | 22,200 |
| Terminal polynomial and grinding witness | 1,032 | 1,032 |
| Public inputs | 0 | 32 |
| Framing | 68 | 100 |
| **Total** | **51,151** | **45,345** |

The stock terminal has 4,096 rows, fold schedule `[3,3]`, and 64 terminal
coefficients. Compact encoding prunes shared paths, deduplicates queried leaves,
and omits inferable FRI values.
Both encodings exclude child proofs and externally supplied verifier/common
data. Each probe's saved final verifier/common data occupies 1,053 bytes.

## Security and interpretation

`KeccakGoldilocksConfig` uses **25-byte truncated Keccak-256 Merkle digests**.
Its Fiat–Shamir challenger uses a permutation constructed from full Keccak-256
outputs; it is not simply a 25-byte digest challenger. Public-input hashing uses
Poseidon, and child proofs use Poseidon commitments and transcripts. Terminal
Keccak therefore does not remove the chain's Poseidon assumptions.

The upstream configuration check uses the conjectured score
`queries * rate_bits + grinding_bits`. The three terminal settings score
104, 100, and 101 with 20 grinding bits. These are **not proven 100-bit
Johnson or composed Fiat–Shamir guarantees**. The pinned upstream README also
warns that its default Poseidon parameters may offer approximately 95-bit
security. A ZK configuration flag and successful verification are not a privacy
proof for the whole implementation.

An ordinary outer proof can preserve privacy when its entire witness is an
already-ZK child proof and public verifier computations. It does not hide a
non-ZK child automatically. The unmasked-leaf case is only a comparison.

Digest width contributes materially: holding the stock raw proof geometry fixed,
using 32-byte digests would add 7,805 bytes, giving 58,956 bytes. This is a byte
counterfactual, not a security certification. Enabling ZK on the terminal is also
substantial: upstream's blinding budget exceeds 4,096 and 8,192 rows at those
candidate degrees, before useful gates, for the stock rate-8/query-10 schedule.

Our current **108,584-byte (106.039 KiB) full-application bound** covers the
custom wrapper's full ZisK geometry and submission envelope, under its documented
capacity assumptions. These small Plonky2 fixture measurements are not a matched
workload or security comparison. Next, count the circuit needed to verify the
selected ZisK final proof directly in Plonky2, and normalize the chain's security
accounting. Those checks should precede further PCS retuning or claims about the
complete application's final size and latency.
