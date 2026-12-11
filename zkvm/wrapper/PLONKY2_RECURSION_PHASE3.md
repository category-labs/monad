# Genuine ZisK recursion: measured 36,759-byte submission

2026-12-08. The rebuilt ZisK application fixture passed source validation,
full recursive proving, and independent public verification. This completes
the functional phase 3 gate in the [recursion plan](RECURSION_PLAN.md).
The [sealed baseline](PLONKY2_BASELINE_FREEZE.md) preserves the exact result.

The accepted source has 336,368 wires, 167,454 ordinary constraints, 18,202
custom-gate applications, and 68 public field words. The new registration is
`monad-zisk-l2-rebuild-20261208-r1cs6f0e13ff0c7e`. The source R1CS hash begins
`6f0e13ff0c7e`; the complete identity is in the freeze record. The lost historical
fixture is not substituted or asserted equivalent.

| Stage | Padded rows | Stock compact bytes | Prove seconds |
| --- | ---: | ---: | ---: |
| ZK-enabled native leaf | 524,288 | 176,130 | 48.501 |
| Standard recursion 1 | 8,192 | 125,520 | 0.544 |
| Standard recursion 2 | 8,192 | 120,461 | 0.535 |
| Standard recursion 3 | 4,096 | 116,286 | 0.305 |
| Rate-1/128 layer | 4,096 | 65,984 | 3.456 |
| Terminal Keccak/FRI | 4,096 | 37,034 | 34.163 |

Total wrapper elapsed time was 141.016 seconds, including circuit construction
and verification. Peak resident memory was 22.66 GiB. These are one server run's
observations; they exclude upstream ZisK proving. Child proofs are not included
in the final submission.

The submission codec removes 544 bytes of public field words from the stock
compact proof, then adds the 209-byte statement and 60-byte envelope:
`37,034 - 544 + 209 + 60 = 36,759` bytes. The verifier reconstructs all public
words from that statement and the trusted application profile.

| Final submission component | Bytes |
| --- | ---: |
| Initial and folded Merkle authentication | 18,975 |
| Initial queried values | 11,424 |
| Opening claims | 3,296 |
| Folded queried values | 1,568 |
| Terminal polynomial | 1,024 |
| Commitment caps | 125 |
| Grinding witness | 8 |
| Compact framing | 70 |
| Statement and envelope | 269 |
| **Complete submission** | **36,759** |

The deterministic complete bound is 37,359 bytes at the emitted geometry.
The separately registered verifier is 1,099 bytes; transmitting it each time
would give 37,858 bytes for this sample. Verifier registration authorization and
transaction framing are separate deployment concerns.

The original run recorded three independent positive replays and seven negative
rejections. Two negatives reached caught upstream decompression panics. The
clean recovery subsequently added two positive replays and four controlled
negative cases. Recovery rebuilt the verifier offline from saved sources and
dependencies. A clean repeat of full proving remains outstanding.

The source compiler uses native Goldilocks operations. It represents ZisK's
cubic extension in three coordinates, while the proof system uses a quadratic
extension. No curve assumption or nonnative Poseidon is introduced. The WHIR
backend remains a separate frozen comparison; this chain does not verify WHIR.

Phase 4 remains open. Its [implementation audit](PLONKY2_SECURITY_AUDIT.md)
separates compiler evidence, leaf privacy, recursive soundness, transcript
assumptions, and deployment obligations. Upstream parameter scores are not a
security theorem for the composition. The 37 KB result is an experimental
size baseline, not a certified ZK or 128-bit profile.
