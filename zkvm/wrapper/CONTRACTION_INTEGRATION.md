# Sparse contraction in the complete wrapper

Measured December 1, 2026. The integrated prover generated two complete
wrapper proofs in **209.74 and 210.07 seconds**. The unchanged, accepted
verifier binary verified both using only public material. Its rejection
suite also passed. Mean proving time fell from 392.68 to **209.90 seconds**:
**1.87x faster**, or **46.55% less time**.

These measurements start from the existing verified ZisK proof witness.
They cover the full outer wrapper, including its PCS and masking, but do not
include generating the underlying ZisK proof. Both proofs ran sequentially
on one pinned Ryzen 9 7950X core with boost disabled; no GPU was used.

| Measurement | Seconds |
|---|---:|
| First complete proof call | 209.740 |
| Second complete proof call | 210.067 |
| Cold start to first written submission | 267.106 |
| Cold process: setup, two proofs, writes, teardown | 479.27 |
| Existing verifier: verification alone, first / second | 3.565 / 3.585 |
| Existing verifier: fresh process, normal second verification | 19.45 |

Cold time to the first submission includes input handling, validation,
preprocessing, workspace construction, proving, encoding and writing.
Adding the separately measured normal cold verifier process gives
**286.56 seconds** from cold prover start through cold verification. This is
a sum of two measured intervals, not a single orchestration timer. The first
verifier process also ran rejection tests, so its total is not a normal
single-verification latency.

The submissions contain 291,348 and 290,484 bytes. Fresh randomness changes
proof content and can change Merkle authentication size; the wire format is
unchanged. Peak prover RSS was 44,717,400 KiB (**42.65 GiB**). The sparse plan
retains 309,188,772 bytes (294.9 MiB) for this circuit. It is prepared once;
the aggregate preprocessing stage took 46.54 seconds, including fixed
commitments. Plan construction was not timed separately in this full run.

## Integration and measured work

`GoldilocksQuadraticMulPermKernel` prepares the destination-ordered sparse
plan from the validated public copy permutation in `ZkHyperPlonk::preprocess`.
It dispatches only for the four-group, seven-bit second group round. The
other rounds use the portable implementation. The kernel reuses the existing
equality table and writes the same compressed polynomial coefficients.

| Profiled work, mean of two calls | Previous seconds | Integrated seconds |
|---|---:|---:|
| Target second group round | 185.38 | 1.05 |
| All MulPerm work | 355.55 | 170.22 |
| Second sumcheck flattened-variable messages | 69.21 | 69.79 |
| First sumcheck messages | 47.37 | 47.05 |
| PCS opening | 25.68 | 25.59 |

The sparse precompute and contraction hooks each ran once per proof.
The existing equality-table preparation remains a separate 2.11-second
stage; it is not added again inside the 1.05-second round. The target round
and message counters are nested within MulPerm and must not be summed with
its total. Internal timers were enabled; no CPU sampler ran. These are two
individual calls, not benchmark medians. The earlier instrumented proof mean
was 395.18 seconds; comparison with that run gives a 1.88x speedup.

## Compatibility and validation

The accepted verifier executable has SHA-256
`6ba54fa92d1620787c68577d2cf972ba61962f34a56ac9d2f529130af228d15a`.
Its hash was checked before and after the run. It accepted both fresh proofs
in a separate public-only directory and reproduced the unchanged security
ledger. Its checks rejected changed statements and program keys, proof
mutations, truncated/trailing encodings and wrong registration; positive
replay afterward succeeded.

The sparse cache is excluded from parameter hashing, transcript inputs and
proof encoding. Fresh fixed commitments still randomize each preprocessing
run's package identity. Compatibility therefore checks the registered
circuit, relation, profile and PCS identity, followed by verification using
the new manifest's digest. It does not require identical package hashes
across runs. The existing conditional security profile is unchanged; this
optimization does not increase its security target or establish new claims.

All 23 focused MulPerm tests and 22 adapter tests passed on Windows and Linux.
The reduced-domain differential test checks sparse dispatch and exact
portable-message equality. Formatting and default-feature build checks passed.
Local and remote audits checked all 793 baseline source files and identified
the same seven modified files; the complete overlay contains 15 files.

[Records and reproduction](results/contraction-full/README.md) include the
source snapshot, binary hashes, profiles, verifier receipts, raw timings and
derived summary. The work remains uncommitted on `rindal/zisk-wapper`.

The follow-up [flattened-variable reduction](X_MESSAGE_REDUCTION.md) addresses
the 69.79-second message computation and records a new complete-proof run
with the same accepted verifier. Protocol-level removal of the second
sumcheck remains a separate design change, as discussed in
[SPARSE_CONTRACTION.md](SPARSE_CONTRACTION.md).
