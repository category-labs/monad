# Scaling result: the reference schedule misses the wrapper targets

The small 86-KiB proof does not extrapolate to the full wrapper. The actual
adapter has three `2^24`-row witness tables, cubic gates, five public selector
columns, and a 659-element outer mask pool. A geometry model now
uses those dimensions and the reference's exact auxiliary carry recurrence.

| Full-scale schedule | Expected complete proof | Inner interactive ledger |
| --- | ---: | ---: |
| Implemented common code domain | 1,177.49 KiB | 63.21 bits |
| Hypothetical per-stage domains | 593.80 KiB | 87.92 bits |

Both retain four-way folds, 144 queries, extension-field source storage,
agreement 0.6, unique-decoding lists, and no grinding/capacity credit. The
per-stage schedule has not been implemented. Its ledger is a specialization
of the current event formulas, not a compiled or composed security claim.

The per-stage expected non-authentication payload alone is 126.50 KiB. That
leaves about 1.50 KiB for authentication at a 128-KiB total, while its modeled
Merkle boundary costs about 467.30 KiB. We need a different schedule and
accounting, not only a smaller path encoding.

The low ledger figures identify what the current bounds cannot substantiate;
they are not attacks. In the common-domain model, later low-degree codes on
the huge domain make the chosen MCA bound particularly loose. In the
per-stage model, initial scalar-fold MCA terms dominate. Increasing query
counts does not directly improve those terms.

## Larger verified instance

The actual masked MulPerm/native-ZK fixture now runs 4,096 rows with five
switches and a 32,768-row common code domain. It uses quadratic gates and
261 private mask elements, so it remains distinct from the cubic ZisK target.

- Measured complete compact proof: **289,700 bytes / 282.91 KiB**.
- Modeled expected size for that exact profile: **289,243.64 bytes**.
- Difference: **456.36 bytes / 0.16%**, from sampled query structure.
- Full-path proof: **548,964 bytes**.
- Full and compact proofs passed verification in separate processes.
- The default 64-row verifier profile rejects the larger proof.
- All **23 release tests** passed.

Both accepted encodings replay to:

    c9af39cc4ec00254d7516c935f5e7916a769365bfc57d8b92fc9bbcebcecbfd9

The measured instance has about 90.72 bits in the inner-only interactive
ledger; it is a scaling test, not a 100-bit security claim. No latency
benchmark or full ZisK run was performed.

## Implementation and next step

Hypercat's `exploration/november-zk-iop/src/scaling.rs` computes exact expected
Merkle boundary sizes for uniform queries with replacement. Tests check
the formula by exhaustive small-tree enumeration, match mask and outer-wire
sizes against the actual kernels, and keep full-scale planning separate from
allocation-permitting validation. The original proof formats are retained.

The full target would require 768 MiB for the lifted main tables and 8 GiB
for the initial tree's retained rows/nodes, before FFT temporaries or the
destination. Its current compact decoder would allocate another 4.125-GiB
tree buffer. These are further reasons to settle the schedule before a
full-scale execution.

Next: cost alternative fold widths and per-stage query schedules, identify
the required privacy argument, and obtain a defensible 100-bit full-scale
bound. Shrinking domains is one necessary improvement, but the model shows
it cannot achieve the communication target by itself.

Detailed formulas and reproduction commands are in Hypercat's
`exploration/november-zk-iop/SCALING.md`. The sweep, emitted proofs, logs, and
source hashes are in [results/november-scaling](results/november-scaling/README.md).
