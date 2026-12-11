# Goldilocks wrapper prover profile

Measured 2026-12-01. **MulPerm consumes 90% of the accepted wrapper's
proving time. Its second sumcheck's group round 1 consumes 47% alone.**
Two sequential profiled proofs took 395.073 and 395.278 seconds. Both passed
the original uninstrumented verifier, including the existing rejection
suite for the first proof. The complete security ledger is byte-identical
to the accepted [Phase 3 baseline](PHASE3_STATUS.md).

## Measured costs

The following disjoint outer-phase times are means of the two prover calls.
They exclude preprocessing, witness generation, serialization and verification.

| Outer phase | Seconds per proof | Share of prover call |
|---|---:|---:|
| MulPerm, including the masked gate argument | 355.55 | 89.97% |
| ZK-WHIR PCS opening | 25.68 | 6.50% |
| Witness commitment | 11.56 | 2.92% |
| Terminal evaluations | 1.83 | 0.46% |
| Mask precommitment and statement transcript | 0.56 | 0.14% |
| Complete prover call | 395.18 | 100% |

MulPerm's largest measured details are:

| Detail | Seconds per proof | Share of complete prover call |
|---|---:|---:|
| Second sumcheck: group round 1 | 185.38 | 46.91% |
| Second sumcheck: flattened-variable messages | 69.21 | 17.51% |
| First sumcheck: messages, including gate messages | 47.37 | 11.99% |
| Second sumcheck: bindings, including table materialization | 18.33 | 4.64% |
| Second sumcheck: group round 0 | 11.33 | 2.87% |
| First sumcheck: bindings | 9.08 | 2.30% |

These detail rows are disjoint. The first and second sumcheck totals are
56.44 and 284.24 seconds; those totals include their listed children and
must not be added to them. Second-table materialization accounts for
10.68 seconds within second bindings. Preparation accounts for most of
the remaining MulPerm time.

Within the PCS opening, destination encoding takes 19.65 seconds across
two code switches, approximately 76.5% of the opening. The enclosing
code-switch commitment timer is 20.06 seconds and includes that encoding.
WHIR's source-commitment encoding and Merkle timers take 5.32 and 4.99
seconds within the outer witness-commitment phase. WHIR counters overlap
outer phases and each other; their aggregate sum is not an additional cost.

CPU sampling independently supports the timer attribution. The recorded
83,810 user-cycle samples reported zero lost samples. Flat self-cycle
shares across the whole sampled process were:

| Symbol | Sampled user-cycle share |
|---|---:|
| `multiply_quadratic` for polynomial coefficients | 29.14% |
| `multiply_linear`, two reported entries combined | 22.65% |
| `SecondSumcheckKernel::write_round_message` | 17.97% |
| Goldilocks extension radix-8 FFT | 4.76% |

Those percentages cover preprocessing and both proofs, whereas the phase
tables cover only `Snark::prove`. Flat self percentages exclude callees;
the separate caller report contains inclusive stacks. No cache-miss or
instruction-count experiment was run, so this profile alone does not
establish a compute-versus-bandwidth classification.

## Why the group round is expensive

The relation has 2^24 rows and three copy columns padded to four, giving
a 2^26-cell flattened domain. MulPerm partitions its 26 coordinates into
groups of sizes `[7, 7, 6, 6]`.

The [second sumcheck kernel](../../../hypercat/hypercat/src/ml_plonk/hyper/mulperm.rs)
has a specialized second-group-round path for four groups whose widest
group has exactly five bits. This circuit uses the generic seven-bit path. Its specialized
precomputation and cell timers record zero calls, confirming that dispatch.
For each of the 2^26 cells, the generic path reconstructs folded index
values, builds seven quadratic factors, multiplies their coefficient
polynomials, and accumulates the weighted message.

The five-bit implementation precomputes factor products. Extending its
all-but-last-factor table directly would require approximately 3.25 GiB
for six factors and is not a cache-sized substitution. Smaller split
tables or fixed-degree batched coefficient kernels offer a more plausible
starting point. Their speed is not established by this profile.

## Recommended next implementation

The follow-up [kernel experiment](KERNELS.md) implements isolated coefficient,
evaluation, grouped evaluation, and AVX-512 evaluation candidates. Its records
compare exact round messages; production dispatch remains unchanged.

Specialize the Goldilocks-quadratic second-group-round kernel for the
seven-bit shape while retaining the portable fallback. Preserve the exact
coefficient order, mask handling and transcript. Use bounded tables or
tiles, fixed-degree arithmetic and explicit batching; compare lookup
locality against convolution cost before retaining a large pattern cache.

Validate exact round-message equality against the portable implementation
on reduced and real shapes. Then rerun the complete proof serially and
verify its canonical encoding with the accepted verifier. The next measured
targets are the 69.21-second flattened-variable messages and 47.37-second
first messages, which also perform coefficient multiplication.

With every other stage fixed, even a zero-cost group round 1 leaves
**209.80 seconds**. Zero-cost MulPerm would leave **39.62 seconds**.
These are accounting limits for isolated improvements, not predictions
or protocol lower bounds. Reaching the latency target requires broader
work after the dominant kernel is addressed. No kernel optimization was
implemented during this profiling task.

## Measurement and reproduction

The opt-in adapter feature `profile-internals` forwards only Hypercat's
profiling feature. Hypercat exposes `profiling::{hyperplonk, whir}` without
enabling `bench-internals` or changing kernel-selection policies. Timer
capture surrounds each prover call; JSON allocation and writing occur
after the measured call. Default builds have no profiling capture.

```sh
cargo build --release --locked --features profile-internals \
  --manifest-path zkvm/wrapper/adapter/Cargo.toml --bin wrapper
wrapper prove circuit.r1cs raw-witness.bin expected-statement.bin profile.json fresh-output-directory
```

The driver writes `profile-0.json` and `profile-1.json` beside its prover
report. Timers operate on the current thread. Outer phase timers are
disjoint; detail timers are nested. WHIR hiding operations primarily use
detail timers, so a zero WHIR top-level phase total does not mean zero work.

The same proving process was sampled using `cycles:u` at 99 Hz with
4,096-byte DWARF call stacks. All proof and verification runs were serial,
under the existing Phase 3 host lock. The Ryzen 9 7950X host allowed CPUs
0–15, used `acpi-cpufreq` with the `userspace` governor, and reported boost
disabled. The prover used one core; no GPU was used. Its peak RSS was
44,415,288 KiB, approximately 42.36 GiB.

The sampled process took 856.40 seconds including preprocessing, both
proofs, teardown and profiler work. The original uninstrumented proof
calls took 390.46 and 394.90 seconds. These few runs do not isolate profiler
overhead or constitute benchmark medians.

All 22 adapter tests passed with profiling enabled on Windows and Linux;
the default binary also passed its build check. The root audit matched
all 793 source files and 26 exported record hashes. Relative to the accepted
snapshot, only the adapter feature declaration, wrapper timer capture and
Hypercat timer exports changed. No proof parameters or arithmetic kernels
changed. The original verifier accepted both submissions and reproduced
the baseline ledger.

[Public records](results/profile/README.md) contain the profiles, CPU
sample summaries, exact source/build identities, and verification receipts.
The private run cache is `/home/prindal/.cache/zisk-wrapper-phase3-profile`;
the accepted runs are `prove.IAUBzopa` and `verifier.RPv5VpG2`. Raw sampled
stacks, proof binaries and private inputs remain there. Nothing was committed
or pushed. The profiling task does not start Phase 4 or Phase 5.
