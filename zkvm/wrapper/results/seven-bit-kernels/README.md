# Seven-bit kernel measurements

Measured 2026-12-01. See [KERNELS.md](../../KERNELS.md) for the arithmetic
contract, candidate designs, timings, and limits of the synthetic fixture.
The recommended candidate is AVX-512 evaluation accumulation.

- `reduced.jsonl`: three serial samples over 2^20 cells.
- `full.jsonl`: two serial samples over 2^26 cells, each checking every
  coefficient against the existing portable round.
- `summary.json`: derived medians and speedups, including pattern extraction
  and preparation. The median of two full-size samples equals their mean.
- `full.time`: whole-process elapsed time, peak RSS, and exit status.
- `host.txt`, `binary.sha256`: machine, compiler, CPU policy, and executable.
- `test.log`, `default-check.log`, `build.log`: Linux validation and build logs.
- `source-files.sha256`, `source-overlay.tar.gz`: exact eight-file experiment
  overlay on the preceding profile's source snapshot.
- `source-audit.json`, `remote-audit.json`: local and remote checks of the
  774 baseline source files. Four files gained test/benchmark wiring; four
  new files contain kernels, the fixture, and the example executable.
- `report-files.sha256`: validated hashes of all nine exported run records.
- `reports.tar.gz`: the original report transfer archive.

All candidates and samples ran sequentially, under the Phase 3 host lock,
pinned to CPU 0 with boost disabled. The benchmark used one core. The
existing wrapper binary and production dispatch were not changed. Nothing
was committed or pushed.

The focused Windows release suite also passed all three new tests using:

```text
cargo test -p hypercat --lib seven_bit --release --features bench-internals
```

For a fresh Hypercat checkout with the experiment overlay applied:

```sh
cargo +1.94.1 build --release --locked -p hypercat \
  --features bench-internals --example mulperm_seven_bit
# Run only when no other benchmark is active.
taskset -c 0 target/release/examples/mulperm_seven_bit 20 3
taskset -c 0 target/release/examples/mulperm_seven_bit 26 2
```

The exact hosted workflow is preserved in `run-peach.sh`; its source base is
`~/.cache/zisk-wrapper-phase3-profile/src/hypercat`, copied into a separate
`~/.cache/zisk-wrapper-seven-bit/hypercat` directory before applying the
overlay. `export-peach.sh` checks completion and baseline source identities
before export. Run `python summarize.py` here to regenerate `summary.json`.

The preparation timers have different scopes: `preparation_s` includes
factor construction and all three portable table sets;
`simd_preparation_s` covers only SIMD tables. Inclusive SIMD costs
conservatively charge both timers. Initial synthetic fixture generation
is excluded from round costs. SIMD output is `null` on unsupported hosts;
the recorded runs executed SIMD and checked its coefficients.
