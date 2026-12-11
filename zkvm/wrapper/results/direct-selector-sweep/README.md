# Direct-selector communication search records

These records contain shape projections, not new proofs or benchmarks.
See [the report](../../DIRECT_SELECTOR_SWEEP.md) for interpretation.

- `size-sweep.jsonl`: all 38,400 coarse attempts, including rejection reasons.
- `refinement.jsonl`: all 360 refined attempts.
- `frontier.json`: complete records for the five reported configurations.
- `summary.json`: calibration checks, search counts and comparison metrics.
- `analyze_sweep.py`: checks exact fixed bytes/framing and the baseline security
  ledger against `../direct-selectors`, then derives the selected records.
- `build-test.log`, `build-run.log`: release test/build evidence.
- `provenance.json`: source, binary and output hashes plus toolchain identity.
- `sweep-source.rs`: copy of the exact sweep source used for these results.

From the Monad repository root, with the adjacent Hypercat checkout matching
the provenance hashes, run these commands sequentially in PowerShell:

```powershell
cargo test --release --locked --manifest-path zkvm/wrapper/adapter/Cargo.toml --bin size_sweep
cargo run --release --locked --manifest-path zkvm/wrapper/adapter/Cargo.toml --bin size_sweep > zkvm/wrapper/results/direct-selector-sweep/size-sweep.jsonl
& ./zkvm/wrapper/adapter/target/release/size_sweep.exe --refine > zkvm/wrapper/results/direct-selector-sweep/refinement.jsonl
python zkvm/wrapper/results/direct-selector-sweep/analyze_sweep.py
```

The executable substitutes geometry-only Reed–Solomon preparation and refuses
encoding. It allocates no proving workspace or codewords. All reported complete
sizes include expected deduplicated openings, exact fixed payload, compact
fresh-value omissions, count/flag framing and final byte padding. Expected
bytes are neither a worst-case bound nor an emitted-proof measurement.
