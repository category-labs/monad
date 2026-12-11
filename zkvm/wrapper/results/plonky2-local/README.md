# Plonky2 local proof-size evidence

The complete [report](../../PLONKY2_LOCAL_PROBE.md) explains scope and security
qualifications. [summary.json](summary.json) contains all five cases and their
per-stage byte/timing ledgers. [manifest.json](manifest.json) hashes the evidence.
The source snapshot is [size_probe.rs](size_probe.rs); the upstream proving and
verification implementations are unchanged.

Upstream revision: `5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f`.
The measured checkout is `C:/Users/peter/repo/plonky2`, branch
`codex/plonky2-size-eval`. Compiler and host details are in
[environment.json](environment.json). Cargo dependency resolution is frozen in
the included [Cargo.lock](Cargo.lock).

## Reproduce

For a new checkout, clone the public repository, check out the revision above,
and copy the included `size_probe.rs` to `plonky2/examples/size_probe.rs` and the
included lockfile to the workspace root. The commands below assume that checkout
is `C:/Users/peter/repo/plonky2`. The measured nightly was Rust
`1.97.0-nightly (f53b654a8 2026-04-30)`; a moving nightly may differ.

```powershell
Set-Location C:/Users/peter/repo/plonky2
$env:RUSTFLAGS = '-C target-cpu=native'
$env:RAYON_NUM_THREADS = '8'
cargo +nightly build --release -p plonky2 --example size_probe --locked
```

Run the five cases sequentially into a new directory:

```powershell
& C:/Users/peter/repo/monad/zkvm/wrapper/results/plonky2-local/run-probes.ps1 `
  -OutputDirectory C:/Users/peter/repo/monad/zkvm/wrapper/results/plonky2-rerun
```

The runner rejects an existing output directory and a running `size_probe`
process. Do not run another benchmark concurrently. The original measurements
were invoked individually with the same options; the runner has been checked
for PowerShell syntax but has not been used to repeat all measurements.

The stock ignored test is independently reproducible:

```powershell
$env:RUST_LOG = 'info'
cargo +nightly test --release -p plonky2 --lib test_size_optimized_recursion `
  --locked -- --ignored --nocapture --test-threads=1
```

## Verification and accounting

Each proving invocation checks raw and compact proof round trips, verifies both,
checks decompression identity, round-trips public verifier data, and rejects
changes to all four public inputs. Each case also has a fresh-process replay:

```powershell
./target/release/examples/size_probe.exe --verify-only `
  C:/Users/peter/repo/monad/zkvm/wrapper/results/plonky2-local/zk-leaf-rate9
```

Replay uses only saved proofs and public verifier data. The verification key is
an externally trusted input. These are the existing upstream verifier routines;
the example supplies the statement check and artifact loading.

Running `python collect.py` checks every saved binary size against both its
JSON size and its disjoint serializer-derived breakdown, checks replay results,
then regenerates the summary and SHA-256 manifest. It does not prove cryptographic
security or rerun proving. Compact sizes are observed samples, not worst-case
bounds; query sharing and ZK randomness affect them. The raw size is fixed by
each recorded shape. The saved proofs include four public field elements and
exclude the trusted verifier data and any application envelope.

Stage `construct + build + prove` sums exclude validation, serialization, file
IO and process startup. Single-run timings are exploratory measurements, not
latency distributions. The workload is a padded arithmetic relation, not the
ZisK final verifier.
