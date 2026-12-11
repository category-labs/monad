# Communication records

[COMMUNICATION.md](../../COMMUNICATION.md) explains the target, byte breakdown,
candidate profiles and next implementation. These records contain no new
proof or benchmark. The proof audit concerns the two previously accepted
submissions in `../first-message-full/`.

- `audit_wire.py` parses the pinned proof format and reports counts, sizes
  and hashes without emitting field values. It is not a verifier. The
  10,024-byte outer prefix is specific to this accepted profile.
- `wire-audit.json` is its output for the accepted proof binaries on Peach.
  Those binaries remain in the public verification run selected by
  `~/.cache/zisk-wrapper-first-message-full/current-verify-run.txt`.
- `summarize.py` checks the audit against public acceptance receipts and
  writes `summary.json`. It compares submission sizes and package IDs; the
  audit hashes separately identify the binary inputs.
- `size-sweep.jsonl` contains every attempted schedule, including rejection
  reasons. The standalone Rust tool is `../../adapter/src/bin/size_sweep.rs`.
  It uses a geometry-only RS backend and never prepares codewords or proves.
- `analyze_sweep.py` writes `frontier.json`, checks the baseline's fixed PCS
  byte count and complete shape-level security bound against acceptance,
  and selects candidates. Its `[3,5]` projections require backend support
  that has not yet been implemented. Projections include 10,293 non-PCS
  bytes but exclude PCS framing/padding and are expectations, not bounds.
- `size-sweep-build.log` records the successful locked release build.
  `source-hashes.json` pins the analyzed source files and these artifacts;
  it is not a snapshot of every dependency or the entire toolchain.

From the monad repository root, rebuild/replay with:

```powershell
cargo run --release --locked --manifest-path zkvm/wrapper/adapter/Cargo.toml --bin size_sweep |
    Set-Content -Encoding ascii zkvm/wrapper/results/communication/size-sweep.jsonl
python zkvm/wrapper/results/communication/summarize.py
python zkvm/wrapper/results/communication/analyze_sweep.py
```

To reproduce the wire audit, pass both actual accepted submission paths to
`python audit_wire.py` and capture stdout as `wire-audit.json`. The auditor
assumes prior cryptographic acceptance and checks complete bit consumption
and zero final padding. Do not run Python with assertions disabled.

The original final sweep SHA-256 is
`bf2ed185f0279b2149ef0962053ed88014241f143b6f24e336ab235eb5c5ed52`.
The Rust source SHA-256 is
`d7117d04a079d86e4ddc68ddab3fe9c22faf6070ac600bdc8b2bb16238f47a42`.
The accepted package ID is
`4d78da4b0778975da5d842a5a4f4d192fabe7f465b33066018e1672d4a3b259a`.
