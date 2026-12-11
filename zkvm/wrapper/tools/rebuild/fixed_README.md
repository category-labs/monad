# Standalone fixed-column generation

`fixed_generators.py` builds the four generators needed by the pinned ZisK PIL
without building ProofMan's native prover. The root scheduler runs this tool;
it starts one compiler or generator process at a time. No benchmark is included.

```bash
python3 /mnt/c/Users/peter/repo/monad/zkvm/wrapper/tools/rebuild/fixed_generators.py all \
  --zisk /root/zisk-wrapper-rebuild-2026-12-03/upstream/zisk \
  --proofman /root/zisk-wrapper-rebuild-2026-12-03/upstream/pil2-proofman \
  --work /mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/fixed-generators \
  --rustc rustc --cxx g++-15
```

Run with the host Rust toolchain selected by the scheduler. `all` performs
`prepare`, `build`, `check-writer`, `generate`, and `install`. These stages can
also be invoked individually with the same arguments. `prepare` requires a
fresh work directory and does not compile or execute a generator. `generate`
and `install` accept `--tables arith binary-basic binary-extension jump-dest`.
Outputs are created exclusively. A failed generator's partial output is kept;
use a fresh work directory for a clean repeat. `install` only creates the four
known ignored fixed-data paths, or accepts an existing byte-identical file.

The Windows-backed work path preserves the harness source, input-source copies,
compiler commands/logs, binaries, writer comparison, generated data, and output
hashes even if the WSL work disk disappears. Installed copies remain in the
ZisK tree for the PIL compiler. The original source files are never edited.

## What is reused

The source manifest pins 18 files from ZisK
`306a9c934ba4947b1d586d69b67120f8b4c41466` and ProofMan
`8db05c95d94d40ddb08547afc6b96d36a541a869`. Preparation rejects any changed input.

- All three generated FROPS table modules, `FrequentOpsHelpers`, the complete
  pure `ops_core.rs` arithmetic module, and the jump-table algorithm are copied
  unchanged.
- The four real entrypoints are reused. Their only edits make `main` and its
  table-module declaration public to the harness.
- The 37 required opcode numbers, names, and arithmetic targets are extracted
  mechanically from the pinned `define_ops!` declarations. The extracted table
  is recorded in `prepare.json`; unsupported or duplicate mappings fail.
- A small CLI adapter supplies the explicitly requested output path. A
  canonical-u64 field adapter supplies only the integer constructors and zero
  used by these generators. No field operation is replaced. FROPS values are
  u32 limbs, opcodes, or booleans; packed jump values are below 2^39.

The Rust writer emits the pinned `cnst` format. Its comparison executable uses
the original `FixedPolsInfo`/`writeFixedColsBin` text and unmodified
`binfile_writer.cpp`, with `Goldilocks::Element` represented as `uint64_t`.
Two complete files, with nonempty and empty rows, must match byte for byte.
They cover scalar and multidimensional column metadata, zero and canonical
boundary values, and section-size backpatching. This is a writer-equivalence
test, not an independent reimplementation of every table algorithm.

## Validation and resources

Before serialization, every FROPS row must satisfy the pinned membership and
row-index formula and its original opcode arithmetic. Every column name,
dimension, row count, and value range is checked. Jump columns are checked for
their packed-input state/load relationship and per-column bounds. A separate
Python parser then checks the complete serialized schema, all values, exact
section length, and absence of trailing bytes, and records SHA-256.

| Generator | Rows | Columns | Value payload bytes |
|---|---:|---:|---:|
| ArithFrops | 2,068,210 | 8 | 132,365,440 |
| BinaryBasicFrops | 18,663,811 | 8 | 1,194,483,904 |
| BinaryExtensionFrops | 3,528,279 | 8 | 225,809,856 |
| JumpDestBitmapTable | 137,974 | 4 | 4,415,168 |

The original helper retains operand pairs, full output tuples, and eight
column vectors during conversion. A conservative capacity calculation for
BinaryBasic is about 3.1 GiB; allow 4 GiB for that process. This is a planning
estimate, not a measured peak. Compilation should be small compared with a
prover build; generation and full-value validation may take minutes. No runtime
or memory measurement has been made by the harness author.

The final PIL hash must still match the registered Phase 1 identity. Because
the selected PIL compilation uses `--no-proto-fixed-data`, that hash alone does
not attest the external fixed-column values. Retain these generator receipts
and output hashes alongside the PIL compilation and setup receipts.
