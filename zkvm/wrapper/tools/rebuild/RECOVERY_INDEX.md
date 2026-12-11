# Final local recovery index

Run `recovery_index.py` only after setup, proof, verification, preservation, and resource-observer writers have finished. It indexes the selected private trees without copying them. Regular files are streamed twice; the second walk must reproduce all paths, file hashes, metadata, and symlink targets. Symlinks are recorded without traversing their referents. This extends the existing `wrapper_receipts` helpers with streamed JSONL and symlink records; that frozen helper remains unchanged.

Create a private JSON declaration listing every final receipt whose result should be confirmed. Each check is an explicit JSON pointer and expected JSON value. For example, the setup command recorder's receipt uses:

```json
{
  "format": "recovery-index-receipts-v1",
  "receipts": [
    {
      "label": "setup-command",
      "root": "rebuild",
      "path": "/mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/stages/poseidon2-setup-01/result.json",
      "checks": [{"pointer": "/exit_status", "equals": 0}]
    }
  ]
}
```

Add the actual final native/emulator comparison, program-key comparison, leaf-proof verification, raw-witness extraction, wrapper verification, and preservation receipts with their real success fields. A command exit alone does not substitute for cryptographic verification. Missing/invalid receipts and mismatched predicates are retained as `not_confirmed`; they are not inferred from nearby artifact files. The builder confirms only declared predicates and cannot know whether the declaration covers the complete project.

Once writers have finished, the intended WSL command is:

```bash
python3 -B /mnt/c/Users/peter/repo/monad/zkvm/wrapper/tools/rebuild/recovery_index.py \
  --writers-finished \
  --root rebuild=/mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03 \
  --receipts /mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/final-receipt-declarations.json \
  --out /mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03/final-recovery-index-01
```

The output must be new and outside Git. Its subtree is excluded from its own input inventory. Additional nonoverlapping private trees can be supplied using more `--root LABEL=PATH` arguments; WSL-only artifacts are uncovered unless their trees are named or their preserved copies are already under a selected root. Source code should already have been snapshotted privately. The tool preserves its own script/helper, argv, declarations, receipt results, JSONL inventory, summary, and read-back-checked output manifest. It refuses special files such as sockets/FIFOs/devices instead of opening them, and refuses non-symlink Windows reparse points such as directory junctions instead of traversing them.

Exit 0 means the inventory passed both reads and every declared receipt predicate matched. Exit 2 means the inventory passed but at least one declared receipt is missing, invalid, or mismatched. Exit 1 records `FAILED.json` for an inventory/processing error; existing-output/argument refusal can fail before creating any receipt. Any `FAILED.json` overrides an earlier summary or manifest. An interrupted or incomplete output is never a completed index. A final `manifest.json` plus successful readback is required; merely finding `summary.json` is insufficient.

Large files are read twice, so schedule this final I/O pass after all producers stop. Peak memory does not scale with file size or total entry count, although sorted names along the current directory traversal path and bounded receipt JSON are held in memory. Hardlinks are listed by path and counted repeatedly as logical bytes. Permissions/timestamps are diagnostic metadata, not a reconstruction script. Two sequential reads are not an atomic snapshot. This index is local inventory evidence, not an artifact copy, clean-machine restoration test, or off-machine backup.
