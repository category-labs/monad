# Native-ZK mask comparison

See [the comparison](../../NATIVE_ZK_MASK_COMPARISON.md) for the security
expressions, implementation boundaries, and recommended prototype.
The comparison also found a [source-level private-mask disclosure](../../PRIVATE_MASK_HANDOFF_LEAK.md);
the costed soundness fallback does not fix it.

`comparison.json` is a pinned-profile structural screen. It does not certify a
protocol. It reproduces the existing mask byte components and prices masks at
unique-decoding agreement with a 104-bit budget for their spot-check union.
Integrated-mask figures are individual deltas; there is no final-size estimate.

```powershell
python zkvm/wrapper/tools/compare_native_zk_masks.py
python -m unittest discover -s zkvm/wrapper/tools -p test_native_zk_mask_comparison.py -v
```

The source geometry and paper snapshots are pinned by SHA-256 in
`manifest.json`. The paper is ePrint 2026/391; February and November 2026 are
different constructions, not interchangeable theorem versions.
