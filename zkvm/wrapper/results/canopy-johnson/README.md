# Shared-mask Canopy at Johnson parameters

The best screened Johnson outer profile is **288,512.28 bytes (281.750 KiB)**.
Adding the shared-mask join and native four-element cap gives **293,255.58
bytes (286.382 KiB)**, an increase of **4,743.30 bytes (4.632 KiB)**.
These are expected complete-submission sizes, not emitted proofs.

## Matched comparison

The sweep retains the same 100-bit outer target, quadratic Goldilocks challenge
field, maximum source log blowup of three, and 24/26-bit grinding as the earlier
capacity-model study. Fold arities 4/8/16, terminal logs 1..12, and mask log
blowups 11..14 are screened. The backend admits 50 outer profiles; none of the
four-element first-join candidates saves bytes against its matched outer.

The smallest outer and smallest joined candidate select the same schedule:

| Parameter | Value |
|---|---|
| Fold arity | 8 |
| Initial log blowup | 2 |
| Terminal log dimension | 9 |
| Mask log blowup | 14 |
| Main query counts | 82, 65, 40, 29, 23 |
| Mask queries | 12 |
| Cap cut above row hashes | 4 |

The first switch mask grows from 83 to 84 message coefficients. Together with
12 encoding-randomness coefficients, both shapes fit capacity 128. Sharing the
mask therefore still works without increasing its root, row count, leaf width
or frontier. The join's fixed/framing cost remains 40 bytes.

| Component | Expected byte change |
|---|---:|
| Remove original first-source frontier | -41,357.46 |
| Retain bottom frontier | +10,495.43 |
| Add cap source values | +4,159.97 |
| Add cap source frontier | +31,405.36 |
| Shared pad, cross scalar and framing | +40.00 |
| **Total** | **+4,743.30** |

The expensive term is the cap's 65-query frontier. More original queries also
increase the removable frontier, but the joint-stage query count does not fall
enough to make the trade profitable. The least costly insertion across the
screened profiles still adds 3,000.42 bytes; its total proof is larger than the
selected candidate above.

## Security accounting and scope

This uses Hypercat's implemented Johnson/STIR schedule, identified as
`rs-johnson-bchks-2025-11-09-thm-4.6`, with the ACFY round-by-round recurrence.
Main agreement is `sqrt(rate)+eta`, with eta derived from the complete
transition constraints. It is not obtained by simply doubling capacity-model
query counts. The mask-code bound uses `1.05*sqrt(rate)`.

The original arity-16, initial-log-blowup-three, terminal-log-eight geometry is
rejected during transparent soundness derivation. The backend does not
calibrate that geometry at the requested internal 101-bit target. The public
error is `InvalidParameter`; this study does not infer an impossibility result
or identify a unique failing transition from that error.

The original Canopy paper's experiment documents a different BCGM26 analysis.
This result is therefore about our current implemented Johnson accounting and
this first-join construction. It is not a claim that Canopy cannot help under
any Johnson analysis or different joint schedule. Larger challenge fields,
additional source storage, and replacing the underlying agreement bound were
not part of this sweep.

The diagnostic cap-event calculation in `accounting.json` uses the existing
`1.05*sqrt(occupied_rate)` convention. It does not prove the new mixed-source
composition or its decoding-list factors. Even before charging any additional
composition costs, the tested construction loses on bytes.

## Reproduction and validation

From `C:/Users/peter/repo/monad`:

```powershell
cargo run --release --manifest-path zkvm/wrapper/adapter/Cargo.toml --bin canopy_johnson_shapes -- zkvm/wrapper/results/canopy-johnson/backend-shapes.json
python zkvm/wrapper/tools/canopy_johnson.py
```

The Rust exporter records admitted profiles and rejected derivations. The
accounting script checks the inherited exhaustive small-tree frontier model
and reproduces all 58 previous capacity-cost rows unchanged. No benchmarks or
complete proof runs were performed; production parameters remain unchanged.

Next compare the paper's BCGM26 agreement accounting with this backend's BCHKS25
implementation before investing in a Johnson-specific Canopy integration.
