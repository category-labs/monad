# Shared-mask and native-digest study

The [proof and accounting note](../../CANOPY_SHARED_MASK.md) defines the protocol change, proves its local mask-view property, and separates that result from the unresolved full Canopy composition.

| Pinned schedule | Expected complete bytes | Saved versus same outer |
|---|---:|---:|
| Outer alone | 127,857.51 | — |
| Shared pad, eight-slot cap | 127,311.07 | 546.45 |
| Shared pad, native four-element cap | 126,479.19 | 1,378.33 |

The best screened outer schedule plus the native cap is 125,017.18 bytes. The matched outer alone is 126,395.50 bytes. These are models, not emitted integrated proofs. One extra joint query costs at least 1,402.37 bytes and would eliminate the saving.

## Validation

- **Backend geometry:** first switch has 28 message coefficients, 7 encoding-randomness coefficients, capacity 64, and 262,144 rows. Appending one coefficient preserves capacity and row count.
- **Rust:** 9 targeted tests pass, including real RS encoding, the existing paired Merkle verifier, modified-opening rejection, and native-digest rejection sampling.
- **Privacy view:** 9 exhaustive F_3 cases, 729 random tapes per secret, including gamma=0 and repeated query points. Distributions agree for every secret.
- **Rank:** 112 Goldilocks Vandermonde checks pass. Negative controls detect leakage from one excess distinct query and from exposing the pad.
- **Size model:** inherited exhaustive small-tree frontier checks pass; 29 admitted outer profiles are screened using actual backend shapes.
- **Formatting:** changed Rust helpers and shape exporter pass rustfmt; Python modules compile.

No performance benchmark was run. No complete Canopy wrapper was generated. The production prover, accepted verifier and default profile were not changed.

## Reproduce

From `C:/Users/peter/repo/monad`:

```powershell
cargo run --release --manifest-path zkvm/wrapper/adapter/Cargo.toml --bin canopy_shared_mask_shapes -- zkvm/wrapper/results/canopy-shared-mask/backend-shapes.json
python zkvm/wrapper/tools/canopy_shared_mask.py
cargo test --manifest-path C:/Users/peter/repo/hypercat/Cargo.toml -p hypercat --lib pcs::whir::zk::canopy_ --no-default-features --features full,b8-backend-portable,b128-backend-portable
```

`accounting.json` records components, security-headroom arithmetic, sensitivity, and all screened profiles. `backend-shapes.json` records the backend-derived geometry. The logs record executed checks. `source-hashes.json` pins the inputs and experimental source used for this study.

The remaining decision is whether the cap reduction and mixed-source continuation admit the existing 13-query schedule under the accepted assumptions. The local shared-mask proof does not settle decoding-list or Fiat-Shamir composition.
