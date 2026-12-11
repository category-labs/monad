# Public-second WHIR baseline freeze

Frozen locally on 2026-12-04 as `public-second-q18-20261204`.
This is the comparison baseline for the [recursion plan](RECURSION_PLAN.md).

| Quantity | Value | Evidence |
| --- | ---: | --- |
| Modeled expected complete submission | 105,109.001 bytes / 102.6455 KiB | Preserved retuning model |
| Maximum complete compact submission | 108,584 bytes / 106.0391 KiB | Existing full-shape codec fixture |
| Actual smaller direct-selector proof | 62,011 compact bytes | Existing 65,536-row, four-bit-grinding proof log |
| Actual smaller ordinary-selector proof | 60,315 compact bytes | Existing 65,536-row, four-bit-grinding proof log |

The implemented mode is `PUBLIC_SECOND=true`, with 18 mask queries and no
terminal-mask compression. Its full-size recipe pins 2^24 rows, main query
counts 27/13/9/8, a 65,536-row mask domain, static width four, private pool 211,
static container 276, and 57 uniform 30-bit grinding tickets. The existing
adapter registration remains private-second. This freeze creates a reproducible
experimental construction recipe, not a registered public-second application
verifier or a full-size ZisK proof. Raw proof files from the smaller tests are
not in the freeze; their code and verification logs are preserved.

The immutable directory is
[public-second-q18-20261204](C:/Users/peter/Documents/zisk-wrapper-private/baselines/public-second-q18-20261204/README.md).
It contains 41 payload files totaling 6,803,761 bytes, including the complete
source archive, source manifest, selected parameters and event ledger, byte
ledger, model dependency closure, test logs, and a copy of the freeze script.
The archive contains 1,142 source files, including Cargo locks and the native
BLST path dependency. Installed toolchains and external registry caches are
not duplicated in this small freeze.

| Artifact | SHA-256 |
| --- | --- |
| `MANIFEST.json` | `7b9c60110a385f96db9a10ea953736b4674ecd67054ec504f634cd831367f80a` |
| `baseline.json` | `8d6509b979fd81b365e6940a8e257f8c5d7fbf7078214b9df47a40641c6f4411` |
| `source/sources.tar.gz` | `06e606b4e3a8cbac0bd1fcda197a7bee5499d1335cf5de6a6c869735104512e1` |
| Sibling `public-second-q18-20261204.seal.json` | `aa10fcc1b9785f4f4530a24f525dabd1bc110ee541d7a1554a2ea2210ea383ee` |

The freeze script checked every archive member before and after copying and
matched all six tested Rust source hashes against the earlier public-second
evidence. A separate read-back checked all 41 payload files against the final
manifest. A read-only invocation of the preserved model reproduced the expected
and maximum sizes above; no search output was rewritten. No new build, proof,
benchmark, protocol change, or paused-setup action was performed.

To reproduce the selected model without modifying the snapshot, run from its
`wrapper/tools` directory with Python bytecode writes disabled:

```python
import json
from pathlib import Path
import small_wrapper_retune as model

saved = json.loads(Path("../../selected-model.json").read_text())["model"]
result = model.evaluate(
    model.geometry(211, 4, 16, 18, False, public_second=True),
    saved["mask_agreement"],
    True,
)
print(result["expected_complete_submission"])
print(result["maximum_complete_submission"])
```

For proof-test reproduction, extract the archive into a new working directory,
use a fresh Cargo target directory, and follow the frozen README. Do not run
builds or output-generating model searches inside the sealed snapshot.

The security status remains conditional on the documented main-code capacity,
affine-MCA, classical random-oracle, ideal-cipher, and random-tape assumptions.
The size evidence is not a security certificate. The full application bundle
must still be regenerated. Local preservation is complete for this recipe and
its retained evidence; an off-machine backup is not claimed.

The next implementation uses the same ZisK relation in a native Plonky2 ZK leaf,
then recursively compresses that proof. It keeps this WHIR snapshot as the
comparison baseline; it does not implement a recursive WHIR verifier.
