# Canopy cap budget

Reproduce from the Monad repository root with Python 3:

```powershell
python zkvm/wrapper/tools/canopy_budget.py |
    Set-Content -Encoding utf8 zkvm/wrapper/results/canopy-budget/budget.json
```

The script reads the pinned shape projection, accepted AES-profile wire audit,
and current ledger. It checks the matching schedule, enumerates small trees
to validate the frontier expectation, and reconciles the full-height result
with the existing expected authentication bytes. It does not allocate the
large trees, generate a proof, or benchmark cryptographic kernels.

`budget.json` records input hashes, all fourteen tree geometries, and height
sweeps for selected subsets. `sensitivity_total_KiB` contains hypothetical
all-in cap costs of 8/16/24/32 KiB; those costs are not estimated or measured.
The unresolved cap protocol must include its hiding and soundness costs.

See [the design note](../../CANOPY_DESIGN.md) for the protocol mapping,
reference implementation pin, integration gaps, and implementation target.
