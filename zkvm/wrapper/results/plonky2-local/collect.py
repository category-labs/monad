"""Validate saved Plonky2 experiment artifacts and collect their byte/timing ledger."""

import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
CASES = (
    "zk-leaf-rate8",
    "no-zk-leaf-rate8",
    "zk-leaf-rate7",
    "zk-leaf-rate9",
    "large-zk-leaf-rate8",
)


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    summaries = []
    for case in CASES:
        directory = ROOT / case
        run = read(directory / "run.json")
        names = ["leaf"]
        if run["standard_rounds"] == 1:
            names += ["standard"]
        else:
            names += [f"standard_{i + 1}" for i in range(run["standard_rounds"])]
        names += ["high_rate", "final"]
        stages = []
        for name in names:
            stage = read(directory / f"{name}.json")
            for suffix, size_key, breakdown_key in (
                ("proof", "raw_bytes", "raw_breakdown"),
                ("compact", "compact_bytes", "compact_breakdown"),
            ):
                actual = (directory / f"{name}.{suffix}.bin").stat().st_size
                breakdown = stage[breakdown_key]
                assert actual == stage[size_key] == breakdown["total"], (case, name)
                assert sum(v for k, v in breakdown.items() if k != "total") == actual
            assert (directory / f"{name}.verifier.bin").stat().st_size == stage["public_verifier_data_bytes"]
            assert stage["public_inputs"] == run["public_inputs"]
            assert stage["checks"]["mutated_public_inputs_rejected"] == 4
            assert all(v is True for k, v in stage["checks"].items() if k != "mutated_public_inputs_rejected")
            stages.append(stage)
        replay = read(directory / "replay.json")
        final = stages[-1]
        assert replay["verified"] is True
        assert replay["mutated_public_inputs_rejected"] == 4
        assert replay["compact_bytes"] == final["compact_bytes"]
        assert replay["raw_bytes"] == final["raw_bytes"]
        summaries.append({
            "case": case,
            "parameters": run,
            "rows": [s["rows"] for s in stages],
            "raw_bytes": final["raw_bytes"],
            "compact_bytes": final["compact_bytes"],
            "compact_kib": final["compact_bytes"] / 1024,
            "final_verifier_data_bytes": final["public_verifier_data_bytes"],
            "final_prove_seconds": final["seconds"]["prove"],
            "final_build_seconds": final["seconds"]["build"],
            "sum_construct_build_prove_seconds": sum(
                s["seconds"][key] for s in stages for key in ("construct", "build", "prove")
            ),
            "fresh_process_verification": replay,
            "final_compact_breakdown": final["compact_breakdown"],
            "stages": stages,
        })
    summary = {
        "environment": read(ROOT / "environment.json"),
        "scope": "Single runs of a padded arithmetic fixture; no ZisK verifier; conjectured upstream settings, not a certified composed security target.",
        "timing_scope": "Stage timers are single observations. Construct+build+prove sum excludes validation, serialization and file IO; it is not whole-process wall time.",
        "cases": summaries,
    }
    (ROOT / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    files = [p for p in ROOT.rglob("*") if p.is_file() and p.name != "manifest.json"]
    manifest = {
        "algorithm": "sha256",
        "files": {p.relative_to(ROOT).as_posix(): {"bytes": p.stat().st_size, "sha256": digest(p)}
                  for p in sorted(files)},
    }
    (ROOT / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    for case in summaries:
        print(f"{case['case']}: {case['compact_bytes']} B compact; "
              f"{case['raw_bytes']} B raw; {case['final_prove_seconds']:.3f}s final proving; "
              f"{case['sum_construct_build_prove_seconds']:.3f}s construct/build/prove sum")


if __name__ == "__main__":
    main()
