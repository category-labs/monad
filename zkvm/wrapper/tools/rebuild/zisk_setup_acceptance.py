"""Prepare, run, and receipt the registered CPU Poseidon2 setup check.

Root schedules each stage separately. Preparation hashes the completed key;
check invokes the pinned CLI once; finalize checks all freshly generated roots
and hashes the entire key again. No proving, deletion, key replacement, or
automatic retry. The CLI loads witness libraries but does not evaluate witnesses.
"""
from __future__ import annotations

import argparse
import contextlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys

sys.dont_write_bytecode = True
from wrapper_receipts import copy_verified, inventory, json_new, outside_git, sha
from zisk_storage import tree_bytes

TOOLS = Path(__file__).resolve().parent
ZISK = "306a9c934ba4947b1d586d69b67120f8b4c41466"
PROOFMAN = "8db05c95d94d40ddb08547afc6b96d36a541a869"
GIB = 1 << 30
P = 0xFFFFFFFF00000001
SETUP = [3795851652538957237, 5482180048222491576, 7011666722213697539, 10203834865783479730]
FINAL_METADATA = {
    "pilout.globalInfo.json": "e10f950dcbc8c951e32fb365c1ad0d5b4849b37196560b5411d876242165c1d0",
    "zisk/vadcop_final/vadcop_final.verkey.json": "207e2555f4e92f3a7b49f38247ecb6b49dddc17fbdcd58da95b22cecdc3d26ad",
    "zisk/vadcop_final/vadcop_final.starkinfo.json": "297e2acfcc8570c34723b58cab1f3118284d5f57d69b24a6ed8682fb66eed82d",
    "zisk/vadcop_final/vadcop_final.verifierinfo.json": "c210b1d69bd0a1f928b65a35023854d11ebe91ea4b84109a68426b57ad5a581b",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_json(path):
    with Path(path).open("rb") as source:
        data = source.read(64 * 1024 * 1024 + 1)
    require(len(data) <= 64 * 1024 * 1024, "metadata exceeds bound")
    return json.loads(data)


def record(path):
    return {"path": str(path), "bytes": path.stat().st_size, "sha256": sha(path)}


def unchanged(item):
    path = Path(item["path"])
    require(path.stat().st_size == item["bytes"] and sha(path) == item["sha256"], f"input changed: {path}")


def key(path):
    limbs = read_json(path)
    require(isinstance(limbs, list) and len(limbs) == 4
            and all(type(x) is int and 0 <= x < P for x in limbs), f"invalid GL key: {path}")
    return limbs


def registered_metadata(root):
    for name, digest in FINAL_METADATA.items():
        require(sha(root / name) == digest, f"original metadata hash differs: {name}")
    require(key(root / "zisk/vadcop_final/vadcop_final.verkey.json") == SETUP,
            "actual final setup key differs from the original registered key")


def safe_name(name):
    require(isinstance(name, str) and name not in ("", ".", "..")
            and not any(x in name for x in ("/", "\\", ":", "\0")), "unsafe setup component")
    return name


def geometry(root):
    info = read_json(root / "pilout.globalInfo.json")
    require(info["hash"].lower() == "poseidon2" and info.get("hasCompressedFinal") is False,
            "registered key requires Poseidon2 with no compressed-final STARK stage")
    require(info.get("setupVersion") == "1.3.1-alpha", "registered setup version differs")
    name = safe_name(info["name"])
    require(len(info["air_groups"]) == len(info["airs"]), "air-group dimensions differ")
    stems = []
    for group, airs in zip(info["air_groups"], info["airs"]):
        group = safe_name(group)
        recursive2 = Path(name) / group / "recursive2/recursive2"
        for air in airs:
            air_name = safe_name(air["name"])
            base = Path(name) / group / "airs" / air_name
            stems.append(("basic", base / "air" / air_name, None))
            if air.get("hasCompressor", False):
                stems.append(("compressor", base / "compressor/compressor", None))
            stems.append(("recursive1", base / "recursive1/recursive1", recursive2))
        stems.append(("recursive2", recursive2, None))
    for role in ("vadcop_final",):
        stems.append((role, Path(name) / role / role, None))
    require(len(stems) == 134 and sum(role != "basic" for role, _, _ in stems) == 80,
            "setup does not have the registered 134 CPU trees and 80 witness libraries")
    require(len({str(stem) for _, stem, _ in stems}) == len(stems), "duplicate tree stem")
    trees = []
    for role, stem, borrowed in stems:
        metadata_stem = borrowed or stem
        stark = read_json(root / (str(metadata_stem) + ".starkinfo.json"))
        sizes = tree_bytes(stark)
        require(stark["starkStruct"]["merkleTreeArity"] == 4, "registered CPU tree arity differs")
        require(sizes["n_bits_ext"] >= sizes["n_bits"] + 1, "NTT planning allowance assumes at least twofold extension")
        require((root / (str(stem) + ".const")).stat().st_size == sizes["constant_bytes"],
                f"constant polynomial byte count differs: {stem}")
        expected_key = key(root / (str(stem) + ".verkey.json"))
        if role != "basic":
            for suffix in (".so", ".dat", ".exec"):
                require((root / (str(stem) + suffix)).is_file(), f"missing witness dependency: {stem}{suffix}")
        # Pinned calculate_fixed_tree + calculateConstTreeGL/extendPol:
        # base constants, output tree, one extended-constant NTT scratch and
        # conservative 20*NExt-byte NTT tables. Context/library memory is extra.
        main_buffers = sizes["constant_bytes"] + sizes["tree_bytes"] + sizes["extended_constant_bytes"] + 20 * (1 << sizes["n_bits_ext"])
        trees.append({"role": role, "stem": stem.as_posix(), "metadata_stem": metadata_stem.as_posix(),
                      "root": expected_key, "main_tree_build_buffer_bytes": main_buffers, **sizes})
    actual_constants = {p.relative_to(root).as_posix() for p in root.rglob("*.const")}
    require(actual_constants == {row["stem"] + ".const" for row in trees}, "constant file inventory differs from global-info traversal")
    actual_libraries = {p.relative_to(root).as_posix() for p in root.rglob("*.so")}
    require(actual_libraries == {row["stem"] + ".so" for row in trees if row["role"] != "basic"},
            "witness-library inventory differs from global-info traversal")
    return trees


def memory():
    result = {}
    for line in Path("/proc/meminfo").read_text().splitlines():
        name, value = line.split(":", 1)
        if name in ("MemTotal", "MemAvailable", "SwapTotal", "SwapFree"):
            result[name + "_bytes"] = int(value.split()[0]) * 1024
    return result


@contextlib.contextmanager
def exclusive(work):
    import fcntl
    handles = []
    try:
        for path in [Path("/tmp/hypercat-benchmark.lock"), work / ".check-setup.lock"]:
            handle = path.open("a+b")
            handles.append(handle)
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield
    finally:
        for handle in reversed(handles):
            handle.close()


def prepare(args):
    require(all(getattr(args, name) is not None for name in ["setup_root", "cli", "zisk_source", "proofman_source"]),
            "prepare requires explicit setup-root, cli, zisk-source, and proofman-source")
    root = outside_git(args.setup_root).resolve(strict=True) / "provingKey"
    require(root.is_dir(), "expected SETUP_ROOT/provingKey")
    registered_metadata(root)
    trees = geometry(root)
    require(not list(root.rglob("*.consttree")) and not list(root.rglob("*.consttree_gpu")),
            "prepare requires freshly generated setup with no cached trees; do not delete existing trees automatically")
    work = outside_git(args.receipt_dir)
    require(not work.exists() and not work.is_relative_to(root), "receipt directory must be new and outside provingKey")
    work.mkdir(parents=True, mode=0o700)
    sources = []
    source_files = {
        "zisk": (args.zisk_source.resolve(strict=True), ZISK, ["cli/src/commands/dev/check_setup.rs"]),
        "proofman": (args.proofman_source.resolve(strict=True), PROOFMAN,
                      ["proofman/src/proofman.rs", "common/src/setup.rs", "common/src/setup_ctx.rs",
                       "common/src/global_info.rs", "common/src/fixed_cols.rs", "common/src/proof_ctx.rs",
                       "pil2-stark/src/starkpil/const_pols.hpp", "pil2-stark/src/starkpil/merkleTree/merkleTreeGL.cpp"]),
    }
    for family, (source, revision, names) in source_files.items():
        actual = subprocess.check_output(["git", "-C", str(source), "rev-parse", "HEAD"], text=True).strip()
        require(actual == revision, f"{family} source revision differs")
        for name in names:
            destination = work / "sources" / family / name
            copy_verified(source / name, destination)
            sources.append(record(destination))
    for name in FINAL_METADATA:
        copy_verified(root / name, work / "registered-metadata" / name)
    before = inventory(root)
    json_new(work / "key-before.json", before)
    context_bytes = sum(item["bytes"] for item in before if item["path"].endswith((".dat", ".exec", ".so", ".bin", ".json")))
    json_new(work / "config.json", {
        "format": "registered-poseidon2-setup-check-v1", "proving_key": str(root),
        "cli": record(args.cli.resolve(strict=True)), "zisk_revision": ZISK, "proofman_revision": PROOFMAN,
        "sources": sources, "scripts": [record(TOOLS / name) for name in
            ["zisk_setup_acceptance.py", "run_local_stage.py", "wrapper_receipts.py", "zisk_storage.py"]],
        "before_manifest": record(work / "key-before.json"), "trees": trees,
        "tree_count": 134, "witness_library_count": 80,
        "cpu_trees_to_generate_bytes": sum(row["tree_bytes"] for row in trees),
        "main_tree_build_buffers_max_bytes": max(row["main_tree_build_buffer_bytes"] for row in trees),
        "loaded_context_serialized_payload_bytes": context_bytes,
        "memory_scope": "No prover auxiliary/trace pools. Main buffers exclude parsed contexts, loaded circuits/libraries, allocator and thread overhead; not a hard peak bound.",
        "minimum_available_memory_plus_swap_bytes": int(args.minimum_available_gib * GIB),
        "threads": args.threads, "off_machine_backup": False,
    })
    print(json.dumps({"prepared": str(work), "trees": 134, "witness_libraries": 80,
                      "largest_main_buffers_bytes": max(row["main_tree_build_buffer_bytes"] for row in trees),
                      "tree_disk_bytes": sum(row["tree_bytes"] for row in trees)}))


def load(work):
    config = read_json(work / "config.json")
    for item in [config["cli"], config["before_manifest"], *config["scripts"], *config["sources"]]:
        unchanged(item)
    registered_metadata(Path(config["proving_key"]))
    return config


def check(args):
    work = outside_git(args.receipt_dir).resolve(strict=True)
    config = load(work)
    root = Path(config["proving_key"])
    with exclusive(work):
        require(not (work / "command").exists(), "check was already attempted; retain its logs and schedule explicit recovery")
        require(inventory(root) == read_json(work / "key-before.json"), "key changed after preparation")
        observed = memory()
        require(observed["MemAvailable_bytes"] + observed["SwapFree_bytes"] >= config["minimum_available_memory_plus_swap_bytes"],
                "available memory plus swap is below the explicit planning threshold")
        free = shutil.disk_usage(root).free
        require(free >= config["cpu_trees_to_generate_bytes"] + 2 * GIB, "insufficient disk for all CPU trees plus 2GiB reserve")
        json_new(work / "resources-before.json", {**observed, "key_volume_free_bytes": free,
                 "not_a_hard_peak_guarantee": True})
        argv = [sys.executable, "-B", str(TOOLS / "run_local_stage.py"), "--receipt", str(work / "command"),
                "--cwd", str(work), "--snapshot", str(Path(__file__)), "--snapshot", str(work / "config.json"),
                "--env", f"OMP_NUM_THREADS={config['threads']}", "--env", f"RAYON_NUM_THREADS={config['threads']}",
                "--", config["cli"]["path"], "check-setup", "--proving-key", str(root)]
        code = subprocess.run(argv, check=False).returncode
        result = read_json(work / "command/result.json")
        require(code == 0 and result["exit_status"] == 0, "stock setup check failed; inspect retained command logs")
        json_new(work / "check-completed.json", {"command_result": record(work / "command/result.json"),
                 "stock_cli_exit_status": 0, "fresh_generation": True})
    print(json.dumps({"checked": str(work), "next": "finalize"}))


def finalize(args):
    work = outside_git(args.receipt_dir).resolve(strict=True)
    config = load(work)
    root = Path(config["proving_key"])
    with exclusive(work):
        completed = read_json(work / "check-completed.json")
        unchanged(completed["command_result"])
        require(completed["stock_cli_exit_status"] == 0, "stock setup check did not succeed")
        roots = []
        for row in config["trees"]:
            path = root / (row["stem"] + ".consttree")
            require(path.stat().st_size == row["tree_bytes"], f"tree length differs: {path}")
            with path.open("rb") as stream:
                stream.seek(-32, os.SEEK_END)
                stored = list(struct.unpack("<4Q", stream.read(32)))
                # C++ loadConstTree compares Goldilocks::toU64, whereas disk
                # stores raw Elements. A u64 holds at most one extra p.
                actual = [value - P if value >= P else value for value in stored]
            require(actual == row["root"] == key(root / (row["stem"] + ".verkey.json")),
                    f"generated tree root differs from setup VK: {row['stem']}")
            roots.append({"tree": row["stem"] + ".consttree", "root_matches_verkey": True,
                          "noncanonical_root_words_normalized": sum(value >= P for value in stored)})
        expected = {row["tree"] for row in roots}
        require({p.relative_to(root).as_posix() for p in root.rglob("*.consttree")} == expected, "unexpected CPU tree inventory")
        require(not list(root.rglob("*.consttree_gpu")), "unexpected GPU trees in CPU acceptance")
        after = inventory(root)
        after_by_path = {item["path"]: item for item in after}
        before = read_json(work / "key-before.json")
        require(all(after_by_path.get(item["path"]) == item for item in before), "original key payload changed during checker")
        require(set(after_by_path) - {item["path"] for item in before} == expected,
                "checker produced files other than the expected CPU trees")
        json_new(work / "key-accepted.json", after)
        json_new(work / "tree-roots.json", roots)
        json_new(work / "setup-validation-receipt.json", {
            "format": "registered-poseidon2-setup-acceptance-v1", "proving_key": str(root),
            "zisk_revision": ZISK, "proofman_revision": PROOFMAN,
            "original_final_metadata_sha256": FINAL_METADATA, "original_setup_key": SETUP,
            "hasCompressedFinal": False, "setupVersion": "1.3.1-alpha",
            "cpu_tree_count": len(roots), "all_fresh_tree_roots_match_verkeys": True,
            "witness_library_count": 80, "stock_witness_libraries_initialized": True,
            "witness_validation_scope": "Stock Setup::new loaded all required .so, initCircuit/.dat, getTotalSignalNo and .exec; this did not generate or validate a witness.",
            "tree_validation_scope": "Absent at prepare, generated from unchanged .const by successful stock checker, exact size and root compared afterward; all bytes read-back hashed. No independent second Merkle implementation.",
            "original_key_payload_unchanged": True, "key_file_count": len(after),
            "key_bytes": sum(item["bytes"] for item in after),
            "full_key_manifest": record(work / "key-accepted.json"),
            "before_manifest": record(work / "key-before.json"), "tree_roots": record(work / "tree-roots.json"),
            "configuration": record(work / "config.json"), "stock_command_result": completed["command_result"],
            "all_files_read_back_hashed": True, "off_machine_backup": False,
        })
    print(json.dumps({"accepted_receipt": str(work / "setup-validation-receipt.json"),
                      "sha256": sha(work / "setup-validation-receipt.json")}))


def main():
    os.umask(0o077)
    require(sys.platform.startswith("linux"), "setup acceptance runs in Linux with the actual .so dependencies")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["prepare", "check", "finalize"])
    parser.add_argument("--receipt-dir", type=Path, required=True)
    for name in ["setup-root", "cli", "zisk-source", "proofman-source"]:
        parser.add_argument("--" + name, type=Path)
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--minimum-available-gib", type=float, default=12)
    args = parser.parse_args()
    require(args.threads >= 1 and args.minimum_available_gib >= 8, "invalid resource planning parameters")
    {"prepare": prepare, "check": check, "finalize": finalize}[args.stage](args)


if __name__ == "__main__":
    main()
