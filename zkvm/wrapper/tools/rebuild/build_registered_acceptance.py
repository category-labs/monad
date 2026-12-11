"""Build only the source-equation acceptance binary from the reviewed v2 overlay.

Root must schedule this after the overlay wrapper build. Reuses that exact
target directory, toolchain, flags and two-job limit. Uses the frozen runner's
locks/child tracking, retains logs and the executable, and runs no tests/proofs.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ARCHIVE_SHA = "06e606b4e3a8cbac0bd1fcda197a7bee5499d1335cf5de6a6c869735104512e1"
REGISTRATION_ID = "monad-zisk-l2-guest-rebuild-20261203-5d10ee33b030"


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def load(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["source-bundle", "work-root", "preserve-root", "output"]:
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    work, bundle = args.work_root.resolve(strict=True), args.source_bundle.resolve(strict=True)
    audit, config = load(bundle / "source-audit.json"), load(work / "run-config.json")
    require(audit.get("archive_sha256") == ARCHIVE_SHA == sha(bundle / "sources.tar.gz"), "not the reviewed v2 overlay archive")
    require(audit.get("registration_id") == REGISTRATION_ID == config.get("registration_id"), "guest registration differs")
    require(config["source_archive_sha256"] == ARCHIVE_SHA and config["features"] == "small-wrapper-v2,profile-internals"
            and config["toolchain"] == "1.94.1" and config["rustflags"] == "-C target-cpu=native"
            and 1 <= config["jobs"] <= 2, "wrapper build configuration differs")
    manifest_file = bundle / "source-files.json"
    require(sha(manifest_file) == audit["source_manifest_sha256"], "source manifest changed")
    entries = load(manifest_file)
    for entry in entries:
        file = work / "src" / entry["path"]
        require(file.is_file() and file.stat().st_size == entry["bytes"] and sha(file) == entry["sha256"], "frozen source changed before helper import")
    tools = work / "src/monad/zkvm/wrapper/tools/rebuild"
    sys.path.insert(0, str(tools))
    spec = importlib.util.spec_from_file_location("frozen_registered_runner", tools / "run_wrapper.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    output = module.outside_git(args.output)
    require(not output.exists() and not output.is_relative_to(work), "acceptance output must be fresh and outside wrapper work")
    run_args = argparse.Namespace(work_root=work, preserve_root=args.preserve_root,
        source_bundle=bundle, phase1=Path(config["phase1"]), toolchain=config["toolchain"],
        jobs=config["jobs"], cpu_list=config["cpu_list"], rustflags=config["rustflags"],
        cargo_home=Path(config["cargo_home"]) if config["cargo_home"] else None,
        regression_tests=config["regression_tests"], minimum_available_gib=48,
        minimum_host_free_gib=20, cpu_mask=1, through="prepare")
    runner = module.Runner(run_args)
    try:
        runner.check_sources()
        runner.stage_path("build")
        output.mkdir(parents=True, mode=0o700)
        for file, name in [(Path(__file__), "build_registered_acceptance.py"),
                           (tools / "run_wrapper.py", "run_wrapper.py"),
                           (tools / "wrapper_receipts.py", "wrapper_receipts.py"),
                           (bundle / "source-audit.json", "source-id.json"),
                           (manifest_file, "source-files.json"),
                           (work / "run-config.json", "wrapper-run-config.json"),
                           (runner.adapter / "Cargo.lock", "adapter.Cargo.lock"),
                           (runner.src / "hypercat/Cargo.lock", "hypercat.Cargo.lock"),
                           (runner.profile, "profile.json")]:
            module.copy_verified(file, output / name)
        cargo = Path.home() / ".cargo/bin" / ("cargo.exe" if os.name == "nt" else "cargo")
        command = [cargo, "+" + run_args.toolchain, "build", "--release", "--locked", "--no-default-features",
                   "--features", "small-wrapper-v2,profile-internals", "--bin", "monad-zisk-relation", "-j", str(run_args.jobs)]
        module.json_new(output / "build-plan.json", {"registration_id": REGISTRATION_ID,
            "source_archive_sha256": ARCHIVE_SHA, "argv": list(map(str, command)),
            "cwd": str(runner.adapter), "target_dir": str(work / "target"),
            "tests_run": False, "proofs_run": False, "target_reused_from_wrapper_build": True})
        try:
            runner.command(output, "cargo-build", command, cwd=runner.adapter)
            runner.check_sources()
            binary = "monad-zisk-relation.exe" if os.name == "nt" else "monad-zisk-relation"
            module.copy_verified(work / "target/release" / binary, output / binary)
            (output / binary).chmod(0o700)
            pdb = work / "target/release/monad_zisk_relation.pdb"
            if pdb.exists():
                module.copy_verified(pdb, output / pdb.name)
            module.json_new(output / "receipt.json", {"format": "monad-zisk-registered-source-acceptance-build-v1",
                "registration_id": REGISTRATION_ID, "status": "completed", "source_archive_sha256": ARCHIVE_SHA,
                "source_unchanged_after_build": True, "binary": binary, "binary_sha256": sha(output / binary),
                "tests_run": False, "proofs_run": False, "files": module.inventory(output), "off_machine_backup": False})
            module.check_inventory(output, load(output / "receipt.json")["files"])
        except BaseException as error:
            module.json_new(output / "failed.json", {"status": "failed", "error": str(error),
                "registration_id": REGISTRATION_ID, "files": module.inventory(output)})
            raise
        print(json.dumps({"completed": True, "receipt": str(output / "receipt.json"),
                          "binary": str(output / binary), "tests_run": False, "proofs_run": False}))
    finally:
        for stream in reversed(runner.lock_streams):
            stream.close()


if __name__ == "__main__":
    main()
