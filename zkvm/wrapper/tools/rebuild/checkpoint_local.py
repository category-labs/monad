"""Versioned local preservation of completed native work and source acceptance.

No existing checkpoint or frozen runner file is changed. Fixture checkpointing
omits native-build only after checking its separately preserved executables and
configuration. The acceptance-build action builds one existing binary; it does
not execute tests, a proof, or a benchmark.
"""

from __future__ import annotations

import argparse
import contextlib
import datetime
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import uuid

sys.dont_write_bytecode = True
from wrapper_receipts import check_inventory, copy_verified, inventory, json_new, outside_git, sha

PIN = "3e01251d5df91144c1a8cd282bc3a53a44ed394a"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def metadata(path):
    return json.loads(path.read_text(encoding="utf-8"))


def fresh(root, label):
    root = outside_git(root)
    root.mkdir(parents=True, exist_ok=True, mode=0o700)
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    result = root / f"{label}.{stamp}.{uuid.uuid4().hex[:8]}"
    result.mkdir(mode=0o700)
    return result


def tree_files(root, omit_top=()):
    result = []
    for directory, children, names in os.walk(root, followlinks=False):
        if Path(directory) == root:
            children[:] = [name for name in children if name not in omit_top]
        children[:] = sorted(name for name in children if name != "__pycache__")
        for name in children + names:
            require(not (Path(directory) / name).is_symlink(), "checkpoint source contains a symlink")
        for name in sorted(names):
            path = Path(directory) / name
            require(path.is_file(), "checkpoint source contains a nonregular file")
            result.append(path)
    return result


def copy_selection(source, destination, files):
    entries = []
    for file in files:
        relative = file.relative_to(source)
        copied = copy_verified(file, destination / relative)
        entries.append({"path": relative.as_posix(), "bytes": copied["bytes"], "sha256": copied["sha256"]})
    check_inventory(source, entries)
    check_inventory(destination, entries)
    return entries


def fixture(args):
    source = outside_git(args.source).resolve(strict=True)
    destination = outside_git(args.destination)
    require(source != destination and source not in destination.parents and destination not in source.parents,
            "fixture source and destination must be distinct nonnested trees")
    native = metadata(source / "native-receipt.json")
    require(native.get("native_matches_independent_manifest") is True and native.get("monad_revision") == PIN,
            "native fixture acceptance is missing")
    preservation = metadata(source / "native-preservation.json")
    require(preservation.get("format") == "monad-l2-native-preservation-v1" and preservation.get("monad_revision") == PIN,
            "native finalization receipt is missing")
    required = {"bin/monad-zkvm-corpus-gen", "bin/monad-zkvm-x86-test-runner",
                "native-provenance/compile_commands.json", "native-provenance/CMakeCache.txt"}
    require(required <= set(preservation["files"]), "native binaries/configuration were not finalized")
    for receipt in [native, preservation]:
        entries = [{"path": name, **details} for name, details in receipt["files"].items()]
        check_inventory(source, entries)
    for name in ["monad-zkvm-corpus-gen", "monad-zkvm-x86-test-runner"]:
        require(sha(source / "bin" / name) == sha(source / "native-build/zkvm/guest" / name),
                "finalized native executable differs from its build output")
    for name in ["compile_commands.json", "CMakeCache.txt"]:
        require(sha(source / "native-provenance" / name) == sha(source / "native-build" / name),
                "finalized native configuration differs from its build output")
    checkpoint = fresh(args.checkpoint_root, "native-fixture")
    entries = copy_selection(source, destination, tree_files(source, {"native-build"}))
    scripts = args.rebuild_tools.resolve(strict=True)
    script_entries = copy_selection(scripts, checkpoint / "rebuild-tools", tree_files(scripts))
    monad = args.monad_source.resolve(strict=True)
    def git(*arguments):
        return subprocess.check_output(["git", "-C", str(monad), *arguments])
    require(git("rev-parse", "HEAD").decode().strip() == PIN, "native source revision differs")
    provenance = checkpoint / "source-provenance"
    provenance.mkdir(mode=0o700)
    for name, arguments in [("monad-head.txt", ("rev-parse", "HEAD")),
                            ("monad-status.txt", ("status", "--porcelain=v1", "--untracked-files=normal")),
                            ("monad-submodules.txt", ("submodule", "status", "--recursive")),
                            ("monad.diff", ("diff", "--binary", "HEAD"))]:
        with (provenance / name).open("xb") as stream:
            stream.write(git(*arguments))
    patch_root = monad / "zkvm/toolchain/zisk-dma-gcc"
    patch_entries = copy_selection(patch_root, provenance / "zisk-dma-gcc", tree_files(patch_root))
    copy_verified(monad / ".gitmodules", provenance / ".gitmodules")
    receipt = {"format": "monad-zisk-native-checkpoint-v1", "source": str(source),
               "destination": str(destination), "files": entries, "rebuild_scripts": script_entries,
               "dma_patch_sources": patch_entries, "native_finalization_sha256": sha(source / "native-preservation.json"),
               "excluded": ["native-build/", "__pycache__/"],
               "exclusion_basis": "Exact native executables, compile commands and CMake cache were finalized and hash-matched before omitting the reproducible build tree.",
               "all_copied_files_read_back_verified": True, "source_deleted": False,
               "full_monad_source_archive_included": False,
               "source_recovery": "Recorded Monad commit, recursive submodule pins, working-tree diff, build configuration and DMA patches; the Windows Monad Git repository retains the pinned source.",
               "off_machine_backup": False}
    json_new(checkpoint / "checkpoint.json", receipt)
    json_new(checkpoint / "checkpoint-files.json", inventory(checkpoint))
    print(json.dumps({"checkpoint": str(checkpoint), "fixture_destination": str(destination),
                      "fixture_files": len(entries), "fixture_bytes": sum(item["bytes"] for item in entries),
                      "script_files": len(script_entries), "read_back_verified": True,
                      "checkpoint_sha256": sha(checkpoint / "checkpoint.json")}, indent=2))


@contextlib.contextmanager
def build_locks():
    with contextlib.ExitStack() as stack:
        paths = [Path.home() / ".cache/hypercat-benchmark.lock" if os.name == "nt" else Path("/tmp/hypercat-benchmark.lock"),
                 Path.home() / ".cache/zisk-wrapper-phase3/active.lock"]
        for path in paths:
            path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
            stream = stack.enter_context(path.open("a+b"))
            if os.name == "nt":
                import msvcrt
                if stream.tell() == 0:
                    stream.write(b"\0")
                    stream.flush()
                stream.seek(0)
                msvcrt.locking(stream.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                import fcntl
                fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield [str(path) for path in paths]


def acceptance_build(args):
    work = outside_git(args.wrapper_work).resolve(strict=True)
    bundle = outside_git(args.source_bundle).resolve(strict=True)
    audit = metadata(bundle / "source-audit.json")
    require(audit["profile"] == "monad-zisk-small-wrapper-indexed-v2-uniform30", "wrong source profile")
    require(sha(bundle / "sources.tar.gz") == audit["archive_sha256"], "source archive changed")
    require(sha(bundle / "source-files.json") == audit["source_manifest_sha256"], "source manifest changed")
    entries = metadata(bundle / "source-files.json")
    check_inventory(work / "src", entries)
    output = fresh(args.output_root, "source-acceptance")
    adapter = work / "src/monad/zkvm/wrapper/adapter"
    command = ["cargo", "+1.94.1", "build", "--release", "--locked", "--no-default-features",
               "--features", "small-wrapper-v2,profile-internals", "--bin", "monad-zisk-relation", "-j2"]
    environment = {"CARGO_TARGET_DIR": str(work / "target"), "RUSTFLAGS": "-C target-cpu=native",
                   "CMAKE_BUILD_PARALLEL_LEVEL": "2", "RAYON_NUM_THREADS": "1"}
    env = {**os.environ, **environment}
    env["PATH"] = str(Path.home() / ".cargo/bin") + os.pathsep + env.get("PATH", "")
    with build_locks() as locks:
        json_new(output / "command.json", {"argv": command, "cwd": str(adapter), "environment": environment, "held_locks": locks})
        json_new(output / "source-id.json", audit)
        copy_verified(adapter / "Cargo.lock", output / "adapter.Cargo.lock")
        copy_verified(work / "src/hypercat/Cargo.lock", output / "hypercat.Cargo.lock")
        copy_verified(Path(__file__).resolve(), output / "checkpoint_local.py")
        start = time.monotonic()
        with (output / "stdout.log").open("xb") as stdout, (output / "stderr.log").open("xb") as stderr:
            completed = subprocess.run(command, cwd=adapter, env=env, stdout=stdout, stderr=stderr, check=False)
        json_new(output / "process.json", {"exit_status": completed.returncode,
                 "elapsed_seconds": time.monotonic() - start, "tests_run": False, "proofs_run": False})
        require(completed.returncode == 0, f"acceptance build failed; logs retained in {output}")
        filename = "monad-zisk-relation.exe" if os.name == "nt" else "monad-zisk-relation"
        copy_verified(work / "target/release" / filename, output / filename)
        (output / filename).chmod(0o700)
        for symbol in {"monad-zisk-relation.pdb", "monad_zisk_relation.pdb"}:
            if (work / "target/release" / symbol).exists():
                copy_verified(work / "target/release" / symbol, output / symbol)
        check_inventory(work / "src", entries)
        receipt = {"format": "monad-zisk-source-acceptance-build-v1", "binary": filename,
                   "binary_sha256": sha(output / filename), "source_archive_sha256": audit["archive_sha256"],
                   "source_unchanged_after_build": True, "files": inventory(output),
                   "tests_run": False, "proofs_run": False, "off_machine_backup": False}
        json_new(output / "receipt.json", receipt)
    print(json.dumps({"output": str(output), "binary": str(output / filename),
                      "sha256": receipt["binary_sha256"], "exit_status": 0}, indent=2))


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    command = commands.add_parser("fixture")
    for name in ["source", "destination", "checkpoint-root", "rebuild-tools", "monad-source"]:
        command.add_argument("--" + name, type=Path, required=True)
    command.set_defaults(action=fixture)
    command = commands.add_parser("acceptance-build")
    for name in ["wrapper-work", "source-bundle", "output-root"]:
        command.add_argument("--" + name, type=Path, required=True)
    command.set_defaults(action=acceptance_build)
    args = parser.parse_args()
    args.action(args)


if __name__ == "__main__":
    main()
