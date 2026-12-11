"""Redirect only explicitly listed stock compressor helpers; never replace on install.

No live action is implicit. Plan, probe, install, and restore are separate commands.
Install uses atomic symlink creation; an existing destination is always skipped.
Restore requires a finished recorded session, no inode users, and stable hashes.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import sys
import time

sys.dont_write_bytecode = True
from monitor_linux_resources import proc_stat, utc
from wrapper_receipts import copy_verified, json_new, outside_git, sha

SOURCE_HASHES = {
    "io/bin_file_writer.rs": "81e40cee744c3d085d776c65c51530632ceaae8ec6755849d2e3d0f90597d1b7",
    "io/bin_file.rs": "fe9476a00817773fd16d2b6f59c75bb79aa12664d5264d06f7f2f2e0cad24305",
    "proving_key/recursive.rs": "7393c7ce9a7d19274dac60eed4fc0c472ca44d133b6678f1ca56515e2fc34a52",
    "commands/recursive_setup.rs": "d98153392da8cbc0432c945aa22996ce22d72a1a5718ce65a98409f41fbcaae2",
}
AIRS = set("Main MemAlignLarge BinaryLarge BinaryHuge BinaryAddHiHuge BinaryExtensionLarge "
           "ArithEq ArithEqLarge Arith256X Arith256XLarge ArithSecp256K1 ArithSecp256K1Large "
           "ArithBn254 ArithBn254Large ArithEq384 ArithEq384Large BabyJubJub Keccakf Sha256f "
           "Poseidon Blake2br Blake3f Blake2s Dma64AlignedLarge".split())
NAMES = ("compressor.bin", "compressor.verifier.bin")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def load(path):
    require(path.is_file() and not path.is_symlink(), f"not a regular JSON file: {path}")
    require(path.stat().st_size <= 4 * 1024 * 1024, "oversized JSON")
    return json.loads(path.read_bytes())


def windows_private(path):
    path = outside_git(path)
    require(str(path).startswith("/mnt/c/"), "provenance/output must be on the private Windows drive")
    return path


def filesystem(path):
    path = path.resolve()
    candidates = []
    for line in Path("/proc/self/mountinfo").read_text().splitlines():
        left, right = line.split(" - ", 1)
        raw = left.split()[4]
        mount = Path(re.sub(r"\\([0-7]{3})", lambda m: chr(int(m[1], 8)), raw))
        if path == mount or mount in path.parents:
            candidates.append((len(str(mount)), right.split()[0]))
    return max(candidates)[1]


def inode(path):
    info = path.stat()
    return info.st_dev, info.st_ino


def identity(path):
    info = path.stat()
    return (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns)


def safe_parents(path, root, create=True):
    require(path.is_relative_to(root), "destination escapes build directory")
    current = root
    for part in path.relative_to(root).parts[:-1]:
        current /= part
        if create:
            try:
                current.mkdir()
            except FileExistsError:
                pass
        require(stat.S_ISDIR(current.lstat().st_mode), f"non-directory or linked parent: {current}")


def snapshot_scripts(output):
    for name in ("redirect_helper_files.py", "wrapper_receipts.py", "monitor_linux_resources.py"):
        copy_verified(Path(__file__).with_name(name).resolve(), output / "scripts" / name)


def provenance(output):
    json_new(output / "invocation.json", {"argv": [sys.executable, *sys.argv], "utc": utc(),
             "boot_id": Path("/proc/sys/kernel/random/boot_id").read_text().strip(),
             "mount_namespace": os.readlink("/proc/self/ns/mnt"), "off_machine_backup": False})


def seal(output):
    files = {}
    for path in sorted(output.rglob("*")):
        if path.is_file() and not path.is_symlink():
            files[path.relative_to(output).as_posix()] = {"bytes": path.stat().st_size, "sha256": sha(path)}
    for name, record in files.items():
        require(sha(output / name) == record["sha256"], "provenance readback mismatch")
    json_new(output / "manifest.json", {"files": files, "readback_verified": True, "off_machine_backup": False})


def verify_plan(plan):
    require(plan["format"] == "compressor-helper-redirection-v1", "wrong plan format")
    require(plan["script_sha256"] == sha(Path(__file__).resolve()), "plan belongs to another helper revision")
    build = windows_private(Path(plan["build_dir"]))
    target = outside_git(Path(plan["ext4_root"]))
    require(filesystem(target.parent) == "ext4", "target parent must be ext4")
    require(not target.is_relative_to(build) and not build.is_relative_to(target), "roots overlap")
    seen = set()
    for item in plan["files"]:
        relative = Path(item["relative"])
        require(len(relative.parts) == 7 and relative.parts[:4] == ("provingKey", "zisk", "Zisk", "airs")
                and relative.parts[4] in AIRS and relative.parts[5] == "compressor"
                and relative.parts[6] in NAMES, "destination not in compressor helper allowlist")
        require(item["relative"] not in seen, "duplicate destination")
        seen.add(item["relative"])
        require(Path(item["source"]) == target / relative.parts[4] / relative.parts[6], "unexpected ext4 filename")
    require(0 < len(seen) <= 48, "expected a nonempty finite list of at most 48 files")
    for relative, expected in SOURCE_HASHES.items():
        path = Path(plan["proofman_source"]) / "setup/pil2-stark/src" / relative
        require(sha(path) == expected, f"audited writer/scheduler source changed: {path}")
    return build, target


def create_plan(args):
    build = windows_private(args.build_dir).resolve(strict=True)
    airs = args.airs.split(",")
    require(len(set(airs)) == len(airs) and set(airs) <= AIRS, "invalid/duplicate AIR allowlist")
    target = outside_git(args.ext4_root)
    require(not target.exists(), "ext4 root must be new")
    plan = {"format": "compressor-helper-redirection-v1", "created_utc": utc(),
            "build_dir": str(build), "ext4_root": str(target),
            "setup_receipt": str(windows_private(args.setup_receipt)),
            "proofman_source": str(args.proofman_source.resolve(strict=True)),
            "script_sha256": sha(Path(__file__).resolve()), "source_sha256": SOURCE_HASHES,
            "files": [{"relative": f"provingKey/zisk/Zisk/airs/{air}/compressor/{name}",
                       "source": str(target / air / name)} for air in airs for name in NAMES],
            "off_machine_backup": False}
    verify_plan(plan)
    json_new(windows_private(args.out), plan)
    print(json.dumps({"plan": str(args.out), "files": len(plan["files"]), "sha256": sha(args.out)}))


def original_session(plan, expected=None):
    receipt = Path(plan["setup_receipt"])
    metadata = load(receipt / "process.json")
    if expected is None:
        require(not (receipt / "result.json").exists(), "setup already has a final receipt")
        leader = proc_stat(metadata["pid"])
        require(leader["parent_pid"] == metadata["parent_pid"] and leader["session"] == leader["pid"],
                "unexpected setup leader identity")
        require(os.readlink(f"/proc/{leader['pid']}/ns/mnt") == os.readlink("/proc/self/ns/mnt"),
                "setup uses another mount namespace")
        return {"leader": leader, "process_sha256": sha(receipt / "process.json"),
                "command_sha256": sha(receipt / "command.json")}
    require(sha(receipt / "process.json") == expected["process_sha256"], "process receipt changed")
    result = load(receipt / "result.json")
    require(type(result.get("exit_status")) is int, "missing recorded setup exit")
    for name, expected_hash in (("process.json", expected["process_sha256"]),
                                ("command.json", expected["command_sha256"])):
        require(sha(receipt / name) == expected_hash
                and result.get("files", {}).get(name, {}).get("sha256") == expected_hash,
                f"final recorder receipt does not bind captured {name}")
    try:
        current = proc_stat(expected["leader"]["pid"])
    except FileNotFoundError:
        current = None
    require(current is None, "original leader PID still exists or has been reused; refuse restoration")
    for entry in Path("/proc").iterdir():
        if not entry.name.isdigit():
            continue
        try:
            process = proc_stat(int(entry.name))
        except (FileNotFoundError, ProcessLookupError):
            continue
        require(process["session"] != expected["leader"]["session"], "original setup session still has members")
    return result


def users_absent(paths):
    wanted = {inode(path) for path in paths}
    for process in Path("/proc").iterdir():
        if not process.name.isdigit():
            continue
        try:
            for fd in (process / "fd").iterdir():
                try:
                    info = fd.stat()
                except (FileNotFoundError, ProcessLookupError):
                    continue
                require((info.st_dev, info.st_ino) not in wanted, f"file still open by {fd}")
            for line in (process / "maps").read_text().splitlines():
                fields = line.split(None, 5)
                major, minor = (int(part, 16) for part in fields[3].split(":"))
                key = os.makedev(major, minor), int(fields[4])
                require(key not in wanted, f"file remains memory-mapped by PID {process.name}")
        except (FileNotFoundError, ProcessLookupError):
            continue


def copy_back(destination, source, temporary):
    require(destination.is_symlink() and os.readlink(destination) == str(source), "redirection link changed")
    before = identity(source)
    require(stat.S_ISREG(source.lstat().st_mode) and before[2] > 0, "empty/nonregular source; do not publish")
    expected = sha(source)
    require(shutil.disk_usage(destination.parent).free > before[2] + 1024 * 1024, "insufficient copy-back disk space")
    with source.open("rb") as src, temporary.open("xb") as dst:
        shutil.copyfileobj(src, dst, 4 * 1024 * 1024)
        dst.flush()
        os.fsync(dst.fileno())
    require(sha(temporary) == expected and identity(source) == before and sha(source) == expected,
            "copy-back hash or source-stability check failed")
    require(destination.is_symlink() and os.readlink(destination) == str(source), "link changed before replacement")
    users_absent([source])
    os.replace(temporary, destination)  # Replaces the symlink directory entry, not its referent.
    directory_fd = os.open(destination.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(directory_fd)
    finally:
        os.close(directory_fd)
    require(stat.S_ISREG(destination.lstat().st_mode) and sha(destination) == expected,
            "final regular file failed readback")
    return {"destination": str(destination), "source_retained": str(source),
            "bytes": before[2], "sha256": expected, "regular_file_readback_verified": True}


def install(args):
    plan = load(args.plan)
    build, target = verify_plan(plan)
    require((build / "provingKey").is_dir(), "start stock setup before installing; do not preempt its startup guard")
    probe = load(args.probe_receipt)
    require(probe.get("passed") is True and probe.get("script_sha256") == plan["script_sha256"],
            "run the separate filesystem probe for this helper revision first")
    binding = original_session(plan)
    state = windows_private(args.state)
    require(not state.is_relative_to(build) and not build.is_relative_to(state), "state and build trees overlap")
    state.mkdir(parents=True, exist_ok=False, mode=0o700)
    target.mkdir(parents=True, exist_ok=False, mode=0o700)
    snapshot_scripts(state)
    provenance(state)
    json_new(state / "plan.json", plan)
    json_new(state / "binding.json", binding)
    copy_verified(args.probe_receipt, state / "probe.json")
    for name in ("process.json", "command.json"):
        copy_verified(Path(plan["setup_receipt"]) / name, state / "setup-receipt" / name)
    for relative in SOURCE_HASHES:
        copy_verified(Path(plan["proofman_source"]) / "setup/pil2-stark/src" / relative,
                      state / "sources" / relative)
    entries = []
    error = None
    with (state / "events.jsonl").open("x") as journal:
        try:
            for item in plan["files"]:
                destination, source = build / item["relative"], Path(item["source"])
                safe_parents(destination, build)
                source.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
                with source.open("xb"):
                    pass
                entry = {**item, "destination": str(destination), "source_inode": list(inode(source)), "status": "prepared"}
                entries.append(entry)
                journal.write(json.dumps(entry) + "\n"); journal.flush(); os.fsync(journal.fileno())
                try:
                    os.symlink(str(source), destination)
                except FileExistsError:
                    entry["status"] = "skipped_existing"
                else:
                    require(destination.is_symlink() and os.readlink(destination) == str(source), "installed link mismatch")
                    entry["status"] = "redirected"
                journal.write(json.dumps(entry) + "\n"); journal.flush(); os.fsync(journal.fileno())
        except Exception as caught:
            error = f"{type(caught).__name__}: {caught}"
        finally:
            json_new(state / "install.json", {"entries": entries, "error": error, "completed_utc": utc(),
                     "source_files_retained": True, "off_machine_backup": False})
    require(error is None, error)
    seal(state)
    print(json.dumps({"state": str(state), "redirected": sum(e["status"] == "redirected" for e in entries),
                      "skipped": sum(e["status"] == "skipped_existing" for e in entries)}))


def restore(args):
    require(args.writers_finished, "explicit --writers-finished assertion required")
    state = windows_private(args.state).resolve(strict=True)
    plan, installation = load(state / "plan.json"), load(state / "install.json")
    build, _ = verify_plan(plan)
    allowed = {item["relative"]: item for item in plan["files"]}
    seen = set()
    # Validate the entire installation record against the approved plan before
    # accessing an entry-controlled source/destination path.
    for entry in installation["entries"]:
        item = allowed.get(entry.get("relative"))
        require(item is not None and entry["relative"] not in seen, "unplanned/duplicate installation entry")
        seen.add(entry["relative"])
        require(entry.get("source") == item["source"]
                and entry.get("destination") == str(build / item["relative"]), "installation entry differs from plan")
        require(entry.get("status") in {"prepared", "redirected", "skipped_existing"}, "unknown entry status")
        require(isinstance(entry.get("source_inode"), list) and len(entry["source_inode"]) == 2
                and all(type(v) is int and v >= 0 for v in entry["source_inode"]), "invalid source inode")
    for entry in installation["entries"]:
        safe_parents(Path(entry["destination"]), build, create=False)
    result = original_session(plan, load(state / "binding.json"))
    output = windows_private(args.out)
    require(not output.is_relative_to(build) and not build.is_relative_to(output), "restore output overlaps build")
    output.mkdir(parents=True, exist_ok=False, mode=0o700)
    snapshot_scripts(output)
    provenance(output)
    for name in ("process.json", "result.json"):
        copy_verified(Path(plan["setup_receipt"]) / name, output / "setup-receipt" / name)
    entries = []
    untouched = []
    for entry in installation["entries"]:
        destination, source = Path(entry["destination"]), Path(entry["source"])
        if entry["status"] == "skipped_existing":
            untouched.append({"destination": str(destination), "status": "skipped_existing"})
        elif entry["status"] == "prepared" and not (
            destination.is_symlink() and os.readlink(destination) == str(source)
        ):
            untouched.append({"destination": str(destination), "status": "prepared_not_linked", "unchanged": True})
        else:
            entries.append(entry)
    json_new(output / "untouched.json", untouched)
    for entry in entries:
        require(stat.S_ISREG(Path(entry["source"]).lstat().st_mode), "source is not a regular file")
    users_absent([Path(e["source"]) for e in entries])
    restored = []
    for index, entry in enumerate(entries):
        destination, source = build / entry["relative"], Path(entry["source"])
        require(list(inode(source)) == entry["source_inode"], "ext4 source inode changed")
        if destination.exists() and not destination.is_symlink():
            source_before, destination_before = identity(source), identity(destination)
            source_hash = sha(source)
            require(stat.S_ISREG(destination.lstat().st_mode) and source.stat().st_size > 0
                    and sha(destination) == source_hash and identity(source) == source_before
                    and identity(destination) == destination_before and sha(source) == source_hash,
                    "already materialized destination differs or changed")
            record = {"destination": str(destination), "source_retained": str(source),
                      "bytes": source_before[2], "sha256": source_hash,
                      "regular_file_readback_verified": True, "already_materialized": True}
        else:
            record = copy_back(destination, source, destination.with_name(destination.name + ".restore-" + str(os.getpid())))
        restored.append(record)
        json_new(output / f"file-{index:02d}.json", record)
    require(all(not Path(e["destination"]).is_symlink() for e in entries), "redirected symlink remains")
    json_new(output / "restore.json", {"restored": restored, "setup_exit_status": result["exit_status"],
             "setup_success_not_inferred_from_copy": True, "completed_utc": utc(), "no_redirected_symlink_remains": True,
             "source_files_retained": True, "off_machine_backup": False})
    seal(output)
    print(json.dumps({"restore_receipt": str(output / "restore.json"), "files": len(restored)}))


def probe(args):
    output, target = windows_private(args.out), outside_git(args.ext4_root)
    require(filesystem(target.parent) == "ext4", "probe target must be ext4")
    output.mkdir(parents=True, exist_ok=False, mode=0o700)
    target.mkdir(parents=True, exist_ok=False, mode=0o700)
    snapshot_scripts(output)
    provenance(output)
    source, link = target / "probe.bin", output / "probe.bin"
    source.write_bytes(b"previous bytes to truncate")
    os.symlink(str(source), link)
    payload = b"chps" + (1).to_bytes(4, "little") + (1).to_bytes(4, "little")
    with link.open("wb", buffering=0) as stream:
        stream.write(payload); stream.write((2).to_bytes(4, "little")); stream.write(bytes(8))
        for value in range(100):
            stream.write(bytes([value]))
        stream.seek(16); stream.write((100).to_bytes(8, "little"))
    expected = payload + (2).to_bytes(4, "little") + (100).to_bytes(8, "little") + bytes(range(100))
    require(source.read_bytes() == expected and link.read_bytes() == expected, "truncate/write/seek probe failed")
    existing = output / "existing.bin"; existing.write_bytes(b"preserve existing")
    try:
        os.symlink(str(source), existing)
    except FileExistsError:
        pass
    else:
        raise ValueError("existing destination was not protected")
    require(existing.read_bytes() == b"preserve existing", "existing destination changed")
    users_absent([source])
    copied = copy_back(link, source, output / "probe.copyback")
    json_new(output / "probe.json", {"passed": True, "scope": "Tiny filesystem semantics probe, not stock proof execution or a benchmark",
             "script_sha256": sha(Path(__file__).resolve()), "source_filesystem": filesystem(source),
             "destination_filesystem": filesystem(link), "copy_back": copied, "off_machine_backup": False})
    seal(output)
    print(json.dumps({"probe_receipt": str(output / "probe.json"), "passed": True}))


def main():
    require(sys.platform == "linux", "Linux/WSL only")
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    p = sub.add_parser("plan")
    for name in ("build-dir", "ext4-root", "setup-receipt", "proofman-source", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--airs", required=True, help="explicit comma-separated configured AIR names")
    p = sub.add_parser("probe"); p.add_argument("--out", type=Path, required=True); p.add_argument("--ext4-root", type=Path, required=True)
    p = sub.add_parser("install")
    for name in ("plan", "probe-receipt", "state"):
        p.add_argument("--" + name, type=Path, required=True)
    p = sub.add_parser("restore")
    p.add_argument("--state", type=Path, required=True); p.add_argument("--out", type=Path, required=True)
    p.add_argument("--writers-finished", action="store_true", required=True)
    args = parser.parse_args()
    {"plan": create_plan, "probe": probe, "install": install, "restore": restore}[args.mode](args)


if __name__ == "__main__":
    main()
