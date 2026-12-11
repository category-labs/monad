"""Preserve exact pinned Git objects without unrelated commit history.

Each pack contains the original commit object and its complete tree/blob
closure. The commit is an explicit shallow boundary, not a replacement commit.
Capture reads the active checkout with optional Git index writes disabled.
Restore uses only the saved packs and creates a new isolated checkout; no fetch,
build, benchmark, witness access, or deletion occurs.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
from wrapper_receipts import copy_verified, json_new, outside_git, sha

PIN = "3e01251d5df91144c1a8cd282bc3a53a44ed394a"
ENV = {**os.environ, "GIT_OPTIONAL_LOCKS": "0", "GIT_NO_LAZY_FETCH": "1",
       "GIT_TERMINAL_PROMPT": "0", "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_NOSYSTEM": "1",
       "GIT_ALLOW_PROTOCOL": "file"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def git(repo, *args, text=True):
    return subprocess.check_output(["git", "-C", str(repo), *args], env=ENV, text=text)


def status(repo):
    return git(repo, "status", "--porcelain=v1", "--untracked-files=normal")


def submodules(root):
    lines = git(root, "submodule", "status", "--recursive").splitlines()
    initialized, missing = [], []
    for line in lines:
        match = re.fullmatch(r"([ +-])([0-9a-f]{40}) (\S+)(?: \(.*\))?", line)
        require(match is not None, f"unrecognized submodule status: {line}")
        marker, commit, name = match.groups()
        require(marker != "+", f"submodule is not at its pin: {name}")
        require(not Path(name).is_absolute() and ".." not in Path(name).parts, "unsafe submodule path")
        (missing if marker == "-" else initialized).append({"path": name, "commit": commit})
    return initialized, missing


def exact_objects(repo, commit):
    tree = git(repo, "rev-parse", commit + "^{tree}").strip()
    objects = {commit, tree}
    links = {}
    entries = git(repo, "ls-tree", "-r", "-t", "-z", commit, text=False).split(b"\0")
    for entry in entries:
        if not entry:
            continue
        prefix, name = entry.split(b"\t", 1)
        mode, kind, oid = prefix.decode("ascii").split()
        if mode == "160000":
            links[name.decode("utf-8")] = oid
        else:
            require(kind in ("tree", "blob"), "unexpected object kind")
            objects.add(oid)
    return tree, sorted(objects), links


def capture(args):
    source = args.source.resolve(strict=True)
    require(git(source, "rev-parse", "HEAD").strip() == PIN, "root commit differs from original pin")
    require(not status(source), "active root checkout is not clean")
    modules, missing = submodules(source)
    repos = [{"path": ".", "commit": PIN}, *modules]
    output = outside_git(args.output)
    output.mkdir(parents=True, mode=0o700)
    require(not any(output.iterdir()), "capture output must be empty")
    (output / "packs").mkdir()
    (output / "logs").mkdir()
    captured = []
    for index, repo in enumerate(repos):
        path = source if repo["path"] == "." else source / repo["path"]
        commit = repo["commit"]
        require(git(path, "rev-parse", "HEAD").strip() == commit and not status(path),
                f"active checkout differs: {repo['path']}")
        tree, objects, links = exact_objects(path, commit)
        stem = f"{index:02d}"
        pack = output / "packs" / (stem + ".pack")
        object_list = ("\n".join(objects) + "\n").encode()
        with (output / "packs" / (stem + ".objects")).open("xb") as stream:
            stream.write(object_list)
        command = ["git", "-C", str(path), "pack-objects", "--stdout", "--compression=1", "--window=0", "--threads=1", "--no-reuse-delta"]
        with pack.open("xb") as target, (output / "logs" / (stem + ".pack.stderr")).open("xb") as log:
            result = subprocess.run(command, input=object_list, stdout=target, stderr=log, env=ENV, check=False)
            target.flush()
            os.fsync(target.fileno())
        require(result.returncode == 0, f"pack failed for {repo['path']}")
        require(git(path, "rev-parse", "HEAD").strip() == commit and not status(path),
                f"active checkout changed while packing: {repo['path']}")
        captured.append({**repo, "tree": tree, "object_count": len(objects), "gitlinks": links,
                         "pack": pack.relative_to(output).as_posix(), "bytes": pack.stat().st_size,
                         "sha256": sha(pack), "object_list_sha256": hashlib.sha256(object_list).hexdigest(),
                         "original_object_storage": git(path, "count-objects", "-vH").strip(),
                         "command": command, "exit_status": 0})
        print(json.dumps({"captured": repo["path"], "objects": len(objects), "pack_bytes": pack.stat().st_size}), flush=True)
    require(submodules(source) == (modules, missing), "submodule state changed during capture")
    copy_verified(Path(__file__).resolve(), output / Path(__file__).name)
    copy_verified(Path(__file__).with_name("wrapper_receipts.py"), output / "wrapper_receipts.py")
    json_new(output / "manifest.json", {"format": "pinned-git-object-checkpoint-v1", "root_commit": PIN,
             "repositories": captured, "uninitialized_submodules": missing,
             "total_pack_bytes": sum(repo["bytes"] for repo in captured),
             "history_scope": "One authentic commit with full tree/blob closure per initialized repository; explicit shallow boundary omits parent history.",
             "active_checkout_writes_disabled": True, "remote_fetch_performed": False,
             "private_witness_or_build_objects_included": False, "off_machine_backup": False})


def restore(args):
    snapshot = args.output.resolve(strict=True)
    manifest = json.loads((snapshot / "manifest.json").read_text())
    require(manifest["root_commit"] == PIN, "snapshot root pin differs")
    destination = outside_git(args.verify_checkout)
    require(not destination.exists(), "restored checkout must be a new path")
    destination.mkdir(parents=True, mode=0o700)
    logs = destination.parent / (destination.name + "-verification")
    logs.mkdir(mode=0o700)
    result_rows = []
    for index, repo in enumerate(manifest["repositories"]):
        path = destination if repo["path"] == "." else destination / repo["path"]
        require(path == destination or destination in path.parents, "unsafe restored repository path")
        path.mkdir(parents=True, exist_ok=True)
        require(not any(path.iterdir()), f"restored submodule directory is not empty: {path}")
        pack = snapshot / repo["pack"]
        require(pack.stat().st_size == repo["bytes"] and sha(pack) == repo["sha256"], "pack read-back hash differs")
        log_path = logs / f"{index:02d}.log"
        commands = []
        with log_path.open("xb") as log:
            def run(*arguments, stdin=None):
                command = ["git", "-C", str(path), *arguments]
                commands.append(command)
                done = subprocess.run(command, stdin=stdin, stdout=log, stderr=log, env=ENV, check=False)
                require(done.returncode == 0, f"restore step failed; inspect {log_path}")
            run("init", "--initial-branch=pinned")
            run("config", "core.autocrlf", "false")
            run("config", "core.filemode", "true")
            with pack.open("rb") as stream:
                run("index-pack", "--stdin", stdin=stream)
            (path / ".git/shallow").write_text(repo["commit"] + "\n")
            run("update-ref", "refs/heads/pinned", repo["commit"])
            run("checkout", "--detach", repo["commit"])
            run("fsck", "--full", "--strict")
            # Registers gitlink URLs locally; no submodule update or fetch.
            if (path / ".gitmodules").is_file():
                run("submodule", "init")
        require(git(path, "rev-parse", "HEAD").strip() == repo["commit"], "restored HEAD differs")
        tree, objects, _ = exact_objects(path, repo["commit"])
        require(tree == repo["tree"] and len(objects) == repo["object_count"], "restored object closure differs")
        require(not status(path), f"restored repository is dirty: {repo['path']}")
        result_rows.append({"path": repo["path"], "commit": repo["commit"], "git_fsck_strict_passed": True,
                            "clean_checkout": True, "commands": commands, "log_sha256": sha(log_path)})
    actual_modules, actual_missing = submodules(destination)
    expected_modules = [{"path": repo["path"], "commit": repo["commit"]} for repo in manifest["repositories"][1:]]
    require(actual_modules == expected_modules and actual_missing == manifest["uninitialized_submodules"],
            "restored recursive submodule pins differ")
    require(not status(destination), "restored root checkout is not clean")
    json_new(logs / "verification.json", {"format": "pinned-git-offline-restore-v1",
             "source_manifest_sha256": sha(snapshot / "manifest.json"), "checkout": str(destination),
             "repositories": result_rows, "all_recursive_submodule_pins_match": True,
             "root_clean": True, "network_access_used": False})
    print(json.dumps({"restored_checkout": str(destination), "verified_repositories": len(result_rows),
                      "verification_receipt": str(logs / "verification.json")}), flush=True)


def main():
    os.umask(0o077)
    require(sys.platform.startswith("linux"), "capture/restore use Linux Git and tracked Unix modes")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["capture", "restore"])
    parser.add_argument("--source", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--verify-checkout", type=Path)
    args = parser.parse_args()
    if args.stage == "capture":
        require(args.source is not None, "capture requires --source")
        capture(args)
    else:
        require(args.verify_checkout is not None, "restore requires --verify-checkout")
        restore(args)


if __name__ == "__main__":
    main()
