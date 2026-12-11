"""Record a single explicitly scheduled local command in private durable storage.

This is a command/receipt recorder, not a scheduler. The caller must serialize
proofs and benchmarks. Inputs named with --snapshot are copied and checked before
launch, so later edits to orchestration scripts cannot erase the executed recipe.
"""

from __future__ import annotations

import argparse
import datetime
import json
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import sys
import time

sys.dont_write_bytecode = True
from wrapper_receipts import copy_verified, json_new, outside_git, sha


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--cwd", type=Path, required=True)
    parser.add_argument("--snapshot", action="append", type=Path, default=[])
    parser.add_argument("--env", action="append", default=[])
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command
    if command[:1] == ["--"]:
        command = command[1:]
    if not command:
        parser.error("supply a command after --")
    destination = outside_git(args.receipt)
    destination.mkdir(parents=True, exist_ok=False, mode=0o700)
    cwd = args.cwd.resolve(strict=True)
    environment = os.environ.copy()
    overrides = {}
    for item in args.env:
        name, separator, value = item.partition("=")
        if not separator or not name:
            parser.error("--env must be NAME=VALUE")
        overrides[name] = value
    environment.update(overrides)
    snapshots = []
    for index, source in enumerate([Path(__file__), Path(__file__).with_name("wrapper_receipts.py"), *args.snapshot]):
        source = source.resolve(strict=True)
        target = destination / "scripts" / f"{index:02d}-{source.name}"
        snapshots.append({"source": str(source), "copy": target.relative_to(destination).as_posix(),
                          **copy_verified(source, target)})
    executable = shutil.which(command[0], path=environment.get("PATH"))
    if executable is None:
        raise FileNotFoundError(command[0])
    executable = Path(executable).resolve(strict=True)
    selected = ["PATH", "RUSTFLAGS", "CARGO_TARGET_DIR", "CARGO_HOME", "RAYON_NUM_THREADS",
                "OMP_NUM_THREADS", "CMAKE_BUILD_PARALLEL_LEVEL", "ZISK_HOME", "ZISK_CACHE_DIR"]
    receipt = {"format": "local-command-v1", "argv": command, "cwd": str(cwd),
               "environment": {name: environment.get(name) for name in sorted(set(selected) | set(overrides))},
               "executable": str(executable), "executable_sha256": sha(executable),
               "script_snapshots": snapshots, "platform": platform.platform(),
               "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
               "off_machine_backup": False}
    effective = command
    if os.name != "nt" and Path("/usr/bin/time").is_file():
        effective = ["/usr/bin/time", "-v", "-o", str(destination / "resources.txt"), *command]
    receipt["effective_argv"] = effective
    json_new(destination / "command.json", receipt)
    started = time.monotonic()
    with (destination / "stdout.log").open("xb") as stdout, (destination / "stderr.log").open("xb") as stderr:
        process = subprocess.Popen(effective, cwd=cwd, env=environment, stdout=stdout, stderr=stderr,
                                   start_new_session=os.name != "nt")
        json_new(destination / "process.json", {"pid": process.pid, "parent_pid": os.getpid()})
        try:
            code = process.wait()
        except BaseException:
            if os.name == "nt":
                subprocess.run(["taskkill", "/PID", str(process.pid), "/T", "/F"],
                               stdout=stderr, stderr=stderr, check=False)
            else:
                os.killpg(process.pid, signal.SIGTERM)
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                if os.name == "nt":
                    process.kill()
                else:
                    os.killpg(process.pid, signal.SIGKILL)
                process.wait()
            json_new(destination / "interrupted.json", {"exit_status": process.returncode})
            raise
    files = {}
    for name in ("stdout.log", "stderr.log", "resources.txt", "command.json", "process.json"):
        file = destination / name
        if file.is_file():
            files[name] = {"bytes": file.stat().st_size, "sha256": sha(file)}
    json_new(destination / "result.json", {"exit_status": code,
             "elapsed_seconds": time.monotonic() - started, "files": files,
             "completed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat()})
    print(json.dumps({"receipt": str(destination), "exit_status": code}), flush=True)
    return code


if __name__ == "__main__":
    sys.exit(main())
