"""Record one Linux server stage while retaining a shared scheduling lock.

The command inherits the lock descriptor, so killing this recorder alone does
not unlock a still-running command. Normal synchronous orchestration must keep
that descriptor open while waiting for nested synchronous commands, even when
those commands start new sessions and close their inherited descriptors. HUP,
TERM and INT record a shutdown request but DO NOT cancel the stage: this recorder
keeps waiting with the lock held. Cancellation needs a separately inspected job
tree. Killing the command/orchestrator too can defeat this cooperative contract.
Production stages and the collector must use the same default lock file. The
explicit lock-file override exists only for isolated process fixtures.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import fcntl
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
REBUILD = Path(__file__).resolve().parents[1] / "rebuild"
sys.path.insert(0, str(REBUILD))
from wrapper_receipts import copy_verified, json_new, outside_git, sha

STOP_SIGNALS = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)


def run(args, lock):
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command:
        raise ValueError("supply a command after --")
    destination = outside_git(args.receipt)
    destination.mkdir(parents=True, exist_ok=False, mode=0o700)
    cwd = args.cwd.resolve(strict=True)
    environment = os.environ.copy()
    overrides = {}
    for item in args.env:
        name, separator, value = item.partition("=")
        if not separator or not name or name == "ZISK_SERVER_LOCK_FD":
            raise ValueError("--env must be NAME=VALUE and cannot replace the scheduling descriptor")
        overrides[name] = value
    environment.update(overrides)
    environment["ZISK_SERVER_LOCK_FD"] = str(lock.fileno())
    executable = shutil.which(command[0], path=environment.get("PATH"))
    if executable is None:
        raise FileNotFoundError(command[0])
    executable = Path(executable).resolve(strict=True)
    snapshots = []
    for index, source in enumerate([Path(__file__), REBUILD / "wrapper_receipts.py", *args.snapshot]):
        source = source.resolve(strict=True)
        target = destination / "scripts" / f"{index:02d}-{source.name}"
        snapshots.append({"source": str(source), "copy": target.relative_to(destination).as_posix(),
                          **copy_verified(source, target)})
    selected = {"PATH", "HOME", "RUSTFLAGS", "CARGO_TARGET_DIR", "CARGO_HOME", "RAYON_NUM_THREADS",
                "OMP_NUM_THREADS", "CMAKE_BUILD_PARALLEL_LEVEL", "ZISK_HOME", "ZISK_CACHE_DIR",
                "ZISK_SERVER_LOCK_FD", *overrides}
    effective = command
    if Path("/usr/bin/time").is_file():
        effective = ["/usr/bin/time", "-v", "-o", str(destination / "resources.txt"), *command]
    receipt = {"format": "server-command-v1", "argv": command, "effective_argv": effective,
               "cwd": str(cwd), "environment": {name: environment.get(name) for name in sorted(selected)},
               "executable": str(executable), "executable_sha256": sha(executable),
               "script_snapshots": snapshots, "platform": platform.platform(),
               "started_utc": datetime.now(timezone.utc).isoformat(), "off_machine_backup": False,
               "lock": {"path": str(lock.name),
                        "inherited_fd": lock.fileno(), "dev": os.fstat(lock.fileno()).st_dev,
                        "ino": os.fstat(lock.fileno()).st_ino},
               "scope": "Cooperative per-user lock inherited by the synchronous command/orchestrator. Nested sessions may close fds while their parent waits. Killing that parent too or detached work requires separate supervision.",
               "shutdown_policy": "HUP/TERM/INT are recorded and deferred until the synchronous command completes. No automatic process termination is performed."}
    json_new(destination / "command.json", receipt)
    requested = {}
    def request_stop(signum, frame):
        name = signal.Signals(signum).name
        requested[name] = requested.get(name, 0) + 1
    previous = {signum: signal.signal(signum, request_stop) for signum in STOP_SIGNALS}
    process = None
    started = time.monotonic()
    try:
        with (destination / "stdout.log").open("xb") as stdout, (destination / "stderr.log").open("xb") as stderr:
            process = subprocess.Popen(effective, cwd=cwd, env=environment, stdout=stdout, stderr=stderr,
                                       start_new_session=True, pass_fds=(lock.fileno(),))
            json_new(destination / "process.json", {"pid": process.pid, "parent_pid": os.getpid(),
                     "session_id": process.pid, "inherited_lock_fd": lock.fileno()})
            request_recorded = False
            while True:
                if requested and not request_recorded:
                    json_new(destination / "shutdown-request.json", {
                        "signals_received": dict(requested),
                        "recorded_utc": datetime.now(timezone.utc).isoformat(),
                        "stage_cancelled": False, "lock_retained": True,
                        "policy": "Waiting for synchronous stage completion; cancellation requires a separately inspected job tree."})
                    request_recorded = True
                try:
                    code = process.wait(timeout=0.2)
                    break
                except subprocess.TimeoutExpired:
                    pass
        # Do not interrupt preservation after the command has exited/been reaped.
        for signum in STOP_SIGNALS:
            signal.signal(signum, signal.SIG_IGN)
        files = {}
        for name in ("stdout.log", "stderr.log", "resources.txt", "command.json", "process.json", "shutdown-request.json"):
            path = destination / name
            if path.is_file():
                files[name] = {"bytes": path.stat().st_size, "sha256": sha(path)}
        result = {"exit_status": code,
                  "status": "completed_after_shutdown_request" if requested else "completed",
                  "shutdown_signals_received": requested, "stage_cancelled": False,
                  "elapsed_seconds": time.monotonic() - started, "files": files,
                  "completed_utc": datetime.now(timezone.utc).isoformat()}
        json_new(destination / "result.json", result)
        print(json.dumps({"receipt": str(destination), "exit_status": code}), flush=True)
        return code
    except BaseException as error:
        # A recording error must not kill only the outer manager and orphan a
        # prover launched by a nested recorder. Retain the lock until it finishes.
        wait_error = None
        if process is not None:
            try:
                process.wait()
            except BaseException as waiting:
                wait_error = str(waiting)
        for signum in STOP_SIGNALS:
            signal.signal(signum, signal.SIG_IGN)
        json_new(destination / "FAILED.json", {"error": str(error), "wait_error": wait_error,
                 "command_exit_status": process.returncode if process else None,
                 "shutdown_signals_received": requested, "automatic_termination_performed": False,
                 "overrides_success_receipts": True})
        raise
    finally:
        for signum, handler in previous.items():
            signal.signal(signum, handler)


def main():
    if not sys.platform.startswith("linux"):
        raise RuntimeError("server-stage recorder requires Linux")
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--cwd", type=Path, required=True)
    parser.add_argument("--snapshot", action="append", type=Path, default=[])
    parser.add_argument("--env", action="append", default=[])
    parser.add_argument("--lock-file", type=Path,
                        help="isolated fixtures only; production stages/collector must share the default lock")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    lock_path = (args.lock_file.expanduser().resolve() if args.lock_file is not None
                 else Path.home() / ".cache/zisk-wrapper/server-stage.lock")
    lock_path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with lock_path.open("a+b") as lock:
        try:
            fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise RuntimeError("another scheduled ZisK stage or collection is active") from error
        return run(args, lock)


if __name__ == "__main__":
    sys.exit(main())
