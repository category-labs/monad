"""Resume the frozen repaired uniform-30 wrapper on native Windows or WSL.

Default --through prepare only validates and extracts the frozen source bundle.
The root scheduler explicitly selects later stages. This runner never regenerates
Phase 1 inputs, silently falls back to a legacy profile, or overwrites an attempt.
"""

from __future__ import annotations

import argparse
import datetime
import ctypes
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import subprocess
import sys
import tarfile
import time
import uuid
import re
import signal

sys.dont_write_bytecode = True

from wrapper_receipts import (check_inventory, copy_verified, inventory, json_atomic,
                              json_new, outside_git, preserve_tree, resource_observation, sha)

PROFILE = "monad-zisk-small-wrapper-indexed-v2-uniform30"
FEATURES = "small-wrapper-v2,profile-internals"
ORDER = ["prepare", "build", "inputs", "prove", "verify", "preserve"]
GIB = 1024 ** 3


def process_alive(pid):
    if os.name == "nt":
        kernel = ctypes.windll.kernel32
        kernel.OpenProcess.restype = ctypes.c_void_p
        handle = kernel.OpenProcess(0x1000, False, pid)
        if not handle:
            return ctypes.GetLastError() == 5
        try:
            code = ctypes.c_ulong()
            if not kernel.GetExitCodeProcess(ctypes.c_void_p(handle), ctypes.byref(code)):
                return True
            return code.value == 259
        finally:
            kernel.CloseHandle(ctypes.c_void_p(handle))
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False


def windows_process_memory(process):
    if os.name != "nt":
        return {}
    class Counters(ctypes.Structure):
        _fields_ = [("cb", ctypes.c_ulong), ("page_faults", ctypes.c_ulong)] + [
            (name, ctypes.c_size_t) for name in ["peak_working_set", "working_set", "peak_paged_pool",
                "paged_pool", "peak_nonpaged_pool", "nonpaged_pool", "pagefile", "peak_pagefile"]]
    counters = Counters()
    counters.cb = ctypes.sizeof(counters)
    if ctypes.windll.psapi.GetProcessMemoryInfo(ctypes.c_void_p(int(process._handle)),
                                              ctypes.byref(counters), counters.cb):
        return {"peak_working_set_bytes": counters.peak_working_set,
                "peak_process_commit_bytes": counters.peak_pagefile}
    return {"process_memory_query_available": False}


def read_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


class Runner:
    def __init__(self, args):
        self.args = args
        self.work = outside_git(args.work_root)
        self.preserve = outside_git(args.preserve_root)
        self.bundle = outside_git(args.source_bundle).resolve(strict=True)
        self.phase1 = outside_git(args.phase1)
        if self.work == self.preserve or self.work in self.preserve.parents or self.preserve in self.work.parents:
            raise ValueError("work and preservation directories must be distinct, nonnested roots")
        self.work.mkdir(parents=True, exist_ok=True, mode=0o700)
        self.preserve.mkdir(parents=True, exist_ok=True, mode=0o700)
        self.lock_streams = []
        lock_paths = [Path.home() / ".cache/hypercat-benchmark.lock" if os.name == "nt" else Path("/tmp/hypercat-benchmark.lock"),
                      Path.home() / ".cache/zisk-wrapper-phase3/active.lock"]
        for path in lock_paths:
            path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
            stream = path.open("a+b")
            try:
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
            except (BlockingIOError, OSError):
                raise RuntimeError(f"another build/prover/benchmark owns {path}") from None
            self.lock_streams.append(stream)
        self.lock_fds = tuple(stream.fileno() for stream in self.lock_streams)
        self.child_marker = Path.home() / ".cache/zisk-wrapper-phase3/wrapper-child.json"
        if self.child_marker.exists():
            child = read_json(self.child_marker)
            if child.get("status") == "launching" or (child.get("status") == "running" and process_alive(child["pid"])):
                raise RuntimeError(f"a previous child may still be running; inspect {self.child_marker}")
        self.env = os.environ.copy()
        self.env.update({"PATH": str(Path.home() / ".cargo/bin") + os.pathsep + self.env.get("PATH", ""),
                         "CARGO_TARGET_DIR": str(self.work / "target"),
                         "CMAKE_BUILD_PARALLEL_LEVEL": str(args.jobs),
                         "RUSTFLAGS": args.rustflags, "RAYON_NUM_THREADS": "1",
                         "PYTHONDONTWRITEBYTECODE": "1"})
        if args.cargo_home:
            self.env["CARGO_HOME"] = str(args.cargo_home.resolve())
        self.audit = read_json(self.bundle / "source-audit.json")
        if self.audit["profile"] != PROFILE or self.audit["feature"] != "small-wrapper-v2" or self.audit["certification"] is not False:
            raise ValueError("source bundle is not the repaired uniform-30 baseline")
        if sha(self.bundle / "sources.tar.gz") != self.audit["archive_sha256"]:
            raise ValueError("source archive hash mismatch")
        if sha(self.bundle / "source-files.json") != self.audit["source_manifest_sha256"]:
            raise ValueError("source manifest hash mismatch")
        self.entries = read_json(self.bundle / "source-files.json")
        self.src = self.work / "src"
        self.wrapper = self.src / "monad/zkvm/wrapper"
        self.adapter = self.wrapper / "adapter"
        self.checkers = self.wrapper / "results/small-wrapper-full"
        self.profile = self.wrapper / "results/phase1/profile.json"
        configuration = {"format": "repaired-wrapper-local-run-v1", "profile": PROFILE,
                         "source_archive_sha256": self.audit["archive_sha256"],
                         "source_manifest_sha256": self.audit["source_manifest_sha256"],
                         "toolchain": args.toolchain, "features": FEATURES,
                         "phase1": str(self.phase1), "rustflags": args.rustflags,
                         "cpu_list": args.cpu_list, "jobs": args.jobs,
                         "regression_tests": args.regression_tests,
                         "cargo_home": self.env.get("CARGO_HOME"),
                         "runner_sha256": sha(Path(__file__).resolve()),
                         "host_platform": platform.system(),
                         "receipt_helper_sha256": sha(Path(__file__).with_name("wrapper_receipts.py"))}
        self.config_id = hashlib.sha256(json.dumps(configuration, sort_keys=True).encode()).hexdigest()
        config_path = self.work / "run-config.json"
        if config_path.exists():
            if read_json(config_path) != configuration:
                raise ValueError("run configuration changed; use a new work root instead of mixing evidence")
        else:
            json_new(config_path, configuration)
        copy_verified(config_path, self.preserve / "run-config.json")
        self.states = self.work / "state"
        self.states.mkdir(exist_ok=True, mode=0o700)
        (self.work / "attempts").mkdir(exist_ok=True, mode=0o700)

    def command(self, attempt, label, command, cwd=None, timed=False):
        command = [str(value) for value in command]
        if timed and os.name != "nt":
            prefix = ["/usr/bin/time", "-f", "elapsed_seconds=%e\npeak_rss_kib=%M\nexit_status=%x",
                      "-o", str(attempt / (label + ".time"))]
            if self.args.cpu_list:
                prefix += ["taskset", "-c", self.args.cpu_list]
            command = prefix + command
        json_new(attempt / (label + ".command.json"), {"argv": command, "cwd": str(cwd or self.work),
                 "environment": {k: self.env.get(k) for k in ["CARGO_HOME", "CARGO_TARGET_DIR", "RUSTFLAGS", "RAYON_NUM_THREADS", "CMAKE_BUILD_PARALLEL_LEVEL"]}})
        print(f"[{attempt.name}] {label}", flush=True)
        with (attempt / (label + ".json")).open("xb") as stdout, (attempt / (label + ".log")).open("xb") as stderr:
            # Linux descendants inherit the lock descriptors. On Windows the
            # durable child marker prevents a new run from ignoring an orphan.
            json_atomic(self.child_marker, {"status": "launching", "parent_pid": os.getpid(),
                        "command_receipt": str(attempt / (label + ".command.json"))})
            start = time.monotonic()
            kwargs = {"pass_fds": self.lock_fds, "start_new_session": True} if os.name != "nt" else {}
            try:
                process = subprocess.Popen(command, cwd=cwd or self.work, env=self.env, stdout=stdout, stderr=stderr, **kwargs)
            except OSError:
                json_atomic(self.child_marker, {"status": "launch_failed", "parent_pid": os.getpid()})
                raise
            json_atomic(self.child_marker, {"status": "running", "parent_pid": os.getpid(),
                        "pid": process.pid, "command_receipt": str(attempt / (label + ".command.json"))})
            try:
                if timed and os.name == "nt" and self.args.cpu_list:
                    if not ctypes.windll.kernel32.SetProcessAffinityMask(ctypes.c_void_p(int(process._handle)), ctypes.c_size_t(self.args.cpu_mask)):
                        raise ctypes.WinError()
                code = process.wait()
            except BaseException:
                if process.poll() is None:
                    if os.name == "nt":
                        subprocess.run(["taskkill", "/PID", str(process.pid), "/T", "/F"], stdout=stderr, stderr=stderr, check=False)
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
                json_atomic(self.child_marker, {"status": "interrupted", "pid": process.pid, "exit_status": process.returncode})
                raise
            timing = {"elapsed_seconds": time.monotonic() - start, "exit_status": code,
                      **windows_process_memory(process)}
            json_new(attempt / (label + ".process.json"), timing)
            json_atomic(self.child_marker, {"status": "finished", "pid": process.pid, "exit_status": code})
            if code:
                raise subprocess.CalledProcessError(code, command)

    def check_sources(self):
        check_inventory(self.src, self.entries)
        actual = {path.relative_to(self.src).as_posix() for path in self.src.rglob("*") if path.is_file()}
        if actual != {entry["path"] for entry in self.entries}:
            raise ValueError("frozen source tree has added or missing files")

    def extract_sources(self):
        self.src.mkdir(exist_ok=True, mode=0o700)
        expected = {entry["path"]: entry for entry in self.entries}
        with tarfile.open(self.bundle / "sources.tar.gz", "r:gz") as archive:
            if archive.getnames() != list(expected):
                raise ValueError("archive and source manifest inventories differ")
            for member in archive:
                relative = PurePosixPath(member.name)
                if not member.isfile() or relative.is_absolute() or ".." in relative.parts:
                    raise ValueError("source archive contains a nonregular or unsafe member")
                destination = self.src / member.name
                if destination.exists():
                    if sha(destination) != expected[member.name]["sha256"]:
                        raise ValueError("partial extraction contains a changed source file")
                    continue
                destination.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
                temporary = destination.with_name(destination.name + ".partial")
                with archive.extractfile(member) as source, temporary.open("wb") as output:
                    while chunk := source.read(4 * 1024 * 1024):
                        output.write(chunk)
                if sha(temporary) != expected[member.name]["sha256"]:
                    raise ValueError("source extraction checksum mismatch")
                temporary.rename(destination)
        self.check_sources()

    def stage_path(self, name):
        pointer = read_json(self.states / (name + ".json"))
        path = self.work / pointer["attempt"]
        if sha(path / "receipt.json") != pointer["receipt_sha256"]:
            raise ValueError(f"changed {name} completion receipt")
        receipt = read_json(path / "receipt.json")
        if receipt["status"] != "completed" or receipt["configuration_sha256"] != self.config_id:
            raise ValueError("invalid stage completion")
        check_inventory(path, receipt["files"])
        return path

    def finish_stage(self, name, path):
        receipt = read_json(path / "receipt.json")
        check_inventory(path, receipt["files"])
        preserved = preserve_tree(path, self.preserve / "attempts" / path.name)
        copy_receipt = self.preserve / (path.name + ".copy.json")
        if not copy_receipt.exists():
            json_new(copy_receipt, preserved)
        json_atomic(self.states / (name + ".json"), {"attempt": path.relative_to(self.work).as_posix(),
                    "receipt_sha256": sha(path / "receipt.json")})
        copy_verified(self.states / (name + ".json"), self.preserve / "state" / (name + ".json"))
        return path

    def stage(self, name, action):
        pointer = self.states / (name + ".json")
        if pointer.exists():
            path = self.stage_path(name)
            self.finish_stage(name, path)
            print(f"[{name}] verified completed stage; resuming", flush=True)
            return path
        # Recover a completed computation whose Windows copy was interrupted.
        for path in sorted((self.work / "attempts").glob(name + ".*")):
            if (path / "receipt.json").exists():
                receipt = read_json(path / "receipt.json")
                if receipt["status"] == "completed" and receipt["configuration_sha256"] == self.config_id:
                    return self.finish_stage(name, path)
        stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
        path = self.work / "attempts" / f"{name}.{stamp}.{uuid.uuid4().hex[:8]}"
        path.mkdir(mode=0o700)
        start = time.time()
        try:
            action(path)
        except BaseException as error:
            json_new(path / "receipt.json", {"stage": name, "status": "failed",
                     "configuration_sha256": self.config_id, "elapsed_seconds": time.time() - start,
                     "error": str(error), "files": inventory(path)})
            preserve_tree(path, self.preserve / "attempts" / path.name)
            raise
        json_new(path / "receipt.json", {"stage": name, "status": "completed",
                 "configuration_sha256": self.config_id, "elapsed_seconds": time.time() - start,
                 "files": inventory(path)})
        return self.finish_stage(name, path)

    def prepare(self, path):
        self.extract_sources()
        preserved = preserve_tree(self.bundle, self.preserve / "source-bundle")
        json_new(path / "source-preservation.json", preserved)
        json_new(path / "resources.json", resource_observation(self.work, self.preserve))
        json_new(path / "host.json", {"platform": platform.platform(), "cpu_affinity": sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None,
                 "profile": PROFILE, "source_files": len(self.entries), "certification": False})
        self.command(path, "rustc-version", ["rustc", "+" + self.args.toolchain, "-Vv"])

    def build(self, path):
        cargo = ["cargo", "+" + self.args.toolchain]
        flags = ["--release", "--locked", "--no-default-features", "--features", FEATURES, "-j", str(self.args.jobs)]
        self.command(path, "geometry-test", cargo + ["test"] + flags + ["--lib", "pinned_full_geometry_matches_the_repaired_registration", "--", "--test-threads=1", "--nocapture"], cwd=self.adapter)
        # Cargo accepts a zero-match filter. Require evidence that a test ran.
        geometry_log = (path / "geometry-test.json").read_text() + (path / "geometry-test.log").read_text()
        if not re.search(r"test result: ok\. 1 passed;", geometry_log):
            raise ValueError("registered geometry test did not execute exactly one passing test")
        if self.args.regression_tests:
            for label, test in [("whir", "pcs::whir::zk"), ("outer", "ml_plonk::hyper::zk_snark"), ("merkle", "merkle::")]:
                self.command(path, label + "-tests", cargo + ["test", "--release", "--locked", "-p", "hypercat", "--lib", test,
                             "--features", "experimental-native-zk,profile-internals", "-j", str(self.args.jobs), "--", "--test-threads=1"], cwd=self.src / "hypercat")
        self.command(path, "build", cargo + ["build"] + flags + ["--bin", "wrapper"], cwd=self.adapter)
        executable = "wrapper.exe" if os.name == "nt" else "wrapper"
        copy_verified(self.work / "target/release" / executable, path / executable)
        (path / executable).chmod(0o700)
        self.check_sources()

    def inputs(self, path):
        self.command(path, "input-audit", [sys.executable, self.checkers / "check_inputs.py", self.phase1, self.profile])
        report = read_json(path / "input-audit.json")
        if report.get("accepted_phase1_inputs") is not True:
            raise ValueError("Phase 1 provenance audit did not accept inputs")
        raw = self.phase1 / "monad-l2-proof-poseidon2/raw-witness/raw-witness.bin"
        statement = self.phase1 / "monad-l2-fixture/expected-statement.bin"
        if raw.stat().st_size != 336368 * 8 or statement.stat().st_size != 209:
            raise ValueError("registered witness or statement byte count changed")
        json_new(path / "input-sizes.json", {"raw_words": 336368, "raw_bytes": raw.stat().st_size,
                 "statement_bytes": statement.stat().st_size})

    def prove(self, path):
        # Re-audit live inputs; a completed earlier input stage is not permission
        # to prove changed files under its stale receipt.
        self.inputs(path)
        if read_json(path / "input-audit.json") != read_json(self.stage_path("inputs") / "input-audit.json"):
            raise ValueError("Phase 1 inputs changed after their accepted audit")
        observed = resource_observation(self.work, self.preserve)
        observed["planning_thresholds"] = {"minimum_available_commit_or_ram_plus_swap_gib": self.args.minimum_available_gib,
                                          "minimum_host_disk_free_gib": self.args.minimum_host_free_gib,
                                          "certified_peak_upper_bound": False}
        json_new(path / "resources.json", observed)
        memory = observed["memory"]
        available = memory.get("AvailableCommit_bytes", memory.get("MemAvailable_bytes", 0) + memory.get("SwapFree_bytes", 0))
        if available < self.args.minimum_available_gib * GIB:
            raise RuntimeError(f"insufficient observed available commit/RAM+swap: {available / GIB:.2f} GiB; planning threshold {self.args.minimum_available_gib:g} GiB")
        if observed["preservation_filesystem_free_bytes"] < self.args.minimum_host_free_gib * GIB:
            raise RuntimeError("insufficient Windows preservation-volume free space")
        binary = self.stage_path("build") / ("wrapper.exe" if os.name == "nt" else "wrapper")
        self.command(path, "prove-report", [binary, "prove",
                     self.phase1 / "final-compressed-export/build/vadcop_final_compressed.r1cs",
                     self.phase1 / "monad-l2-proof-poseidon2/raw-witness/raw-witness.bin",
                     self.phase1 / "monad-l2-fixture/expected-statement.bin", self.profile, path / "output"], timed=True)
        report = read_json(path / "prove-report.json")
        if report != read_json(path / "output/prove-report.json") or report["ledger"]["profile"] != PROFILE:
            raise ValueError("prover report/profile mismatch")
        self.check_sources()

    def verify(self, path):
        proving = self.stage_path("prove")
        report = read_json(proving / "prove-report.json")
        public = path / "public"
        public.mkdir(mode=0o700)
        for name in ["circuit.r1cs", "profile.json", "manifest.json", "ledger.json", "submission-0.bin", "submission-1.bin", "submission-full-0.bin", "submission-full-1.bin"]:
            copy_verified(proving / "output/public" / name, public / name)
        trust = report["package_sha256"]
        if sha(public / "manifest.json") != trust:
            raise ValueError("prover-bound manifest checksum mismatch")
        binary = self.stage_path("build") / ("wrapper.exe" if os.name == "nt" else "wrapper")
        for label, mode, file in [("verify-and-test-0", "verify-and-test", "submission-0.bin"),
                                  ("verify-1", "verify", "submission-1.bin"),
                                  ("verify-full-0", "verify", "submission-full-0.bin"),
                                  ("verify-full-1", "verify", "submission-full-1.bin")]:
            self.command(public, label, [binary, mode, public, trust, public / file], cwd=public, timed=True)
        self.command(path, "summary", [sys.executable, self.checkers / "check_run.py", proving, public])
        summary = read_json(path / "summary.json")
        if summary["execution_status"] != "completed" or summary["certification"] is not False:
            raise ValueError("full-run checker did not produce a completed conditional result")
        self.check_sources()

    def preserve_result(self, path):
        for name in ORDER[:-1]:
            self.finish_stage(name, self.stage_path(name))
        summary = self.stage_path("verify") / "summary.json"
        copy_verified(summary, path / "summary.json")
        json_new(path / "preservation.json", {"windows_primary": str(self.preserve),
                 "all_completed_stage_files_read_back_verified": True,
                 "source_archive_retained": True, "binary_and_commands_retained": True,
                 "raw_witness_copy_scope": "Phase 1 regeneration preserves its own private bundle; wrapper output never contains raw witness values.",
                 "off_machine_backup": False})

    def run(self):
        operations = {"prepare": self.prepare, "build": self.build, "inputs": self.inputs,
                      "prove": self.prove, "verify": self.verify, "preserve": self.preserve_result}
        for name in ORDER[:ORDER.index(self.args.through) + 1]:
            if name != "prepare":
                self.check_sources()
            self.stage(name, operations[name])
            if name == "prepare":
                self.check_sources()


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["source-bundle", "phase1", "work-root", "preserve-root"]:
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--through", choices=ORDER, default="prepare")
    parser.add_argument("--toolchain", default="1.94.1")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--cpu-list", default=str(min(os.sched_getaffinity(0))) if hasattr(os, "sched_getaffinity") else "0")
    parser.add_argument("--rustflags", default="-C target-cpu=native")
    parser.add_argument("--cargo-home", type=Path)
    parser.add_argument("--regression-tests", action="store_true")
    parser.add_argument("--minimum-available-gib", type=float, default=48)
    parser.add_argument("--minimum-host-free-gib", type=float, default=20)
    args = parser.parse_args()
    if args.jobs < 1 or args.minimum_available_gib <= 0 or args.minimum_host_free_gib <= 0:
        parser.error("jobs and resource thresholds must be positive")
    if args.cpu_list and not re.fullmatch(r"[0-9]+(?:-[0-9]+)?(?:,[0-9]+(?:-[0-9]+)?)*", args.cpu_list):
        parser.error("CPU list must contain comma-separated indices or ranges")
    cpus = set()
    for segment in filter(None, args.cpu_list.split(",")):
        edges = [int(value) for value in segment.split("-")]
        if edges[0] > edges[-1] or (os.name == "nt" and edges[-1] >= 64):
            parser.error("invalid CPU range (Windows runner supports one64-bit processor group)")
        cpus.update(range(edges[0], edges[-1] + 1))
    args.cpu_mask = sum(1 << cpu for cpu in cpus)
    Runner(args).run()


if __name__ == "__main__":
    main()
