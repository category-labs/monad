"""Observe a fresh run_local_stage Linux session without controlling its processes.

Start before the stage creates process.json. Samples are observations, not a
physical-memory upper bound: summed RSS double-counts shared resident pages, and
allocations between samples are missed. Descendants that leave the session are
outside the scope. GNU time's retained MaxRSS is a complementary measurement.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import signal
import sys
import time


class MonitorStop(Exception):
    def __init__(self, status, detail):
        super().__init__(detail)
        self.status = status


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def digest(path):
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def write_new(path, data):
    with path.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    if hashlib.sha256(path.read_bytes()).digest() != hashlib.sha256(data).digest():
        raise OSError(f"write/readback mismatch: {path}")


def json_new(path, value):
    write_new(path, (json.dumps(value, indent=2, sort_keys=True) + "\n").encode())


def private_destination(path):
    resolved = path.expanduser().resolve()
    for ancestor in (resolved, *resolved.parents):
        if (ancestor / ".git").exists():
            raise ValueError(f"monitor output must be outside Git: {ancestor}")
    resolved.mkdir(parents=True, exist_ok=False, mode=0o700)
    return resolved


def read_small(path, limit):
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
    if len(data) > limit:
        raise ValueError(f"oversized metadata: {path}")
    return data


def proc_stat(pid):
    # comm may contain spaces or parentheses. Fields after its final ')' start
    # at field 3; starttime is field 22, measured in clock ticks since boot.
    raw = Path(f"/proc/{pid}/stat").read_bytes()
    end = raw.rfind(b")")
    fields = raw[end + 2:].split()
    if end < 0 or len(fields) < 20 or int(raw.split(b" ", 1)[0]) != pid:
        raise ValueError(f"malformed /proc/{pid}/stat")
    return {"pid": pid, "state": fields[0].decode("ascii"),
            "parent_pid": int(fields[1]), "process_group": int(fields[2]),
            "session": int(fields[3]), "starttime_ticks": int(fields[19])}


def memory_fields(path, wanted):
    values = {}
    for line in path.read_bytes().splitlines():
        key, sep, rest = line.partition(b":")
        if sep and key.decode("ascii", errors="replace") in wanted:
            parts = rest.split()
            if len(parts) != 2 or parts[1] != b"kB":
                raise ValueError(f"unexpected memory unit in {path}: {line!r}")
            values[key.decode()] = int(parts[0]) * 1024
    return values


def leader_check(target):
    try:
        current = proc_stat(target["pid"])
    except (FileNotFoundError, ProcessLookupError):
        return False
    if current["starttime_ticks"] != target["starttime_ticks"]:
        raise MonitorStop("pid_reused", "leader PID now has a different /proc starttime")
    if (current["session"], current["process_group"]) != (target["session"], target["process_group"]):
        raise MonitorStop("target_identity_changed", "leader session/process group changed")
    return True


def wait_target(pid_file, timeout, monitor_start_ticks, output):
    deadline = time.monotonic() + timeout
    last_partial = None
    while time.monotonic() < deadline:
        try:
            data = read_small(pid_file, 65536)
            value = json.loads(data)
        except FileNotFoundError:
            time.sleep(0.1)
            continue
        except (json.JSONDecodeError, UnicodeDecodeError) as error:
            # run_local_stage writes this tiny file directly, so an initial
            # read can see an incomplete JSON record.
            last_partial = str(error)
            time.sleep(0.1)
            continue
        if not isinstance(value, dict) or any(
            type(value.get(key)) is not int or value[key] <= 1 for key in ("pid", "parent_pid")
        ):
            raise MonitorStop("invalid_pid_file", "expected positive integer pid and parent_pid")
        write_new(output / "process.json", data)
        try:
            target = proc_stat(value["pid"])
        except (FileNotFoundError, ProcessLookupError):
            raise MonitorStop("target_not_observed", "leader exited before its identity could be bound")
        if target["starttime_ticks"] < monitor_start_ticks - 1:
            raise MonitorStop("stale_target", "leader predates monitor startup; start the monitor first")
        if target["parent_pid"] != value["parent_pid"]:
            raise MonitorStop("target_identity_mismatch", "leader parent differs from process.json")
        if target["session"] != target["pid"] or target["process_group"] != target["pid"]:
            raise MonitorStop("target_identity_mismatch", "expected a fresh session/process-group leader")
        if target["session"] == os.getsid(0):
            raise MonitorStop("target_identity_mismatch", "monitor must run outside target session")
        target["bound_utc"] = utc()
        json_new(output / "target.json", target)
        command_file = pid_file.with_name("command.json")
        if command_file.is_file():
            write_new(output / "target-command.json", read_small(command_file, 4 * 1024 * 1024))
        return target
    suffix = f"; last partial JSON error: {last_partial}" if last_partial else ""
    raise MonitorStop("wait_timeout", f"process.json not ready within {timeout} seconds{suffix}")


def sample_session(target, started):
    leader_present = leader_check(target)
    members = []
    seen = 0
    races = 0
    errors = []
    with os.scandir("/proc") as entries:
        for entry in entries:
            if not entry.name.isdigit():
                continue
            pid = int(entry.name)
            try:
                before = proc_stat(pid)
                if before["session"] != target["session"]:
                    continue
                seen += 1
                memory = memory_fields(Path(entry.path) / "status", {"VmRSS", "VmSwap"})
                after = proc_stat(pid)
                if (before["starttime_ticks"], before["session"]) != (
                    after["starttime_ticks"], after["session"]
                ):
                    races += 1
                    continue
                if not {"VmRSS", "VmSwap"} <= memory.keys() and after["state"] not in ("Z", "X"):
                    errors.append({"pid": pid, "error": "missing VmRSS/VmSwap on live member"})
                    continue
                members.append({**after, "rss_bytes": memory.get("VmRSS", 0),
                                "swap_bytes": memory.get("VmSwap", 0)})
            except (FileNotFoundError, ProcessLookupError):
                races += 1
            except (OSError, ValueError) as error:
                # Unknown membership must prevent a false claim that the
                # session ended. Preserve the diagnostic instead of guessing.
                errors.append({"pid": pid, "error": str(error)})
    leader_check(target)
    system = memory_fields(Path("/proc/meminfo"), {"MemAvailable", "SwapFree"})
    if set(system) != {"MemAvailable", "SwapFree"}:
        raise ValueError("missing MemAvailable/SwapFree")
    rss = sum(member["rss_bytes"] for member in members)
    swap = sum(member["swap_bytes"] for member in members)
    return {"utc": utc(), "elapsed_seconds": time.monotonic() - started,
            "leader_present": leader_present, "session_members_seen": seen,
            "members": sorted(members, key=lambda member: member["pid"]),
            "sum_rss_bytes": rss, "sum_swap_bytes": swap, "sum_rss_plus_swap_bytes": rss + swap,
            "mem_available_bytes": system["MemAvailable"], "swap_free_bytes": system["SwapFree"],
            "proc_read_races": races, "proc_read_errors": errors,
            "empty_session_observed": seen == 0 and not errors and races == 0}


def monitor(args, output, start_ticks, pid_file_present_at_start):
    target = None
    count = 0
    incomplete = 0
    peak_keys = ("sum_rss_bytes", "sum_swap_bytes", "sum_rss_plus_swap_bytes")
    peaks = {key: None for key in peak_keys}
    minimums = {key: None for key in ("mem_available_bytes", "swap_free_bytes")}
    started = time.monotonic()
    status, detail = "error", "monitor did not finish"
    try:
        if pid_file_present_at_start:
            raise MonitorStop("pid_file_already_exists", "process.json existed at startup; use a fresh stage")
        target = wait_target(args.pid_file, args.wait_seconds, start_ticks, output)
        sampling_started = time.monotonic()
        empty = 0
        with (output / "samples.jsonl").open("x", encoding="utf-8", newline="\n") as stream:
            while True:
                iteration = time.monotonic()
                if args.max_seconds and iteration - sampling_started >= args.max_seconds:
                    raise MonitorStop("sampling_timeout", "sampling deadline reached while session still unconfirmed")
                sample = sample_session(target, started)
                count += 1
                sample["sample_index"] = count
                stream.write(json.dumps(sample, separators=(",", ":")) + "\n")
                stream.flush()
                incomplete += bool(sample["proc_read_errors"])
                for key in peak_keys:
                    if peaks[key] is None or sample[key] > peaks[key]["bytes"]:
                        peaks[key] = {"bytes": sample[key], "sample_index": count, "utc": sample["utc"]}
                for key in minimums:
                    if minimums[key] is None or sample[key] < minimums[key]["bytes"]:
                        minimums[key] = {"bytes": sample[key], "sample_index": count, "utc": sample["utc"]}
                empty = empty + 1 if sample["empty_session_observed"] else 0
                if empty >= 2:
                    stream.flush()
                    os.fsync(stream.fileno())
                    status, detail = "completed", "target session absent in two consecutive /proc scans"
                    break
                time.sleep(max(0, args.interval_seconds - (time.monotonic() - iteration)))
    except MonitorStop as error:
        status, detail = error.status, str(error)
    except Exception as error:
        status, detail = "error", f"{type(error).__name__}: {error}"
    # Do not lose a terminal-state receipt to a signal arriving while it is
    # being preserved. This changes only the observer's handlers.
    for sig in (signal.SIGINT, signal.SIGTERM):
        signal.signal(sig, signal.SIG_IGN)
    summary = {"format": "linux-session-memory-summary-v1", "status": status, "detail": detail,
               "completed_utc": utc(), "elapsed_seconds": time.monotonic() - started,
               "sample_count": count, "samples_with_read_errors": incomplete,
               "target": target, "observed_peaks": peaks, "observed_minimums": minimums,
               "scope": "All observed processes with the original session ID; child process groups included. "
                        "Processes that leave the session are excluded. Process fields are not an atomic snapshot.",
               "measurement_limits": "Individual sampled counters miss between-sample peaks. Aggregate "
                        "observations are not synchronized, so their maxima are not rigorous bounds on a "
                        "simultaneous total or physical peak. Shared RSS can be counted more than once; "
                        "short-lived processes/allocations and reads racing exit can be missed. System "
                        "memory includes unrelated workloads. Keep GNU time MaxRSS as complementary evidence.",
               "target_signalled_or_modified": False, "off_machine_backup": False}
    json_new(output / "summary.json", summary)
    return status


def finalize(output):
    files = {}
    for path in sorted(output.iterdir()):
        if path.is_file():
            files[path.name] = {"bytes": path.stat().st_size, "sha256": digest(path)}
    # Reopen and independently read each retained payload, including the sample
    # log, after all writers have closed. The manifest cannot include itself.
    for name, entry in files.items():
        path = output / name
        if path.stat().st_size != entry["bytes"] or digest(path) != entry["sha256"]:
            raise OSError(f"final readback mismatch: {path}")
    json_new(output / "manifest.json", {"format": "linux-memory-monitor-manifest-v1",
             "readback_verified": True, "files": files})
    return digest(output / "manifest.json")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pid-file", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--wait-seconds", type=float, default=600)
    parser.add_argument("--interval-seconds", type=float, default=2)
    parser.add_argument("--max-seconds", type=float, default=86400,
                        help="sampling deadline; zero disables it, without changing bounded PID-file wait")
    args = parser.parse_args()
    if sys.platform != "linux":
        parser.error("this observer requires Linux /proc")
    if not all(math.isfinite(x) for x in (args.wait_seconds, args.interval_seconds, args.max_seconds)):
        parser.error("durations must be finite")
    if args.wait_seconds <= 0 or args.interval_seconds < 0.1 or args.max_seconds < 0:
        parser.error("require positive wait, interval >= 0.1 seconds, and nonnegative sampling deadline")
    os.umask(0o077)
    start_ticks = int(time.clock_gettime(time.CLOCK_BOOTTIME) * os.sysconf("SC_CLK_TCK"))
    args.pid_file = args.pid_file.expanduser().resolve()
    pid_file_present_at_start = args.pid_file.exists()
    output = private_destination(args.out)
    source = Path(__file__).resolve(strict=True)
    write_new(output / "monitor_linux_resources.py", source.read_bytes())
    metadata = {"format": "linux-session-memory-monitor-v1", "argv": [sys.executable, *sys.argv],
                "pid_file": str(args.pid_file), "out": str(output), "script_source": str(source),
                "script_sha256": digest(source), "started_utc": utc(), "platform": platform.platform(),
                "boot_id": Path("/proc/sys/kernel/random/boot_id").read_text().strip(),
                "monitor_pid": os.getpid(), "monitor_session": os.getsid(0),
                "monitor_starttime_ticks": start_ticks, "clock_ticks_per_second": os.sysconf("SC_CLK_TCK"),
                "pid_file_present_at_start": pid_file_present_at_start,
                "wait_seconds": args.wait_seconds, "interval_seconds": args.interval_seconds,
                "max_seconds": args.max_seconds}
    json_new(output / "metadata.json", metadata)

    def interrupted(signum, _frame):
        for sig in (signal.SIGINT, signal.SIGTERM):
            signal.signal(sig, signal.SIG_IGN)
        raise MonitorStop("interrupted", f"monitor received signal {signum}; target left untouched")

    previous = {sig: signal.signal(sig, interrupted) for sig in (signal.SIGINT, signal.SIGTERM)}
    if not pid_file_present_at_start:
        print(json.dumps({"ready": True, "output": str(output)}), flush=True)
    status = monitor(args, output, start_ticks, pid_file_present_at_start)
    # Preserve a first interruption's receipt even if the caller repeats it.
    for sig in previous:
        signal.signal(sig, signal.SIG_IGN)
    manifest_sha = finalize(output)
    print(json.dumps({"status": status, "output": str(output), "manifest_sha256": manifest_sha}), flush=True)
    return 0 if status == "completed" else 2


if __name__ == "__main__":
    sys.exit(main())
