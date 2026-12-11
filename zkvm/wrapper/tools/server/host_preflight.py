#!/usr/bin/env python3
"""Read-only Linux host inventory and advisory planning guards; never runs a proof.

Print JSON to stdout, or use --output for exclusive creation of one report file
in an existing directory. No directories, installs, locks or other state are
created. Exit 0 means the selected planning guards passed, 1 means they did not,
and 2 means a CLI/output error. These guards are not certified prover bounds.
"""

from __future__ import annotations

import argparse
import datetime
import json
import math
import os
from pathlib import Path, PurePosixPath
import platform
import re
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
GIB = 1 << 30
V1_UNLIMITED = 1 << 60  # Linux's PAGE_COUNTER_MAX sentinel is above this.


def parse_meminfo(text):
    result = {}
    for line in text.splitlines():
        key, sep, rest = line.partition(":")
        if not sep or key not in {"MemTotal", "MemAvailable", "SwapTotal", "SwapFree"}:
            continue
        parts = rest.split()
        if len(parts) != 2 or parts[1] != "kB" or not parts[0].isdigit():
            raise ValueError(f"invalid /proc/meminfo field {key}")
        result[key] = int(parts[0]) * 1024
    if not {"MemTotal", "MemAvailable"} <= result.keys():
        raise ValueError("MemTotal and MemAvailable are required")
    return result


def parse_cpu_flags(text):
    # Require AVX2 on every reported processor, including heterogeneous hosts.
    groups = [set(line.partition(":")[2].split()) for line in text.splitlines()
              if line.partition(":")[0].strip() == "flags"]
    return sorted(set.intersection(*groups)) if groups else []


def mount_unescape(text):
    return re.sub(r"\\([0-7]{3})", lambda m: chr(int(m.group(1), 8)), text)


def parse_mountinfo(text):
    mounts = []
    for line in text.splitlines():
        before, sep, after = line.partition(" - ")
        left, right = before.split(), after.split()
        if not sep or len(left) < 6 or len(right) < 3:
            raise ValueError("malformed /proc/self/mountinfo")
        mounts.append({"root": mount_unescape(left[3]),
                       "mount_point": mount_unescape(left[4]),
                       "options": left[5].split(","), "filesystem": right[0],
                       "super_options": right[2].split(",")})
    return mounts


def parse_memberships(text):
    result = []
    for line in text.splitlines():
        parts = line.split(":", 2)
        if len(parts) != 3 or not parts[0].isdigit():
            raise ValueError("malformed /proc/self/cgroup")
        path = PurePosixPath(parts[2])
        if not path.is_absolute() or ".." in path.parts:
            raise ValueError("cgroup membership escapes the visible namespace")
        result.append({"version": 2 if parts[0] == "0" and not parts[1] else 1,
                       "controllers": parts[1].split(","), "path": path})
    return result


def cgroup_memory(membership_text, mountinfo_text, read_text=None):
    """Inspect all visible memory ancestors. Hidden ancestors remain unknown.

    read_text is injectable for fixtures and must raise FileNotFoundError for
    absent controller files. Finite memory.high is reported, not a hard limit.
    """
    read_text = read_text or (lambda p: p.read_text())
    mounts = parse_mountinfo(mountinfo_text)
    records, errors, warnings = [], [], []
    for member in parse_memberships(membership_text):
        version = member["version"]
        if version == 1 and "memory" not in member["controllers"]:
            continue
        candidates = [m for m in mounts if m["filesystem"] == f"cgroup{'2' if version == 2 else ''}"
                      and (version == 2 or "memory" in m["super_options"])]
        mapped = []
        for mount in candidates:
            root = PurePosixPath(mount["root"])
            if not root.is_absolute() or ".." in root.parts:
                continue
            try:
                relative = member["path"].relative_to(root)
            except ValueError:
                # A namespace may expose its root as '/', while mountinfo
                # names the underlying subtree. Inspect it, but fail closed.
                if str(member["path"]) != "/":
                    continue
                relative = PurePosixPath(".")
            mapped.append((len(root.parts), mount, relative))
        if not mapped:
            # An existing hierarchy without a readable mount cannot be assumed
            # unlimited. A host with no memory controller can report no entries.
            errors.append(f"no visible cgroup v{version} memory hierarchy for {member['path']}")
            continue
        _, mount, relative = min(mapped, key=lambda x: x[0])
        boundary = Path(mount["mount_point"])
        leaf = boundary.joinpath(*relative.parts)
        if mount["root"] != "/":
            errors.append(f"hidden ancestors above cgroup mount root {mount['root']}")
        directories = [leaf]
        while directories[-1] != boundary:
            parent = directories[-1].parent
            if parent == directories[-1] or (boundary not in parent.parents and parent != boundary):
                raise ValueError("cgroup path escapes its mount")
            directories.append(parent)
        for directory in directories:
            max_name = "memory.max" if version == 2 else "memory.limit_in_bytes"
            usage_name = "memory.current" if version == 2 else "memory.usage_in_bytes"
            def read_number(name):
                raw = read_text(directory / name).strip()
                if raw == "max" and version == 2:
                    return None
                if not raw.isdigit():
                    raise ValueError(f"invalid {directory / name}")
                value = int(raw)
                return None if version == 1 and name == max_name and value >= V1_UNLIMITED else value
            try:
                maximum = read_number(max_name)
            except FileNotFoundError:
                # v2 root has no memory.max; disabled controllers also have
                # no local limit. Any enabled ancestor is still inspected.
                if version == 1:
                    errors.append(f"missing {directory / max_name}")
                continue
            except (OSError, ValueError) as error:
                errors.append(str(error))
                continue
            try:
                current = read_number(usage_name)
                if current is None:
                    raise ValueError(f"non-numeric {directory / usage_name}")
            except (OSError, ValueError) as error:
                errors.append(str(error))
                current = None
            record = {"version": version, "path": str(directory), "limit_bytes": maximum,
                      "usage_bytes": current,
                      "headroom_bytes": max(0, maximum - current)
                      if maximum is not None and current is not None else None}
            if version == 2:
                try:
                    record["high_bytes"] = read_number("memory.high")
                    if record["high_bytes"] is not None:
                        record["high_headroom_bytes"] = max(0, record["high_bytes"] - current) if current is not None else None
                        warnings.append(f"memory.high can throttle this process at {directory}")
                except FileNotFoundError:
                    pass
                except (OSError, ValueError) as error:
                    errors.append(str(error))
            records.append(record)
    return {"ancestors": records, "errors": errors, "warnings": warnings,
            "scope": "visible mount namespace only; hidden limits are not certified"}


def effective_memory(meminfo, cgroups):
    ceilings = [meminfo["MemTotal"]]
    available = [meminfo["MemAvailable"]]
    for record in cgroups["ancestors"]:
        if record["limit_bytes"] is not None:
            ceilings.append(record["limit_bytes"])
        if record["headroom_bytes"] is not None:
            available.append(record["headroom_bytes"])
    return {"physical_total_bytes": meminfo["MemTotal"],
            "physical_available_bytes": meminfo["MemAvailable"],
            "effective_limit_bytes": min(ceilings),
            "effective_available_bytes": min(available),
            "swap_total_bytes": meminfo.get("SwapTotal"),
            "swap_free_bytes": meminfo.get("SwapFree"), "swap_counted_as_ram": False}


def nearest_existing_directory(path):
    requested = path.expanduser().resolve()
    existing = requested
    while not existing.exists():
        if existing == existing.parent:
            raise ValueError("no existing ancestor for work directory")
        existing = existing.parent
    if not existing.is_dir():
        raise ValueError(f"work path or nearest existing ancestor is a file: {existing}")
    return requested, existing


def disk_inventory(path):
    requested, existing = nearest_existing_directory(path)
    usage = shutil.disk_usage(existing)
    stat = os.statvfs(existing)
    return {"requested_work_directory": str(requested), "checked_directory": str(existing),
            "total_bytes": usage.total, "free_bytes": usage.free,
            "available_inodes": stat.f_favail if stat.f_files else None,
            "currently_writable": os.access(existing, os.W_OK | os.X_OK),
            "scope": "one filesystem observation; quotas, future mounts and extra preserve volumes require separate checks"}


TOOL_COMMANDS = [(name, [name, flag]) for name, flag in [
    ("python3", "--version"), ("git", "--version"), ("bash", "--version"),
    ("gcc", "--version"), ("g++", "--version"), ("make", "--version"),
    ("cmake", "--version"), ("ninja", "--version"), ("node", "--version"),
    ("npm", "--version"), ("nasm", "--version"), ("protoc", "--version"),
    ("pkg-config", "--version"), ("rsync", "--version"), ("tar", "--version"),
    ("zstd", "--version"), ("rustup", "--version"), ("rustc", "--version"),
    ("cargo", "--version"), ("circom", "--version")]]


def tool_versions():
    environment = os.environ.copy()
    environment["RUSTUP_AUTO_INSTALL"] = "0"
    environment["npm_config_update_notifier"] = "false"
    environment["npm_config_logs_max"] = "0"
    results = []
    for name, command in TOOL_COMMANDS:
        executable = shutil.which(name)
        record = {"name": name, "path": executable, "available": executable is not None}
        if executable:
            try:
                result = subprocess.run([executable, *command[1:]], stdin=subprocess.DEVNULL,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                        text=True, errors="replace", timeout=5, env=environment,
                                        check=False)
                record.update(exit_status=result.returncode, output=result.stdout[:4096])
            except (OSError, subprocess.TimeoutExpired) as error:
                record["error"] = str(error)
        results.append(record)
    return results


def guard_failures(cpu, memory, disk, cgroups, minimum_memory, minimum_available, minimum_disk):
    failures = list(cgroups["errors"])
    if cpu["system"] != "Linux" or cpu["architecture"].lower() not in {"x86_64", "amd64"}:
        failures.append("Linux x86_64 is required")
    if not {"avx", "avx2"} <= set(cpu["common_flags"]):
        failures.append("AVX and AVX2 must be exposed on every reported CPU")
    if memory["physical_total_bytes"] < minimum_memory or memory["effective_limit_bytes"] < minimum_memory:
        failures.append("physical or effective cgroup RAM is below the selected planning minimum")
    if memory["effective_available_bytes"] < minimum_available:
        failures.append("physical or ancestor-cgroup headroom is below the selected planning minimum")
    if disk["free_bytes"] < minimum_disk:
        failures.append("free scratch disk is below the selected planning minimum")
    if not disk["currently_writable"]:
        failures.append("nearest existing work directory is not currently writable/searchable")
    return failures


def collect(args):
    cpu = {"system": platform.system(), "architecture": platform.machine(),
           "logical_cpus": os.cpu_count(), "common_flags": []}
    report = {"format": "zisk-server-preflight-v1", "observed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "cpu": cpu, "certified_proof_resource_bound": False,
              "planning_thresholds_gib": {"physical_and_effective_ram": args.minimum_memory_gib,
                                          "available_ram_headroom": args.minimum_available_gib,
                                          "scratch_free": args.minimum_disk_gib},
              "notes": ["128 GB-class dedicated RAM is preferred; the defaults permit a conditional 64 GB-class attempt.",
                        "Known principal upstream prover buffers alone are approximately 32.28 GiB, before other allocations.",
                        "Passing is an advisory capacity screen, not a peak-RSS, runtime, security or proof-validity guarantee.",
                        "AVX-512 is not required by this screen. Recheck the ISA/ABI requirements of each restored executable.",
                        "Disk guidance includes no certified bound on setup intermediates, archives or duplicate preserved copies.",
                        "Tool versions are inventory only; pinned toolchain and development-library acceptance is separate.",
                        "Run in the host cgroup namespace: namespace-external ancestor limits may be invisible even when mount root is '/'.",
                        "Serialize all proofs/benchmarks with one host-wide lock; this inventory acquires no lock."]}
    try:
        if cpu["system"] != "Linux":
            raise ValueError("run this preflight on the intended Linux host")
        cpu["common_flags"] = parse_cpu_flags(Path("/proc/cpuinfo").read_text())
        cpu["affinity_logical_cpus"] = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None
        meminfo = parse_meminfo(Path("/proc/meminfo").read_text())
        cgroups = cgroup_memory(Path("/proc/self/cgroup").read_text(), Path("/proc/self/mountinfo").read_text())
        memory = effective_memory(meminfo, cgroups)
        disk = disk_inventory(args.work_directory)
        report.update(memory=memory, cgroups=cgroups, disk=disk)
        failures = guard_failures(cpu, memory, disk, cgroups, args.minimum_memory_gib * GIB,
                                  args.minimum_available_gib * GIB, args.minimum_disk_gib * GIB)
        report["tools"] = [] if args.skip_tools else tool_versions()
        report["tool_inventory_skipped"] = args.skip_tools
    except (OSError, ValueError) as error:
        failures = [str(error)]
    report["planning_guards_passed"] = not failures
    report["failure_reasons"] = failures
    return report


def positive_gib(value):
    number = float(value)
    if not math.isfinite(number) or number <= 0:
        raise argparse.ArgumentTypeError("must be a finite positive GiB value")
    return number


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-directory", type=Path, required=True)
    parser.add_argument("--minimum-memory-gib", type=positive_gib, default=60)
    parser.add_argument("--minimum-available-gib", type=positive_gib, default=48)
    parser.add_argument("--minimum-disk-gib", type=positive_gib, default=150)
    parser.add_argument("--skip-tools", action="store_true", help="omit read-only version subprocesses")
    parser.add_argument("--output", type=Path, help="exclusive new JSON file; parent must already exist")
    args = parser.parse_args()
    report = collect(args)
    encoded = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    if args.output:
        try:
            descriptor = os.open(args.output, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
            with os.fdopen(descriptor, "wb") as stream:
                stream.write(encoded)
                stream.flush()
                os.fsync(stream.fileno())
        except OSError as error:
            parser.exit(2, f"cannot exclusively write output: {error}\n")
    else:
        sys.stdout.write(encoded.decode())
    return 0 if report["planning_guards_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
