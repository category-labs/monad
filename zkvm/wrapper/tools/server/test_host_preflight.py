"""Stdlib fixture tests only: no host probing, tool launches, proofs or builds."""

import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
SPEC = importlib.util.spec_from_file_location("host_preflight", Path(__file__).with_name("host_preflight.py"))
preflight = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(preflight)
GIB = preflight.GIB


def fake_reader(values):
    def read(path):
        key = path.as_posix()
        if key not in values:
            raise FileNotFoundError(key)
        return str(values[key])
    return read


class PreflightTests(unittest.TestCase):
    def test_meminfo_units_and_required_available(self):
        result = preflight.parse_meminfo("MemTotal: 67108864 kB\nMemAvailable: 50331648 kB\nSwapFree: 999 kB\n")
        self.assertEqual(result["MemTotal"], 64 * GIB)
        self.assertEqual(result["MemAvailable"], 48 * GIB)
        with self.assertRaises(ValueError):
            preflight.parse_meminfo("MemTotal: 64 GB\nMemAvailable: 1 kB\n")
        with self.assertRaises(ValueError):
            preflight.parse_meminfo("MemTotal: 64 kB\n")

    def test_cpu_requires_common_flags(self):
        flags = preflight.parse_cpu_flags("processor: 0\nflags: avx avx2 aes\n\nprocessor: 1\nflags: avx aes\n")
        self.assertEqual(flags, ["aes", "avx"])
        self.assertEqual(preflight.parse_cpu_flags("Features: asimd"), [])

    def test_v2_ancestor_limit_and_ancestor_usage(self):
        values = {"/cg/parent/leaf/memory.max": "max", "/cg/parent/leaf/memory.current": GIB,
                  "/cg/parent/memory.max": 80 * GIB, "/cg/parent/memory.current": 40 * GIB,
                  "/cg/parent/memory.high": 64 * GIB,
                  "/cg/memory.max": 96 * GIB, "/cg/memory.current": 60 * GIB}
        result = preflight.cgroup_memory("0::/parent/leaf\n", "1 0 0:1 / /cg rw - cgroup2 cgroup rw\n", fake_reader(values))
        effective = preflight.effective_memory({"MemTotal": 128 * GIB, "MemAvailable": 90 * GIB, "SwapFree": 99 * GIB}, result)
        self.assertEqual(result["errors"], [])
        self.assertEqual(effective["effective_limit_bytes"], 80 * GIB)
        self.assertEqual(effective["effective_available_bytes"], 36 * GIB)
        self.assertFalse(effective["swap_counted_as_ram"])
        self.assertEqual(len(result["warnings"]), 1)

    def test_v1_sentinel_and_limit_above_current_group(self):
        values = {"/cg/job/memory.limit_in_bytes": 9223372036854771712,
                  "/cg/job/memory.usage_in_bytes": GIB,
                  "/cg/memory.limit_in_bytes": 64 * GIB,
                  "/cg/memory.usage_in_bytes": 20 * GIB}
        result = preflight.cgroup_memory("5:cpu,cpuacct:/job\n7:memory:/job\n",
                    "1 0 0:1 / /cg rw - cgroup cgroup rw,memory\n", fake_reader(values))
        effective = preflight.effective_memory({"MemTotal": 128 * GIB, "MemAvailable": 120 * GIB}, result)
        self.assertEqual(result["errors"], [])
        self.assertEqual(effective["effective_limit_bytes"], 64 * GIB)
        self.assertEqual(effective["effective_available_bytes"], 44 * GIB)

    def test_hidden_namespace_and_missing_mount_fail_closed(self):
        values = {"/cg/memory.max": 64 * GIB, "/cg/memory.current": GIB}
        result = preflight.cgroup_memory("0::/\n", "1 0 0:1 /container /cg rw - cgroup2 cgroup rw\n", fake_reader(values))
        self.assertTrue(any("hidden ancestors" in error for error in result["errors"]))
        result = preflight.cgroup_memory("0::/job\n", "", fake_reader({}))
        self.assertTrue(result["errors"])

    def test_missing_usage_and_invalid_limit_fail_closed(self):
        result = preflight.cgroup_memory("0::/job\n", "1 0 0:1 / /cg rw - cgroup2 cgroup rw\n",
                    fake_reader({"/cg/job/memory.max": 64 * GIB}))
        self.assertTrue(result["errors"])
        result = preflight.cgroup_memory("0::/job\n", "1 0 0:1 / /cg rw - cgroup2 cgroup rw\n",
                    fake_reader({"/cg/job/memory.max": "-1"}))
        self.assertTrue(result["errors"])

    def test_v2_root_without_limit_is_allowed(self):
        result = preflight.cgroup_memory("0::/\n", "1 0 0:1 / /cg rw - cgroup2 cgroup rw\n", fake_reader({}))
        self.assertEqual(result["errors"], [])
        self.assertEqual(result["ancestors"], [])

    def test_mount_escaping_and_no_path_traversal(self):
        mounts = preflight.parse_mountinfo(r"1 0 0:1 / /some\040path rw - cgroup2 cgroup rw")
        self.assertEqual(mounts[0]["mount_point"], "/some path")
        with self.assertRaises(ValueError):
            preflight.parse_memberships("0::/../../elsewhere\n")
        with self.assertRaises(ValueError):
            preflight.parse_mountinfo("not mountinfo")

    def test_new_work_directory_uses_existing_ancestor(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            requested, existing = preflight.nearest_existing_directory(root / "new" / "work")
            self.assertEqual(existing, root)
            self.assertEqual(requested, root / "new" / "work")
            self.assertFalse((root / "new").exists())
            file = root / "file"
            file.write_text("fixture")
            with self.assertRaises(ValueError):
                preflight.nearest_existing_directory(file / "work")

    def test_guards_do_not_count_swap_or_missing_cgroup_usage(self):
        cpu = {"system": "Linux", "architecture": "x86_64", "common_flags": ["avx", "avx2"]}
        memory = {"physical_total_bytes": 64 * GIB, "effective_limit_bytes": 64 * GIB,
                  "effective_available_bytes": 47 * GIB, "swap_free_bytes": 100 * GIB}
        disk = {"free_bytes": 200 * GIB, "currently_writable": True}
        errors = preflight.guard_failures(cpu, memory, disk, {"errors": []}, 60 * GIB, 48 * GIB, 150 * GIB)
        self.assertEqual(len(errors), 1)
        memory["effective_available_bytes"] = 48 * GIB
        self.assertEqual(preflight.guard_failures(cpu, memory, disk, {"errors": []}, 60 * GIB, 48 * GIB, 150 * GIB), [])
        self.assertTrue(preflight.guard_failures(cpu, memory, disk, {"errors": ["unreadable cgroup"]}, 60 * GIB, 48 * GIB, 150 * GIB))

    def test_nonfinite_thresholds_rejected(self):
        import argparse
        for value in ("nan", "inf", "0", "-1"):
            with self.assertRaises(argparse.ArgumentTypeError):
                preflight.positive_gib(value)

    def test_output_is_exclusive_without_probing_host(self):
        report = {"planning_guards_passed": True, "fixture": "no inventory executed"}
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "report.json"
            command = ["host_preflight.py", "--work-directory", directory, "--output", str(output)]
            with patch.object(sys, "argv", command), patch.object(preflight, "collect", return_value=report):
                self.assertEqual(preflight.main(), 0)
                before = output.read_bytes()
                with self.assertRaises(SystemExit) as caught:
                    preflight.main()
                self.assertEqual(caught.exception.code, 2)
                self.assertEqual(output.read_bytes(), before)


if __name__ == "__main__":
    unittest.main()
