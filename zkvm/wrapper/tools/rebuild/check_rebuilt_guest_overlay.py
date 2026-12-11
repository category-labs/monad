"""Lightweight registration/receipt negatives; no proof, build or witness validation.

The checker-binding unit tests mock the official setup and profile validators to
isolate the new receipt bindings. Their synthetic files are temporary and are
never promoted to accepted Phase 1 inputs. Separate tests use the real fixed
registration validator and show that absent official evidence fails closed.
"""
from __future__ import annotations

import argparse
import contextlib
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import runpy
import sys
import tempfile
import types
import unittest

sys.dont_write_bytecode = True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--overlay", type=Path, required=True)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    wrapper = args.overlay / "src/monad/zkvm/wrapper"
    helper = wrapper / "tools/rebuild/rebuilt_guest_registration.py"
    spec = importlib.util.spec_from_file_location("registration_under_test", helper)
    reg = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reg)
    profile = wrapper / "results/phase1/profile.json"
    checker = wrapper / "results/small-wrapper-full/check_inputs.py"
    cases = []

    class Checks(unittest.TestCase):
        def setUp(self):
            self.temp = tempfile.TemporaryDirectory(prefix="registration-unit-")
            self.root = Path(self.temp.name)

        def tearDown(self):
            self.temp.cleanup()

        def test_exact_new_registration_accepts_actual_elf(self):
            reg.validate_registration(profile, args.elf)

        def test_old_profile_rejected(self):
            with self.assertRaisesRegex(ValueError, "registration mismatch"):
                reg.validate_registration(args.overlay / "evidence/original-profile.json")

        def test_changed_program_limb_rejected(self):
            changed = json.loads(profile.read_text())
            changed["expected_program_key_decimal"][0] = "0"
            file = self.root / "changed.json"
            file.write_text(json.dumps(changed))
            with self.assertRaisesRegex(ValueError, "expected_program_key_decimal"):
                reg.validate_registration(file)

        def test_wrong_elf_size_rejected(self):
            file = self.root / "wrong.elf"
            file.write_bytes(b"x")
            with self.assertRaisesRegex(ValueError, "exact newly registered guest"):
                reg.validate_registration(profile, file)

        def test_wrong_elf_hash_at_correct_size_rejected(self):
            file = self.root / "wrong.elf"
            with file.open("wb") as stream:
                stream.truncate(reg.ELF_BYTES)
            with self.assertRaisesRegex(ValueError, "exact newly registered guest"):
                reg.validate_registration(profile, file)

        def test_missing_official_setup_rejected(self):
            # Reuse the actual ELF read-only; no accepted receipt is fabricated.
            import os
            inputs = self.root / "inputs"
            inputs.mkdir()
            try:
                os.link(args.elf, inputs / "guest.elf")
            except OSError:
                import shutil
                shutil.copyfile(args.elf, inputs / "guest.elf")
            with self.assertRaises(FileNotFoundError):
                reg.require_official_setup(self.root, profile)

        def checker_receipt_case(self, mutation=None):
            root = self.root / "phase1"
            raw = root / "monad-l2-proof-poseidon2/raw-witness"
            def put(name, data):
                file = root / name
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_bytes(data)
                return file
            files = {
                "raw_witness_sha256": put("monad-l2-proof-poseidon2/raw-witness/raw-witness.bin", b"synthetic unit bytes, not a witness"),
                "generator_report_sha256": put("monad-l2-proof-poseidon2/raw-witness/generator-report.json", b"{}"),
                "verification_receipt_sha256": put("monad-l2-proof-poseidon2/extracted/report.json", b'{"cryptographic_verification":true}'),
                "leaf_flag_map_sha256": put("final-compressed-flag-map/leaf-flag-map.json", b"{}"),
            }
            circuit = put("final-compressed-export/build/vadcop_final_compressed.r1cs", b"synthetic unit bytes, not R1CS")
            statement = put("monad-l2-fixture/expected-statement.bin", bytes(209))
            official_file = put("monad-l2-proof-poseidon2/official-program-setup-crosscheck.json", b"{}")
            test_profile = put("profile.json", json.dumps({"r1cs_sha256": reg.sha(circuit), "leaf_flag_raw_wire": 85}).encode())
            receipt = {key: reg.sha(value) for key, value in files.items()}
            receipt.update({"registration_id": reg.REGISTRATION_ID, "profile_sha256": reg.sha(test_profile),
                "statement_sha256": reg.sha(statement), "flag_value_matches": True, "flag_raw_wire": 85,
                "official_fresh_program_setup_matches": True,
                "official_program_setup_crosscheck_sha256": reg.sha(official_file)})
            if mutation:
                receipt[mutation] = "0" * 64
            (raw / "raw-witness-receipt.json").write_text(json.dumps(receipt))
            mock = types.ModuleType("rebuilt_guest_registration")
            mock.REGISTRATION_ID = reg.REGISTRATION_ID
            mock.require = reg.require
            mock.validate_registration = lambda *args: None
            mock.require_official_setup = lambda *args: {"statement_sha256": reg.sha(statement)}
            sentinel = object()
            prior = sys.modules.get("rebuilt_guest_registration", sentinel)
            previous_argv, previous_path = sys.argv, list(sys.path)
            try:
                sys.modules["rebuilt_guest_registration"] = mock
                sys.argv = [str(checker), str(root), str(test_profile)]
                output = io.StringIO()
                with contextlib.redirect_stdout(output):
                    runpy.run_path(str(checker), run_name="__main__")
                self.assertTrue(json.loads(output.getvalue())["accepted_phase1_inputs"])
            finally:
                sys.argv, sys.path = previous_argv, previous_path
                if prior is sentinel:
                    del sys.modules["rebuilt_guest_registration"]
                else:
                    sys.modules["rebuilt_guest_registration"] = prior

        def test_checker_binding_control_with_mocked_prerequisites(self):
            self.checker_receipt_case()

        def test_checker_stale_profile_receipt_rejected(self):
            with self.assertRaisesRegex(ValueError, "profile differs"):
                self.checker_receipt_case("profile_sha256")

        def test_checker_stale_statement_receipt_rejected(self):
            with self.assertRaisesRegex(ValueError, "statement differs"):
                self.checker_receipt_case("statement_sha256")

        def test_checker_wrong_registration_receipt_rejected(self):
            with self.assertRaisesRegex(ValueError, "registration differs"):
                self.checker_receipt_case("registration_id")

        def test_checker_stale_official_receipt_rejected(self):
            with self.assertRaisesRegex(ValueError, "official setup differs"):
                self.checker_receipt_case("official_program_setup_crosscheck_sha256")

    class Result(unittest.TextTestResult):
        def addSuccess(self, test):
            cases.append({"name": test._testMethodName, "passed": True})
            super().addSuccess(test)

    stream = io.StringIO()
    result = unittest.TextTestRunner(stream=stream, verbosity=2, resultclass=Result).run(unittest.defaultTestLoader.loadTestsFromTestCase(Checks))
    print(stream.getvalue(), end="")
    report = {"format": "rebuilt-registration-source-only-checks-v1", "passed": result.wasSuccessful(),
              "tests_run": result.testsRun, "cases": cases,
              "scope": "Registration and receipt-binding units only. Checker setup/profile prerequisites are mocked in the five binding unit tests. No CLI program setup, source equations, proof or benchmark was executed.",
              "script_sha256": reg.sha(Path(__file__)), "helper_sha256": reg.sha(helper),
              "checker_sha256": reg.sha(checker), "profile_sha256": reg.sha(profile),
              "overlay_manifest_sha256": reg.sha(args.overlay / "overlay.json"),
              "official_program_setup_status": "still pending", "output": stream.getvalue()}
    args.report.parent.mkdir(parents=True, exist_ok=True)
    with args.report.open("x", encoding="utf-8") as output:
        json.dump(report, output, indent=2)
        output.write("\n")
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    sys.exit(main())
