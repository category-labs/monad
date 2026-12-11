"""Create a reviewable private registration overlay from the frozen source bundle.

No build or proof is launched. The registered guest changes; the circuit, setup,
wrapper algorithm, security ledger and wire format do not. Official CLI setup
must reproduce this fixed program key before the copied input gate accepts it.
"""
from __future__ import annotations

import argparse
import ast
import difflib
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import tarfile
import sys

sys.dont_write_bytecode = True
from rebuilt_guest_registration import (REGISTRATION_ID, ELF_SHA, ELF_BYTES, ELF_BLAKE3,
    PROGRAM, OLD_PROGRAM, OLD_ELF_SHA, require, sha, read_json, validate_registration)
from wrapper_receipts import outside_git, json_new, copy_verified

BASE_ARCHIVE = "9a62d28a43c50ad892bad01212ec80bed8b79d3204f2bcc4066231898b1c20f7"
BASE_MANIFEST = "0bdc0e98cd9569b5c475067d73dda13bdf4b8d39cee02177481da9c02f131a85"
COMPRESSION = "monad-zisk-small-wrapper-indexed-v2-uniform30"
TOOLS = Path(__file__).resolve().parent
PREFIX = "monad/zkvm/wrapper/"


def replace_once(text, before, after):
    require(text.count(before) == 1, f"expected exactly one frozen patch anchor: {before[:100]}")
    return text.replace(before, after, 1)


def canonical_name(name):
    path = PurePosixPath(name)
    require(name and not any(c in name for c in "\\:\0") and not path.is_absolute()
            and name == path.as_posix() and all(p not in {"", ".", ".."} for p in name.split("/")),
            "noncanonical source archive path")
    return name


def write_text(path, contents):
    path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    path.write_text(contents, encoding="utf-8", newline="\n")


def explicit_checks(text):
    """Keep provenance checks active even when Python optimization is inherited."""
    offsets = [0]
    for line in text.splitlines(keepends=True):
        offsets.append(offsets[-1] + len(line))
    replacements = []
    for node in ast.walk(ast.parse(text)):
        if isinstance(node, ast.Assert):
            condition = ast.get_source_segment(text, node.test)
            message = ast.get_source_segment(text, node.msg) if node.msg else repr("provenance check failed")
            replacements.append((offsets[node.lineno - 1] + node.col_offset,
                                 offsets[node.end_lineno - 1] + node.end_col_offset,
                                 f"require({condition}, {message})"))
    for start, end, replacement in sorted(replacements, reverse=True):
        text = text[:start] + replacement + text[end:]
    require(not any(isinstance(node, ast.Assert) for node in ast.walk(ast.parse(text))), "unconverted assertion")
    return text


def copy_leaf(text):
    text = replace_once(text, f"PROGRAM = {OLD_PROGRAM}", f"PROGRAM = {PROGRAM}")
    text = replace_once(text, "TOOLS = Path(__file__).resolve().parent", "from rebuilt_guest_registration import (REGISTRATION_ID, validate_registration, official_setup_evidence, require_official_setup)\n\nTOOLS = Path(__file__).resolve().parent")
    text = replace_once(text, '    profile = metadata(paths["profile"])', '    profile = metadata(paths["profile"])\n    validate_registration(paths["profile"], paths["elf"])')
    text = text.replace("original registration", "rebuilt guest registration")
    text = replace_once(text, '"format": "registered-zisk-local-leaf-v1", "zisk_revision": revision,', '"format": "registered-zisk-local-leaf-v1", "registration_id": REGISTRATION_ID, "zisk_revision": revision,')
    text = replace_once(text, '["zisk_leaf_local.py", "run_local_stage.py", "wrapper_receipts.py"]', '["zisk_leaf_local.py", "run_local_stage.py", "wrapper_receipts.py", "rebuilt_guest_registration.py"]')
    text = replace_once(text, '"original_elf_bytes_reproduced": sha(paths["elf"]) == profile["elf_sha256"],', '"registered_rebuilt_elf_bytes_match": True, "historical_elf_bytes_reproduced": False,')
    text = replace_once(text, 'cache_inventory=inventory(cache), key_origin="fresh program-setup output, before proof")', 'cache_inventory=inventory(cache), key_origin="fresh program-setup output, before proof",\n                 registration_id=REGISTRATION_ID)\n            json_new(work / "official-program-setup-crosscheck.json", official_setup_evidence(work, inputs["profile"]))')
    text = replace_once(text, '        elif args.stage == "prove":\n', '        elif args.stage == "prove":\n            require_official_setup(work, inputs["profile"])\n')
    return text


def copy_acceptance(text):
    text = replace_once(text, f"PROGRAM = {OLD_PROGRAM}", f"PROGRAM = {PROGRAM}")
    text = replace_once(text, "P = 0xFFFFFFFF00000001", "from rebuilt_guest_registration import (REGISTRATION_ID, OLD_ELF_SHA, validate_registration, require_official_setup)\n\nP = 0xFFFFFFFF00000001")
    text = replace_once(text, '    profile = metadata(args.profile)', '    profile = metadata(args.profile)\n    validate_registration(args.profile, args.elf)\n    leaf = root / "monad-l2-proof-poseidon2"\n    official = require_official_setup(leaf, args.profile)\n    require(official["program_key_json_sha256"] == sha(args.program_key), "program key was not the checked official CLI output")')
    text = replace_once(text, '    require(len(statement) == 209, "statement length differs")', '    require(len(statement) == 209, "statement length differs")\n    require(official["statement_sha256"] == sha(statement_path), "official setup registration describes a different statement")')
    text = replace_once(text, 'receipt = {"format": "monad-zisk-regenerated-raw-acceptance-v1",', 'receipt = {"format": "monad-zisk-regenerated-raw-acceptance-v1",\n               "registration_id": REGISTRATION_ID,\n               "official_program_setup_crosscheck_sha256": sha(leaf / "official-program-setup-crosscheck.json"),\n               "official_fresh_program_setup_matches": True,')
    text = replace_once(text, '"historical_elf_bytes_match": sha(args.elf) == profile.get("elf_sha256"),\n               "original_setup_and_program_keys_match": True,', '"historical_elf_bytes_match": sha(args.elf) == OLD_ELF_SHA,\n               "registered_rebuilt_elf_bytes_match": True,\n               "original_setup_key_matches": True, "new_registered_program_key_matches": True,')
    text = replace_once(text, '"original_keys_match": True, "wrapper_proof_generated": False', '"original_setup_key_matches": True, "new_registered_program_key_matches": True,\n                      "registration_id": REGISTRATION_ID, "wrapper_proof_generated": False')
    text = text.replace("original registered key", "fixed registered key")
    return text


def copy_input_checker(text):
    text = replace_once(text, 'phase1, profile = map(Path, sys.argv[1:])', 'sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/rebuild"))\nfrom rebuilt_guest_registration import REGISTRATION_ID, require, require_official_setup, validate_registration\nphase1, profile = map(Path, sys.argv[1:])\nvalidate_registration(profile, phase1 / "monad-l2-fixture/monad-zkvm-zisk")\nofficial = require_official_setup(phase1 / "monad-l2-proof-poseidon2", profile)')
    text = replace_once(text, 'assert statement.is_file()', 'assert statement.is_file()\nrequire(receipt.get("registration_id") == REGISTRATION_ID, "raw receipt registration differs")\nrequire(receipt.get("profile_sha256") == sha(profile), "raw receipt profile differs")\nrequire(receipt.get("statement_sha256") == sha(statement) == official["statement_sha256"], "raw receipt statement differs")\nrequire(receipt.get("official_fresh_program_setup_matches") is True, "raw receipt lacks official setup acceptance")\nrequire(receipt.get("official_program_setup_crosscheck_sha256") == sha(phase1 / "monad-l2-proof-poseidon2/official-program-setup-crosscheck.json"), "raw receipt official setup differs")')
    return explicit_checks(replace_once(text, '{"accepted_phase1_inputs": True,', '{"accepted_phase1_inputs": True, "registration_id": REGISTRATION_ID, "official_fresh_program_setup_matches": True,'))


def copy_runner(text):
    text = replace_once(text, 'FEATURES = "small-wrapper-v2,profile-internals"', f'REGISTRATION_ID = "{REGISTRATION_ID}"\nFEATURES = "small-wrapper-v2,profile-internals"')
    text = replace_once(text, '        self.audit = read_json(self.bundle / "source-audit.json")', '        self.audit = read_json(self.bundle / "source-audit.json")\n        if self.audit.get("registration_id") != REGISTRATION_ID:\n            raise ValueError("source bundle has a different guest registration")')
    text = replace_once(text, 'configuration = {"format": "repaired-wrapper-local-run-v1", "profile": PROFILE,', 'configuration = {"format": "repaired-wrapper-local-run-v1", "profile": PROFILE,\n                         "registration_id": REGISTRATION_ID,')
    text = replace_once(text, '        if report.get("accepted_phase1_inputs") is not True:', '        if report.get("registration_id") != REGISTRATION_ID or report.get("official_fresh_program_setup_matches") is not True:\n            raise ValueError("inputs lack the fixed rebuilt guest and official program setup")\n        if report.get("accepted_phase1_inputs") is not True:')
    return text


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-bundle", type=Path, required=True)
    parser.add_argument("--derived-key-report", type=Path, required=True)
    parser.add_argument("--fixture-dir", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    base = args.base_bundle.resolve(strict=True)
    output = outside_git(args.output)
    require(not output.exists(), "overlay output already exists; use a fresh private directory")
    require(sha(base / "sources.tar.gz") == BASE_ARCHIVE and sha(base / "source-files.json") == BASE_MANIFEST,
            "base is not the fixed audited wrapper snapshot")
    audit = read_json(base / "source-audit.json")
    require(audit["archive_sha256"] == BASE_ARCHIVE and audit["source_manifest_sha256"] == BASE_MANIFEST
            and audit["profile"] == COMPRESSION, "base source audit differs")
    early = read_json(args.derived_key_report)
    require(early.get("format") == "independent-zisk-program-key-v1"
            and early.get("elf_sha256") == ELF_SHA and early.get("elf_bytes") == ELF_BYTES
            and early.get("elf_blake3") == ELF_BLAKE3 and list(map(int, early["program_key_decimal"])) == PROGRAM
            and early.get("matches_registered_program_key") is False
            and early.get("proof_used") is False and early.get("recursive_setup_used") is False,
            "early independent key derivation differs from this explicit registration")
    fixture = args.fixture_dir.resolve(strict=True)
    elf = fixture / "monad-zkvm-zisk"
    require(sha(elf) == ELF_SHA and elf.stat().st_size == ELF_BYTES, "rebuilt ELF changed")
    comparison = read_json(fixture / "native-emulator-receipt.json")
    require(comparison.get("native_and_emulator_match") is True and comparison.get("compared_bytes") == 256
            and comparison.get("elf_sha256") == ELF_SHA, "native/emulator fixture receipt differs")
    native = (fixture / "expected-output.bin").read_bytes()
    require(len(native) == 256 and native == (fixture / "emulator-output.bin").read_bytes(), "fixture outputs differ")
    require(native[:209] == (fixture / "expected-statement.bin").read_bytes() and native[209:] == bytes(47), "fixture public encoding differs")
    require(comparison["statement_sha256"] == sha(fixture / "expected-statement.bin")
            and comparison["emulator_output_sha256"] == sha(fixture / "emulator-output.bin"), "fixture receipt hash differs")
    entries = read_json(base / "source-files.json")
    expected = {canonical_name(e["path"]): e for e in entries}
    require(len(expected) == len(entries), "duplicate base manifest path")
    output.mkdir(parents=True, mode=0o700)
    source = output / "src"
    original = {}
    with tarfile.open(base / "sources.tar.gz", "r:gz") as archive:
        members = archive.getmembers()
        require(len(members) == len(expected) and {m.name for m in members} == set(expected), "base archive inventory differs")
        for member in members:
            name = canonical_name(member.name)
            require(member.isfile(), "source member must be a regular file")
            data = archive.extractfile(member).read()
            record = expected[name]
            require(len(data) == record["bytes"] and hashlib.sha256(data).hexdigest() == record["sha256"], "base member hash differs")
            path = source / name
            path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
            path.write_bytes(data)
            path.chmod(member.mode)
            original[name] = data
    wrapper = source / PREFIX
    profile_path = wrapper / "results/phase1/profile.json"
    profile = read_json(profile_path)
    copy_verified(profile_path, output / "evidence/original-profile.json")
    profile.update({"registration_id": REGISTRATION_ID,
                    "purpose": "Synthetic L2 fixture rebuilt locally; fixed guest registration for the repaired uniform-30 experimental wrapper.",
                    "elf_sha256": ELF_SHA, "elf_bytes": ELF_BYTES,
                    "expected_program_key_decimal": list(map(str, PROGRAM)),
                    "key_origin": "Fixed new program registration from independent ELF-only derivation; official fresh CLI program-setup equality is required by the input gate before use.",
                    "historical_provenance": {"profile_sha256": sha(output / "evidence/original-profile.json"),
                        "elf_sha256": OLD_ELF_SHA, "elf_bytes": 20315608,
                        "expected_program_key_decimal": list(map(str, OLD_PROGRAM)),
                        "setup_key_tree_manifest_sha256": profile.pop("setup_key_tree_manifest_sha256"),
                        "scope": "References to the historical registration; its build manifest and tree-manifest bytes are unavailable and are not current validation evidence."},
                    "fresh_setup_evidence_policy": "Original setup key and R1CS must match. The separate per-run setup-validation receipt supplies fresh setup provenance; this immutable profile is never rewritten after packaging.",
                    "semantic_scope": "Native and emulator outputs agree for the recorded 256-byte fixture only; no general program equivalence claim."})
    write_text(profile_path, json.dumps(profile, indent=2) + "\n")
    rust = wrapper / "adapter/src/profile.rs"
    rust_text = rust.read_text()
    for old, new in zip(OLD_PROGRAM, PROGRAM):
        rust_text = replace_once(rust_text, f"    {old},", f"    {new},")
    write_text(rust, rust_text)
    additions = {}
    for name in ["zisk_leaf_local.py", "phase1_acceptance.py", "run_local_stage.py",
                 "rebuilt_guest_registration.py", "prepare_rebuilt_guest_overlay.py"]:
        source_file = TOOLS / name
        text = source_file.read_text(encoding="utf-8")
        additions[name] = {"source_sha256": sha(source_file), "source_path": str(source_file)}
        if name == "zisk_leaf_local.py":
            text = copy_leaf(text)
        if name == "phase1_acceptance.py":
            text = copy_acceptance(text)
        write_text(wrapper / "tools/rebuild" / name, text)
    for relative, transform in [("tools/rebuild/run_wrapper.py", copy_runner),
                                ("results/small-wrapper-full/check_inputs.py", copy_input_checker)]:
        file = wrapper / relative
        write_text(file, transform(file.read_text(encoding="utf-8")))
    checker = wrapper / "results/small-wrapper-full/check_run.py"
    text = checker.read_text()
    text = replace_once(text, 'run, verify = map(Path, sys.argv[1:])', 'sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/rebuild"))\nfrom rebuilt_guest_registration import REGISTRATION_ID, require, validate_registration\nrun, verify = map(Path, sys.argv[1:])\nvalidate_registration(verify / "profile.json")')
    text = replace_once(text, 'summary = {"execution_status":"completed",', 'summary = {"execution_status":"completed", "registration_id":REGISTRATION_ID,')
    write_text(checker, explicit_checks(text))
    validate_registration(profile_path, elf)
    changed = []
    diff = []
    final_entries = []
    allowed = {PREFIX + name for name in ["adapter/src/profile.rs", "results/phase1/profile.json",
                "tools/rebuild/run_wrapper.py", "results/small-wrapper-full/check_inputs.py", "results/small-wrapper-full/check_run.py"]}
    allowed.update(PREFIX + "tools/rebuild/" + name for name in additions)
    for path in sorted(source.rglob("*")):
        if not path.is_file():
            continue
        name = path.relative_to(source).as_posix()
        data = path.read_bytes()
        old = original.get(name)
        final_entries.append({"path": name, "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()})
        if data != old:
            require(name in allowed, f"unapproved overlay change: {name}")
            changed.append({"path": name, "old_sha256": hashlib.sha256(old).hexdigest() if old is not None else None,
                            "new_sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)})
            diff.extend(difflib.unified_diff((old or b"").decode().splitlines(True), data.decode().splitlines(True),
                                           fromfile="original/" + name, tofile="rebuilt/" + name))
        if name.endswith(".py") and name in allowed:
            ast.parse(data, filename=name)
    require(set(original) <= {e["path"] for e in final_entries}, "overlay removed a source file")
    require([x["path"] for x in changed if x["path"].endswith(".rs")] == [PREFIX + "adapter/src/profile.rs"], "unexpected Rust changes")
    bundle = output / "source-bundle"
    bundle.mkdir(mode=0o700)
    archive_path = bundle / "sources.tar.gz"
    with archive_path.open("xb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, compresslevel=1, mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode="w") as archive:
                for entry in final_entries:
                    path = source / entry["path"]
                    info = archive.gettarinfo(path, arcname=entry["path"])
                    info.uid = info.gid = 0
                    info.uname = info.gname = ""
                    info.mtime = 0
                    info.mode = 0o700 if path.suffix in {".sh", ".py", ".pl"} else 0o600
                    with path.open("rb") as stream:
                        archive.addfile(info, stream)
    with tarfile.open(archive_path, "r:gz") as archive:
        require(archive.getnames() == [e["path"] for e in final_entries], "overlay archive inventory differs")
        for entry in final_entries:
            require(hashlib.file_digest(archive.extractfile(entry["path"]), "sha256").hexdigest() == entry["sha256"], "overlay archive read-back differs")
    json_new(bundle / "source-files.json", final_entries)
    write_text(bundle / "source-files.sha256", "".join(e["sha256"] + "  " + e["path"] + "\n" for e in final_entries))
    new_audit = dict(audit)
    new_audit.update({"registration_id": REGISTRATION_ID, "source_files": len(final_entries),
        "source_bytes": sum(e["bytes"] for e in final_entries), "archive_sha256": sha(archive_path),
        "archive_bytes": archive_path.stat().st_size, "source_manifest_sha256": sha(bundle / "source-files.json"),
        "parent_archive_sha256": BASE_ARCHIVE, "parent_source_manifest_sha256": BASE_MANIFEST,
        "profile_sha256": sha(profile_path), "registration_policy": "Fixed rebuilt ELF/program; successful official CLI program-setup cross-check required per run.",
        "source_derivation": "Frozen base archive plus recorded explicit registration and orchestration-only overlay; no live Rust snapshot.",
        "all_hypercat_sources_unchanged": True, "only_rust_change": "adapter/src/profile.rs four PROGRAM constants",
        "algorithm_parameters_and_wire_format_unchanged": True})
    json_new(bundle / "source-audit.json", new_audit)
    write_text(output / "registration.diff", "".join(diff))
    for name, file in [("independent-program-key-report.json", args.derived_key_report),
                       ("native-emulator-receipt.json", fixture / "native-emulator-receipt.json"),
                       ("guest-build.json", fixture / "monad-zkvm-zisk.build.json")]:
        copy_verified(file, output / "evidence" / name)
    json_new(output / "overlay.json", {"format": "explicit-rebuilt-guest-registration-overlay-v1",
        "registration_id": REGISTRATION_ID, "compression_profile": COMPRESSION,
        "parent_source_archive_sha256": BASE_ARCHIVE, "source_archive_sha256": sha(archive_path),
        "source_audit_sha256": sha(bundle / "source-audit.json"), "profile_sha256": sha(profile_path),
        "diff_sha256": sha(output / "registration.diff"), "changes": changed, "added_helper_sources": additions,
        "official_program_setup_status_at_creation": "pending; no input acceptance or proof is authorized by this receipt",
        "original_source_bundle_unchanged": True, "build_or_proof_run": False,
        "builder_sha256": sha(Path(__file__)), "read_back_verified": True})
    print(json.dumps({"overlay": str(output), "registration_id": REGISTRATION_ID,
                      "source_bundle": str(bundle), "source_archive_sha256": sha(archive_path),
                      "changed_or_added_files": len(changed), "official_setup": "pending"}, indent=2))


if __name__ == "__main__":
    main()
