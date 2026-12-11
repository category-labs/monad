"""Prepare a strict private rebuilt-guest overlay for the phase-2 bridge sources.

Only adapter/src/profile.rs and results/phase1/profile.json change. The former
must be exactly the reviewed four-program-limb substitution. No build, proof,
setup, remote connection, or application-input acceptance is performed. Use the
separate reviewed v2 leaf/acceptance drivers before a full registered run.
"""
from __future__ import annotations

import argparse
import difflib
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import sys
import tarfile

sys.dont_write_bytecode = True
REBUILD = Path(__file__).resolve().parents[1] / "rebuild"
sys.path.insert(0, str(REBUILD))
import rebuilt_guest_registration as registration
from wrapper_receipts import copy_verified, inventory, json_new, outside_git, sha

BASE_ARCHIVE = "46558aa2fae5eb9cf161b60f92f6b34c92d142ebaf35e0e0b8f2ee8b26849abe"
BASE_MANIFEST = "5c71e26acaf2cbc2a310996295311e0386464c4045abc2b37b4f5ea8e846bdc7"
V2_ARCHIVE = "06e606b4e3a8cbac0bd1fcda197a7bee5499d1335cf5de6a6c869735104512e1"
V2_MANIFEST = "0c802fc5cd4e5819c024592eca511e347ded9a27c315259508ff3d23a047c136"
V2_OVERLAY = "23dc04881a6d372f85d0cdb52c159b919816b2c8ba1fda874f33e116a72a44a2"
V2_REVIEW = "46e7990670826b1962c64370ea895e2db90f732d0031f68a7b1050a49550f0a8"
DERIVED_KEY = "d95b46485c7e11567e5140a6c2cb6d8348c2b6ecdaab272e5aaf85a9f1314240"
NATIVE_COMPARISON = "a2bcec8249aa5fb03082c9fcd7c1ccf37e772ef358541d88683c02ed827afe39"
REGISTRATION_HELPER = "feceeb0a290df663eb3c8f45dce5ac110e8dbeb33c9abd9eda2030203b9aef71"
RUST_PATH = "monad/zkvm/wrapper/adapter/src/profile.rs"
PROFILE_PATH = "monad/zkvm/wrapper/results/phase1/profile.json"
OLD_RUST = "4ee6dfa625af318640a11c3bed4d553f8bf079fde5e9766bd71ef43b19f1939d"
NEW_RUST = "0e267563be160d967204db128195543ae656d462145b47d7d64c74e2808ec25c"
OLD_PROFILE = "4ad3f33da979205473714539cf23108864ca90860a5398f3965863381f4cb823"
NEW_PROFILE = "6b4665f61b61d1aec88631958104fcacabbefb7e7f8a403b364cda026f9ef075"
SELECTED = {RUST_PATH, PROFILE_PATH}
CHUNK = 4 * 1024 * 1024
require = registration.require


def regular(path):
    require(path.is_file() and not path.is_symlink(), f"not a regular file: {path}")
    return path


def pinned(path, expected):
    regular(path)
    require(sha(path) == expected, f"fixed input digest mismatch: {path}")
    return path


def canonical_name(name):
    require(isinstance(name, str) and name and not any(c in name for c in "\\:\0"),
            "invalid archive member path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and name == path.as_posix()
            and all(part not in {"", ".", ".."} for part in name.split("/")),
            "noncanonical archive member path")
    require(path.parts[0] in {"monad", "hypercat", "plonky2"},
            "archive member is outside the sibling repository layout")
    return name


def bundle_inputs(bundle, archive_digest, manifest_digest):
    require(not (bundle / "FAILED.json").exists(), "source bundle has a FAILED marker")
    archive = pinned(bundle / "sources.tar.gz", archive_digest)
    manifest = pinned(bundle / "source-files.json", manifest_digest)
    audit = registration.read_json(regular(bundle / "source-audit.json"))
    entries = registration.read_json(manifest)
    require(isinstance(entries, list) and entries, "empty source inventory")
    names = [canonical_name(entry["path"]) for entry in entries]
    require(len(set(names)) == len(names), "duplicate source inventory member")
    for entry in entries:
        require(type(entry["bytes"]) is int and entry["bytes"] >= 0,
                "invalid source inventory size")
        require(isinstance(entry["sha256"], str) and len(entry["sha256"]) == 64
                and all(c in "0123456789abcdef" for c in entry["sha256"]),
                "invalid source inventory hash")
    require(audit.get("archive_sha256") == archive_digest
            and audit.get("source_manifest_sha256") == manifest_digest
            and audit.get("archive_bytes") == archive.stat().st_size
            and audit.get("source_files") == len(entries)
            and audit.get("source_bytes") == sum(e["bytes"] for e in entries),
            "source audit does not describe its pinned archive and inventory")
    return archive, entries, audit


def inspect_archive(archive_path, entries, destination=None):
    """Check every member while streaming; optionally extract into a fresh tree."""
    selected = {}
    with tarfile.open(archive_path, "r:gz") as archive:
        members = archive.getmembers()
        require([m.name for m in members] == [e["path"] for e in entries],
                "archive member order or inventory differs")
        for member, entry in zip(members, entries):
            name = canonical_name(member.name)
            require(member.isfile() and member.size == entry["bytes"],
                    f"archive member type/size differs: {name}")
            source = archive.extractfile(member)
            require(source is not None, f"unreadable archive member: {name}")
            digest = hashlib.sha256()
            retained = bytearray() if name in SELECTED else None
            output = None
            if destination is not None:
                path = destination / name
                path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
                output = path.open("xb")
            try:
                with source:
                    while block := source.read(CHUNK):
                        digest.update(block)
                        if retained is not None:
                            retained.extend(block)
                        if output is not None:
                            output.write(block)
            finally:
                if output is not None:
                    output.close()
                    path.chmod(member.mode & 0o700)
            require(digest.hexdigest() == entry["sha256"], f"source hash mismatch: {name}")
            if retained is not None:
                selected[name] = bytes(retained)
    require(set(selected) == SELECTED, "registration source files are missing")
    return selected


def exact_rust_substitution(old, reviewed):
    require(hashlib.sha256(old).hexdigest() == OLD_RUST, "unexpected base registration Rust")
    require(hashlib.sha256(reviewed).hexdigest() == NEW_RUST, "unexpected reviewed registration Rust")
    changed = old
    for before, after in zip(registration.OLD_PROGRAM, registration.PROGRAM):
        anchor = f"    {before},".encode()
        require(changed.count(anchor) == 1, "program-limb patch anchor is not unique")
        changed = changed.replace(anchor, f"    {after},".encode(), 1)
    require(changed == reviewed, "reviewed Rust is not exactly the four-limb substitution")
    return changed


def validate_authority(overlay, fixture):
    require(not (overlay / "FAILED.json").exists(), "reviewed overlay has a FAILED marker")
    pinned(Path(registration.__file__), REGISTRATION_HELPER)
    pinned(overlay / "overlay.json", V2_OVERLAY)
    pinned(overlay / "evidence/review-checkpoint.json", V2_REVIEW)
    pinned(overlay / "evidence/native-emulator-receipt.json", NATIVE_COMPARISON)
    key_report = pinned(overlay / "evidence/independent-program-key-report.json", DERIVED_KEY)
    overlay_record = registration.read_json(overlay / "overlay.json")
    review = registration.read_json(overlay / "evidence/review-checkpoint.json")
    require(overlay_record.get("registration_id") == registration.REGISTRATION_ID
            and overlay_record.get("source_archive_sha256") == V2_ARCHIVE
            and overlay_record.get("profile_sha256") == NEW_PROFILE,
            "reviewed overlay registration differs")
    require(review.get("overlay_manifest_sha256") == V2_OVERLAY
            and review.get("source_archive_sha256") == V2_ARCHIVE,
            "review checkpoint describes a different overlay")
    for name, field in [("registration-source-checks.json", "checks_sha256"),
                        ("registration-source-checks-optimized.json", "optimized_checks_sha256")]:
        report = registration.read_json(pinned(overlay / "evidence" / name, review[field]))
        require(report.get("passed") is True, "reviewed registration checks did not pass")
    profile = pinned(overlay / "src" / PROFILE_PATH, NEW_PROFILE)
    pinned(overlay / "src" / RUST_PATH, NEW_RUST)
    elf = regular(fixture / "monad-zkvm-zisk")
    registration.validate_registration(profile, elf)
    early = registration.read_json(key_report)
    require(early.get("format") == "independent-zisk-program-key-v1"
            and early.get("elf_sha256") == registration.ELF_SHA
            and early.get("elf_bytes") == registration.ELF_BYTES
            and early.get("elf_blake3") == registration.ELF_BLAKE3
            and list(map(int, early["program_key_decimal"])) == registration.PROGRAM
            and early.get("matches_registered_program_key") is False
            and early.get("proof_used") is False and early.get("recursive_setup_used") is False,
            "independent program-key provenance differs")
    comparison = registration.read_json(pinned(fixture / "native-emulator-receipt.json", NATIVE_COMPARISON))
    require(comparison == registration.read_json(overlay / "evidence/native-emulator-receipt.json"),
            "fixture comparison differs from the reviewed registration evidence")
    for name, size in [("expected-output.bin", 256), ("emulator-output.bin", 256),
                       ("expected-statement.bin", 209)]:
        require(regular(fixture / name).stat().st_size == size, "fixture byte length differs")
    native = (fixture / "expected-output.bin").read_bytes()
    emulator = (fixture / "emulator-output.bin").read_bytes()
    statement = (fixture / "expected-statement.bin").read_bytes()
    require(len(native) == 256 and native == emulator and len(statement) == 209
            and native[:209] == statement and native[209:] == bytes(47),
            "native/emulator fixture or padded statement differs")
    require(comparison.get("native_and_emulator_match") is True
            and comparison.get("compared_bytes") == 256
            and comparison.get("elf_sha256") == registration.ELF_SHA
            and comparison.get("statement_sha256") == sha(fixture / "expected-statement.bin")
            and comparison.get("emulator_output_sha256") == sha(fixture / "emulator-output.bin"),
            "native/emulator receipt does not bind the supplied fixture")
    return {"elf_sha256": registration.ELF_SHA, "elf_bytes": registration.ELF_BYTES,
            "statement_sha256": comparison["statement_sha256"],
            "independent_program_key_report_sha256": DERIVED_KEY,
            "official_fresh_program_setup": "required separately before application-input acceptance",
            "semantic_scope": "Recorded 256-byte native/emulator equality only; no general guest-equivalence claim."}


def create_archive(source, target, entries):
    with target.open("xb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, compresslevel=1, mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode="w") as archive:
                for entry in entries:
                    path = source / entry["path"]
                    info = archive.gettarinfo(path, arcname=entry["path"])
                    info.uid = info.gid = 0
                    info.uname = info.gname = ""
                    info.mtime = 0
                    info.mode = 0o700 if path.suffix in {".sh", ".py", ".pl"} else 0o600
                    with path.open("rb") as stream:
                        archive.addfile(info, stream)
        raw.flush()
        os.fsync(raw.fileno())
    inspect_archive(target, entries)


def prepare(args):
    base = args.source_bundle.expanduser().resolve(strict=True)
    overlay = args.rebuilt_overlay.expanduser().resolve(strict=True)
    fixture = args.fixture_dir.expanduser().resolve(strict=True)
    output = outside_git(args.output)
    require(not output.exists(), "output already exists; use a new private directory")
    require(not any(output == root or output in root.parents or root in output.parents
                    for root in (base, overlay, fixture)), "output overlaps an input tree")
    base_archive, base_entries, base_audit = bundle_inputs(base, BASE_ARCHIVE, BASE_MANIFEST)
    require(base_audit.get("format") == "synthetic-recursion-source-bundle-v1"
            and base_audit.get("repository_heads") == {
                "monad": "3e01251d5df91144c1a8cd282bc3a53a44ed394a",
                "hypercat": "75cf1cdbf640fc51c8947acfe895887140b14b47",
                "plonky2": "5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f"},
            "phase2 source audit identity differs")
    v2_archive, v2_entries, v2_audit = bundle_inputs(overlay / "source-bundle", V2_ARCHIVE, V2_MANIFEST)
    evidence = validate_authority(overlay, fixture)
    reviewed = inspect_archive(v2_archive, v2_entries)
    for name in SELECTED:
        require(reviewed[name] == (overlay / "src" / name).read_bytes(),
                "reviewed source file differs from its pinned archive")
    require(v2_audit.get("registration_id") == registration.REGISTRATION_ID,
            "v2 source audit has the wrong registration")
    output.mkdir(parents=True, mode=0o700, exist_ok=False)
    try:
        source = output / "src"
        original = inspect_archive(base_archive, base_entries, source)
        require(hashlib.sha256(original[PROFILE_PATH]).hexdigest() == OLD_PROFILE,
                "unexpected base application profile")
        exact_rust_substitution(original[RUST_PATH], reviewed[RUST_PATH])
        patches = []
        for name in sorted(SELECTED):
            (source / name).write_bytes(reviewed[name])
            patches.extend(difflib.unified_diff(original[name].decode().splitlines(True),
                           reviewed[name].decode().splitlines(True),
                           fromfile="phase2/" + name, tofile="rebuilt-registration/" + name))
        registration.validate_registration(source / PROFILE_PATH, fixture / "monad-zkvm-zisk")
        final_entries = sorted(inventory(source), key=lambda entry: entry["path"])
        before = {entry["path"]: entry for entry in base_entries}
        after = {entry["path"]: entry for entry in final_entries}
        require(before.keys() == after.keys(), "source inventory changed beyond registration content")
        changed = [name for name in sorted(before) if before[name] != after[name]]
        require(set(changed) == SELECTED, "source changes exceed the two registration files")
        patch_path = output / "registration.diff"
        with patch_path.open("x", encoding="utf-8", newline="\n") as stream:
            stream.write("".join(patches))
        preserved = output / "evidence"
        copies = []
        def keep(path, name):
            copies.append({"source": str(path), "path": "evidence/" + name,
                           **copy_verified(path, preserved / name)})
        for name in ("sources.tar.gz", "source-files.json", "source-audit.json"):
            keep(base / name, "phase2-source/" + name)
        for name in ("overlay.json", "source-bundle/source-files.json", "source-bundle/source-audit.json",
                     "evidence/review-checkpoint.json", "evidence/independent-program-key-report.json",
                     "evidence/native-emulator-receipt.json", "evidence/registration-source-checks.json",
                     "evidence/registration-source-checks-optimized.json"):
            keep(overlay / name, "reviewed-v2/" + name)
        for name in ("native-emulator-receipt.json", "expected-output.bin", "emulator-output.bin",
                     "expected-statement.bin"):
            keep(fixture / name, "fixture/" + name)
        for path in (Path(__file__).resolve(), Path(registration.__file__), REBUILD / "wrapper_receipts.py"):
            keep(path, "tools/" + path.name)
        bundle = output / "source-bundle"
        bundle.mkdir(mode=0o700)
        json_new(bundle / "source-files.json", final_entries)
        with (bundle / "source-files.sha256").open("x", encoding="utf-8", newline="\n") as stream:
            stream.writelines(e["sha256"] + "  " + e["path"] + "\n" for e in final_entries)
        archive_path = bundle / "sources.tar.gz"
        create_archive(source, archive_path, final_entries)
        require(sorted(inventory(source), key=lambda e: e["path"]) == final_entries,
                "source changed during archive capture")
        pinned(base_archive, BASE_ARCHIVE)
        pinned(v2_archive, V2_ARCHIVE)
        validate_authority(overlay, fixture)
        audit = {"format": "registered-recursion-source-bundle-v1",
                 "registration_id": registration.REGISTRATION_ID,
                 "parent_archive_sha256": BASE_ARCHIVE, "parent_source_manifest_sha256": BASE_MANIFEST,
                 "registration_authority_archive_sha256": V2_ARCHIVE,
                 "registration_authority_manifest_sha256": V2_OVERLAY,
                 "archive_sha256": sha(archive_path), "archive_bytes": archive_path.stat().st_size,
                 "source_manifest_sha256": sha(bundle / "source-files.json"),
                 "source_files": len(final_entries), "source_bytes": sum(e["bytes"] for e in final_entries),
                 "repository_heads": base_audit["repository_heads"],
                 "repository_heads_scope": "Inherited snapshot metadata; source-byte inventories bind dirty contents.",
                 "layout": "sibling monad/, hypercat/, plonky2/ paths retained",
                 "profile_sha256": NEW_PROFILE, "registration_rust_sha256": NEW_RUST,
                 "changed_paths": changed, "diff_sha256": sha(patch_path),
                 "all_archive_members_read_back_verified": True,
                 "source_inventory_and_content_rechecked": True,
                 "registered_input_acceptance_performed": False,
                 "builds_tests_proofs_or_remote_connections_run": False,
                 "security_certification": False, "off_machine_backup": False,
                 "registry_dependencies_vendored": False,
                 "official_program_setup_policy": evidence["official_fresh_program_setup"],
                 "historical_helpers": "Unchanged phase2 snapshot helpers can retain historical pins. Invoke the separately preserved reviewed v2 leaf/acceptance tools.",
                 "test_scope": "No unrelated tests patched; bridge compiler and adapter registration tests derive program words from the paired profile.json."}
        json_new(bundle / "source-audit.json", audit)
        json_new(output / "copy-receipts.json", copies)
        json_new(output / "registration-evidence.json", evidence)
        payload = inventory(output)
        for entry in payload:
            path = output / entry["path"]
            require(path.stat().st_size == entry["bytes"] and sha(path) == entry["sha256"],
                    "final payload readback mismatch")
        json_new(output / "MANIFEST.json", {"format": "recursion-registration-overlay-v1",
                 "status": "sealed_after_payload_readback", "files": payload,
                 "registration_id": registration.REGISTRATION_ID, "failed_marker_overrides_seal": True,
                 "builds_tests_proofs_or_remote_connections_run": False})
        return {"output": str(output), "source_archive_sha256": audit["archive_sha256"],
                "source_manifest_sha256": audit["source_manifest_sha256"],
                "manifest_sha256": sha(output / "MANIFEST.json"), "changed_paths": changed}
    except BaseException as error:
        json_new(output / "FAILED.json", {"error": str(error), "overrides_all_success_receipts": True})
        raise


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-bundle", type=Path, required=True)
    parser.add_argument("--rebuilt-overlay", type=Path, required=True)
    parser.add_argument("--fixture-dir", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    print(json.dumps(prepare(parser.parse_args()), indent=2))


if __name__ == "__main__":
    main()
