"""Select and authenticate the portable inputs for a fresh server run.

This writes a plan, not an archive, and runs no commands. The full proving key,
raw witness and accepted ZisK proof do not exist in this package. Network access
is required for OS packages and locked Rust/npm dependencies on the server.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import stat
import tarfile

BASE_ARCHIVE = "46558aa2fae5eb9cf161b60f92f6b34c92d142ebaf35e0e0b8f2ee8b26849abe"
BASE_MANIFEST = "5c71e26acaf2cbc2a310996295311e0386464c4045abc2b37b4f5ea8e846bdc7"
V2_ARCHIVE = "06e606b4e3a8cbac0bd1fcda197a7bee5499d1335cf5de6a6c869735104512e1"
V2_MANIFEST = "0c802fc5cd4e5819c024592eca511e347ded9a27c315259508ff3d23a047c136"
V2_OVERLAY = "23dc04881a6d372f85d0cdb52c159b919816b2c8ba1fda874f33e116a72a44a2"
V2_REVIEW = "46e7990670826b1962c64370ea895e2db90f732d0031f68a7b1050a49550f0a8"
ELF_SHA = "5d10ee33b030d2a8f3e2c407ed5fb754577c8f7bfe4e3fa1d4db2440051356a8"
COMPARISON_SHA = "a2bcec8249aa5fb03082c9fcd7c1ccf37e772ef358541d88683c02ed827afe39"
STATEMENT_SHA = "20e7d05860666e470dd375e0736a80c55c706a6e4e1e3c09480a25006f68aac4"
INPUT_SHA = "aaec8503f00acf8340a462dea6084ecc80b462263731f0fab2fb180d5e6228c0"
OUTPUT_SHA = "b8f8032b65a48be55df0cfd6ca414eec32d89c09160a3d675e599badfe596b6b"
REGISTRATION = "monad-zisk-l2-guest-rebuild-20261203-5d10ee33b030"
CHANGED = {
    "monad/zkvm/wrapper/adapter/src/profile.rs":
        "0e267563be160d967204db128195543ae656d462145b47d7d64c74e2808ec25c",
    "monad/zkvm/wrapper/results/phase1/profile.json":
        "6b4665f61b61d1aec88631958104fcacabbefb7e7f8a403b364cda026f9ef075",
}
# Exactly the seven archives consumed by the pinned zisk_sources.sh.
DOWNLOADS = [
    ("zisk-306a9c934ba4947b1d586d69b67120f8b4c41466.tar.gz", 16155448,
     "2c4a119ba19a4369a3b2694ac3dfef1c4d81f8c02b62d2eea228c4fb21aebfe7"),
    ("pil2-proofman-8db05c95d94d40ddb08547afc6b96d36a541a869.tar.gz", 11875872,
     "ebfc939d3c9e19cb5058bbafc20eb39781db86786cfe7202f87c1f40013d2510"),
    ("blst-806515251de5cfb9761ad12eb2f2f151b1ad0277.tar.gz", 615117,
     "e2ef0e73f7c1c37d485c0d137bd249379f9b28d6e201cf83895739cf925f6a97"),
    ("sppark-a0c37757c9320823a0cba5922a7f5401599062e8.tar.gz", 131510,
     "4ed656e2c2ccad576d11e496ead122982edc0de402ad3bcc60eeae11dc301f00"),
    ("pil2-compiler-503862ca92a7493623bca1bc331cdbfb9398e435.tar.gz", 274136,
     "a2f0c53c213ddb20a3f84d0b5e16c403387b95995767c714f934ba1fe7202249"),
    ("cargo_zisk_linux_amd64-v1.3.1-alpha.tar.gz", 293105701,
     "13e590784e79a195db7e85465eef75e0820be7148d12f829e478047542aadef8"),
    ("rust-toolchain-x86_64-unknown-linux-gnu-zisk-4.0.0.tar.gz", 371654211,
     "c4c44b5612dd025f630c2f984ae5f8a862b885c4b14bfc57c980eb8073b8cf62"),
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def canonical(name):
    require(isinstance(name, str) and name and not any(c in name for c in "\\:\0"),
            "invalid package path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and path.as_posix() == name
            and all(p not in ("", ".", "..") for p in name.split("/")),
            "noncanonical package path")
    return name


def metadata(path):
    value = path.lstat()
    require(stat.S_ISREG(value.st_mode) and not path.is_symlink()
            and not (getattr(value, "st_file_attributes", 0) & 0x400),
            f"not an ordinary regular file: {path}")
    return value


def identity(value):
    return value.st_dev, value.st_ino, value.st_size, value.st_mtime_ns, value.st_ctime_ns


def digest(path):
    before = metadata(path)
    with path.open("rb") as stream:
        value = hashlib.file_digest(stream, "sha256").hexdigest()
    require(identity(before) == identity(metadata(path)), f"file changed while hashing: {path}")
    return before.st_size, value


def read_json(path):
    require(metadata(path).st_size <= 16 * 1024 * 1024, f"oversized JSON: {path}")
    return json.loads(path.read_text(encoding="utf-8"))


class Selection:
    def __init__(self):
        self.files = {}
        self.cache = {}

    def checked(self, source, expected=None, size=None):
        source = Path(source).absolute()
        before = metadata(source)
        cached = self.cache.get(source)
        if cached and cached[0] == identity(before):
            length, sha = cached[1:]
        else:
            length, sha = digest(source)
            require(identity(before) == identity(metadata(source)),
                    f"file changed around hashing: {source}")
            self.cache[source] = (identity(before), length, sha)
        require(expected is None or sha == expected, f"fixed digest differs: {source}")
        require(size is None or length == size, f"fixed size differs: {source}")
        return length, sha

    def add(self, source, name, expected=None, size=None, executable=False):
        name = canonical(name)
        require(name != "MANIFEST.json" and name.casefold() not in self.files,
                f"duplicate/reserved package path: {name}")
        length, sha = self.checked(source, expected, size)
        self.files[name.casefold()] = {"source": str(Path(source).absolute()), "path": name,
                                      "bytes": length, "sha256": sha, "executable": executable}

    def tree(self, root, prefix, excluded=()):
        require(root.is_dir() and not root.is_symlink(), f"missing directory: {root}")
        for directory, dirs, names in os.walk(root, followlinks=False):
            dirs[:] = sorted(d for d in dirs if d not in {*excluded, "__pycache__", ".git"})
            for name in dirs:
                path = Path(directory) / name
                require(not path.is_symlink()
                        and not (getattr(path.lstat(), "st_file_attributes", 0) & 0x400),
                        f"redirected directory: {path}")
            for name in sorted(names):
                path = Path(directory) / name
                rel = path.relative_to(root).as_posix()
                require(name != "FAILED.json", f"FAILED marker in selected input: {path}")
                executable = path.suffix in (".sh", ".py") or path.name in {
                    "proofman-setup", "circom", "monad-zisk-proof-fixture",
                    "fixed-generator", "original-writer-probe"}
                self.add(path, prefix + "/" + rel, executable=executable)


def source_bundle(selection, root, archive_sha, manifest_sha):
    require(not (root / "FAILED.json").exists(), "source bundle failed")
    length, _ = selection.checked(root / "sources.tar.gz", archive_sha)
    selection.checked(root / "source-files.json", manifest_sha)
    entries = read_json(root / "source-files.json")
    require(isinstance(entries, list) and entries, "empty source inventory")
    by_name = {}
    for entry in entries:
        name = canonical(entry["path"])
        require(name not in by_name, "duplicate source member")
        by_name[name] = entry
    audit = read_json(root / "source-audit.json")
    require(audit["archive_sha256"] == archive_sha and audit["archive_bytes"] == length
            and audit["source_manifest_sha256"] == manifest_sha
            and audit["source_files"] == len(entries)
            and audit["source_bytes"] == sum(e["bytes"] for e in entries),
            "source audit/inventory mismatch")
    seen = set()
    with tarfile.open(root / "sources.tar.gz", "r:gz") as archive:
        for member in archive:
            name = canonical(member.name)
            require(member.isfile() and name in by_name and name not in seen,
                    "unexpected archive member")
            with archive.extractfile(member) as stream:
                sha = hashlib.file_digest(stream, "sha256").hexdigest()
            require(member.size == by_name[name]["bytes"] and sha == by_name[name]["sha256"],
                    f"source member differs: {name}")
            seen.add(name)
    require(seen == set(by_name), "missing source member")
    return by_name, audit


def generate(args):
    rebuild = args.rebuild_root.resolve(strict=True)
    base = args.recursion_bundle.resolve(strict=True)
    registered = args.registered_recursion.resolve(strict=True)
    server = args.server_tools.resolve(strict=True)
    overlay = rebuild / "wrapper-registration-rebuilt-guest-20261203-v2"
    fixture = rebuild / "phase1/monad-l2-fixture"
    out = args.output.absolute()
    require(not out.exists() and not out.is_symlink(), "output exists; use a new JSON path")
    require(not any((p / ".git").exists() for p in (out, *out.resolve().parents)),
            "private plan output must be outside Git")
    chosen = Selection()
    base_entries, _ = source_bundle(chosen, base, BASE_ARCHIVE, BASE_MANIFEST)
    source_bundle(chosen, overlay / "source-bundle", V2_ARCHIVE, V2_MANIFEST)
    chosen.checked(overlay / "overlay.json", V2_OVERLAY)
    chosen.checked(overlay / "evidence/review-checkpoint.json", V2_REVIEW)
    require(not (registered / "FAILED.json").exists(), "registered recursion preparation failed")
    sealed = read_json(registered / "MANIFEST.json")
    require(sealed.get("format") == "recursion-registration-overlay-v1"
            and sealed.get("status") == "sealed_after_payload_readback"
            and sealed.get("registration_id") == REGISTRATION, "unsealed/wrong registration")
    names = set()
    for entry in sealed["files"]:
        name = canonical(entry["path"])
        require(name not in names, "duplicate registration receipt path")
        names.add(name)
        # The extracted source is omitted from the transfer, but its original
        # preparation receipt is checked here and its bytes are in the archive.
        chosen.checked(registered / name, entry["sha256"], entry["bytes"])
    new_audit = read_json(registered / "source-bundle/source-audit.json")
    require(new_audit.get("format") == "registered-recursion-source-bundle-v1"
            and new_audit.get("parent_archive_sha256") == BASE_ARCHIVE
            and new_audit.get("registration_authority_archive_sha256") == V2_ARCHIVE
            and new_audit.get("registration_authority_manifest_sha256") == V2_OVERLAY
            and new_audit.get("registration_id") == REGISTRATION
            and set(new_audit.get("changed_paths", [])) == set(CHANGED),
            "registered source derivation differs")
    new_entries, _ = source_bundle(chosen, registered / "source-bundle",
                                   new_audit["archive_sha256"], new_audit["source_manifest_sha256"])
    require(base_entries.keys() == new_entries.keys(), "registered source membership changed")
    require({name for name in base_entries if base_entries[name] != new_entries[name]} == set(CHANGED),
            "registered source changes exceed two registration files")
    for name, expected in CHANGED.items():
        require(new_entries[name]["sha256"] == expected, "registration literal differs")

    for filename, size, sha in DOWNLOADS:
        path = rebuild / "downloads" / filename
        chosen.add(path, "downloads/" + filename, sha, size)
        receipt = path.with_name(filename + ".receipt.json")
        record = read_json(receipt)
        require(record.get("sha256") == sha and record.get("bytes") == size,
                "download receipt differs from pinned authority")
        chosen.add(receipt, "downloads/" + receipt.name)
    chosen.tree(base, "baseline-recursion")
    chosen.tree(overlay, "registration-support", excluded=("src",))
    chosen.tree(registered, "registered-recursion", excluded=("src",))
    transferred_registered = {entry["path"].removeprefix("registered-recursion/")
                              for entry in chosen.files.values()
                              if entry["path"].startswith("registered-recursion/")}
    require(transferred_registered == {name for name in names if not name.startswith("src/")}
            | {"MANIFEST.json"}, "registered transfer differs from its sealed non-source inventory")
    chosen.add(fixture / "monad-zkvm-zisk", "fixture/monad-zkvm-zisk", ELF_SHA, 20311520, True)
    for name, size, sha in [
        ("guest-input.bin", 4976, INPUT_SHA), ("expected-statement.bin", 209, STATEMENT_SHA),
        ("native-statement.bin", 209, STATEMENT_SHA), ("expected-output.bin", 256, OUTPUT_SHA),
        ("emulator-output.bin", 256, OUTPUT_SHA),
    ]:
        chosen.add(fixture / name, "fixture/" + name, sha, size)
    chosen.checked(fixture / "native-emulator-receipt.json", COMPARISON_SHA)
    build = read_json(fixture / "monad-zkvm-zisk.build.json")
    require(build.get("elf_sha256") == ELF_SHA and build.get("elf_bytes") == 20311520,
            "guest build receipt does not bind the registered ELF")
    for path in sorted(fixture.iterdir()):
        if path.is_file() and (path.suffix in (".json", ".log") or path.name.endswith(".command.json")):
            chosen.add(path, "fixture/" + path.name)
    chosen.tree(fixture / "guest-attempts/guest-02", "fixture/guest-attempts/guest-02")
    chosen.tree(server, "server")
    chosen.tree(server.parent / "rebuild", "rebuild")
    frontend = read_json(rebuild / "frontend-tools/manifest.json")["binary"]
    chosen.checked(rebuild / "frontend-tools/proofman-setup", frontend["sha256"], frontend["bytes"])
    extractor = read_json(rebuild / "extractor-v2/build.json")["binary"]
    chosen.checked(rebuild / "extractor-v2/bin/monad-zisk-proof-fixture",
                   extractor["sha256"], extractor["bytes"])
    for name, expected in read_json(rebuild / "fixed-generators/build.json")["binaries"].items():
        require(name in ("fixed-generator", "original-writer-probe"), "unknown preserved generator")
        chosen.checked(rebuild / "fixed-generators/bin" / name, expected["sha256"], expected["bytes"])
    chosen.tree(rebuild / "frontend-tools", "preserved-tools/frontend-tools")
    chosen.tree(rebuild / "extractor-v2", "preserved-tools/extractor-v2")
    chosen.tree(rebuild / "fixed-generators", "preserved-tools/fixed-generators", excluded=("output",))

    files = sorted(chosen.files.values(), key=lambda entry: entry["path"])
    result = {
        "format": "zisk-private-transfer-plan-v1",
        "purpose": "Fresh server ZisK setup/proof, then registered Plonky2 recursive wrapper",
        "files": files, "file_count": len(files), "payload_bytes": sum(e["bytes"] for e in files),
        "registration_id": REGISTRATION, "off_machine_backup": False,
        "generated_by_sha256": chosen.checked(Path(__file__).resolve())[1],
        "scope": {
            "network_dependencies_required": True,
            "offline_complete": False,
            "host_rust_for_frontend_extractor": "1.94.1",
            "bridge_rust": "nightly-2026-05-01",
            "native_helper_policy": "Retained Linux binaries require server ISA/runtime checks; rebuild if incompatible. Recorded command paths are provenance, never commands to replay blindly.",
            "excluded": ["partial/suspended proving key and helper redirections", "generated fixed constants and trees", "Cargo/native object caches", "npm cache and 2.23 GB offline cache", "pending raw witness and actual ZisK proof", "extracted registered src/ (same bytes retained in its source archive)"],
            "still_local_guest_rebuild_provenance": [str(rebuild / "checkpoints/monad-initialized-source-20261203"), str(rebuild / "checkpoints/monad-pinned-git-objects-20261203"), str(rebuild / "dma")],
            "remaining_gates": ["Fresh Poseidon2 setup with compressed-final false and registered metadata/key checks", "Exact frontend R1CS export and source validation", "Official fresh program-setup must reproduce the literal rebuilt program key", "Actual ZisK prove/independent verify/extract/negative bindings/raw witness acceptance", "Linux registered bridge build and full application proof/replay"],
            "privacy": "Private transfer: guest input is included. No generated raw prover witness is included.",
            "historical_manifest_scope": "registered-recursion/MANIFEST.json describes its original preparation including src/. The transfer manifest is authoritative for the intentionally smaller transferred file set.",
            "security_certification": False,
        },
    }
    # Recheck selected source identities before publishing a reviewable plan.
    for entry in files:
        chosen.checked(Path(entry["source"]), entry["sha256"], entry["bytes"])
    encoded = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    out.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with out.open("xb") as stream:
        stream.write(encoded)
        stream.flush()
        os.fsync(stream.fileno())
    require(out.read_bytes() == encoded, "plan readback differs")
    return {"output": str(out), "sha256": hashlib.sha256(encoded).hexdigest(),
            "files": len(files), "payload_bytes": result["payload_bytes"], "network_dependencies_required": True}


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild-root", required=True, type=Path)
    parser.add_argument("--recursion-bundle", required=True, type=Path)
    parser.add_argument("--registered-recursion", required=True, type=Path)
    parser.add_argument("--server-tools", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    print(json.dumps(generate(args), indent=2))


if __name__ == "__main__":
    main()
