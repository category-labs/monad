"""Capture complete build sources, dependencies, receipts, and conditional ledger.

Run only after the adapter/source owners confirm their source freeze. This is a
full build-source snapshot, not an overlay on an older measured checkout.
"""
import gzip
import hashlib
import json
import os
import subprocess
import tarfile
from pathlib import Path

root = Path(__file__).resolve().parent
repos = root.parents[4]
hypercat = repos / "hypercat"
wrapper = repos / "monad/zkvm/wrapper"

def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def git_files(directory):
    data = subprocess.check_output(["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"], cwd=directory)
    return [directory / name.decode() for name in data.split(b"\0") if name]

names = set()
# Complete Rust workspace members, including untracked source and native kernels.
allowed = {"hypercat", "hypercat-bench", "shielded", "shielded-demo"}
for file in git_files(hypercat):
    relative = file.relative_to(hypercat)
    if file.is_file() and (relative.parts[0] in allowed or relative.as_posix() in {"Cargo.toml", "Cargo.lock", "LICENSE"}):
        names.add(file.relative_to(repos).as_posix())
# The BLST path dependency lives in an ignored build/backends directory. Include
# its accepted complete source inventory, plus any newly added source files.
for line in (wrapper / "results/profile/hypercat-source-tree.sha256").read_text().splitlines():
    _, name = line.split("  ", 1)
    if name.startswith("hypercat/build/backends/blst/") and (repos / name).is_file():
        names.add(name)
vendor = hypercat / "build/backends/blst"
source_suffixes = {".rs", ".c", ".cc", ".cpp", ".h", ".hpp", ".hxx", ".s", ".asm", ".pl", ".py", ".sh", ".cmake", ".in", ".toml", ".md", ".txt", ".inc", ".def", ".cu", ".cuh", ".json", ".yaml", ".yml", ".cfg"}
for directory, children, files in os.walk(vendor):
    children[:] = [name for name in children if name not in {".git", "target", "CMakeFiles", "__pycache__"}]
    for name in files:
        file = Path(directory) / name
        if file.suffix.lower() in source_suffixes and file.name not in {"CMakeCache.txt", "install_manifest.txt"}:
            names.add(file.relative_to(repos).as_posix())
for file in git_files(repos / "monad"):
    relative = file.relative_to(wrapper) if file.is_relative_to(wrapper) else None
    if relative and file.is_file() and (relative.parts[0] == "adapter" or relative.parts[:2] == ("results", "phase1")):
        names.add(file.relative_to(repos).as_posix())
for pattern in ["SMALL_WRAPPER*.md", "PRIVATE_*.md", "OLD_MASKING_REPAIR.md"]:
    for file in wrapper.glob(pattern):
        names.add(file.relative_to(repos).as_posix())
for file in (wrapper / "results/small-wrapper-masks").glob("*.json"):
    names.add(file.relative_to(repos).as_posix())
for name in ["hypercat/Cargo.lock", "monad/zkvm/wrapper/adapter/Cargo.lock", "monad/zkvm/wrapper/adapter/src/prover_parameters_v2.rs"]:
    assert name in names, name
names = sorted(names)
assert all(not (repos / name).is_symlink() for name in names)
expected = {name: sha(repos / name) for name in names}
archive_path = root / "sources.tar.gz"
with archive_path.open("wb") as raw:
    with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w") as archive:
            for name in names:
                file = repos / name
                info = archive.gettarinfo(file, arcname=name)
                info.uid = info.gid = 0
                info.uname = info.gname = ""
                info.mtime = 0
                info.mode = 0o755 if file.suffix.lower() in {".sh", ".py", ".pl"} else 0o644
                with file.open("rb") as stream:
                    archive.addfile(info, stream)
assert expected == {name: sha(repos / name) for name in names}, "source changed while capturing"
(root / "source-files.sha256").write_text("".join(digest + "  " + name + "\n" for name, digest in expected.items()), newline="\n")
(root / "archive.sha256").write_text(sha(archive_path) + "  incoming/sources.tar.gz\n", newline="\n")
(root / "source-audit.json").write_text(json.dumps({
    "scope": "complete build sources; no dependency on an older checkout overlay",
    "file_count": len(names), "source_bytes": sum((repos / name).stat().st_size for name in names),
    "archive_sha256": sha(archive_path),
    "hypercat_head": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=hypercat, text=True).strip(),
    "monad_head": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repos / "monad", text=True).strip(),
    "dirty_checkouts": True,
    "feature": "small-wrapper-v2",
    "profile": "monad-zisk-small-wrapper-indexed-v2-uniform30",
    "execution_status": "prepared; full run not performed",
    "certification": False,
}, indent=2) + "\n", newline="\n")
print(json.dumps({"files": len(names), "archive_bytes": archive_path.stat().st_size, "sha256": sha(archive_path)}))
