#!/usr/bin/env python3
"""Prepare, resolve and build the independent early program-key helper."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
import tomllib

PIN = "306a9c934ba4947b1d586d69b67120f8b4c41466"
SDK_SOURCE = f"git+https://github.com/0xPolygonHermez/zisk.git?rev={PIN}#{PIN}"
NAME = "monad-zisk-program-key"


def require(value, reason):
    if not value:
        raise ValueError(reason)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def new(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())


def save(path, data):
    new(path, (json.dumps(data, sort_keys=True, indent=2) + "\n").encode())


def files(root):
    return {p.relative_to(root).as_posix(): sha(p) for p in sorted(root.rglob("*")) if p.is_file() and p.name != "Cargo.lock"}


def key(package):
    return package["name"], package["version"], package.get("source")


def lock_blocks(path, workspace=False):
    blocks = re.split(r"(?m)^\[\[package\]\]\s*\n", path.read_text(encoding="utf-8"))[1:]
    result = {}
    for body in blocks:
        package = tomllib.loads("[[package]]\n" + body)["package"][0]
        if workspace and package.get("source") is None:
            package["source"] = SDK_SOURCE
            body = re.sub(r'(?m)^(version = "[^"]+"\n)', r'\1source = "' + SDK_SOURCE + '"\n', body, count=1)
        if package["name"] not in [NAME, "monad-zisk-proof-fixture"]:
            result[key(package)] = (package, "[[package]]\n" + body)
    return result


def prepare(args):
    require(not args.work.exists(), "prepare needs a fresh private directory")
    args.work.mkdir(parents=True, mode=0o700)
    guards = json.loads((args.source / "source_guards.json").read_text())
    require(guards["zisk_revision"] == PIN, "SDK guard pin changed")
    for local, (upstream, expected) in guards["copied_sources"].items():
        require(sha(args.source / local) == expected and sha(args.zisk / upstream) == expected,
                f"original CustomRom/error/constants source changed: {local}")
    for path in sorted(args.source.rglob("*")):
        if path.is_file():
            require("target" not in path.relative_to(args.source).parts, "do not snapshot build output")
            new(args.work / "source" / path.relative_to(args.source), path.read_bytes())
    # Prefer the accepted extractor's versions. Add the missing transpiler
    # packages from the complete pinned ZisK lock; no new version selection is
    # accepted unless it already appears in one of these two source locks.
    upstream = lock_blocks(args.zisk / "Cargo.lock", workspace=True)
    accepted = lock_blocks(args.extractor_lock)
    merged = {**upstream, **accepted}
    manifest = tomllib.loads((args.work / "source/Cargo.toml").read_text())
    dependencies = sorted(manifest["dependencies"])
    root = "[[package]]\nname = \"" + NAME + "\"\nversion = \"0.1.0\"\ndependencies = [\n"
    for name in dependencies:
        versions = sorted({p[1] for p in accepted if p[0] == name})
        if len(versions) > 1:
            spec = manifest["dependencies"][name]
            version_spec = spec if isinstance(spec, str) else spec.get("version", "")
            candidates = [v for v in versions if v.startswith(version_spec.lstrip("=") + ".") or v == version_spec.lstrip("=")]
            require(len(candidates) == 1, f"ambiguous root lock dependency {name}: {versions}")
            name += " " + candidates[0]
        root += f" \"{name}\",\n"
    root += "]\n"
    seed = "# Seeded from two accepted locks; resolver changes are audited.\nversion = 4\n\n"
    seed += "\n".join(block for _, block in merged.values()) + "\n" + root
    new(args.work / "source/Cargo.lock", seed.encode())
    new(args.work / "lock-seed.toml", seed.encode())
    new(args.work / "extractor-original.lock", args.extractor_lock.read_bytes())
    new(args.work / "zisk-original.lock", (args.zisk / "Cargo.lock").read_bytes())
    save(args.work / "allowed-packages.json", [p for p, _ in merged.values()])
    helpers = {}
    for name in ["program_key_build.py", "program_key_build.sh", "zisk_build_limits.sh", "zisk_environment.sh", "zisk_bounded_make.py"]:
        path = Path(__file__).with_name(name)
        new(args.work / "launch-sources" / name, path.read_bytes())
        helpers[name] = sha(path)
    save(args.work / "prepare.json", {"format": "early-program-key-build-v1", "source_files": files(args.work / "source"),
         "helpers": helpers, "toolchain": args.toolchain, "sdk_revision": PIN,
         "extractor_lock_sha256": sha(args.extractor_lock), "zisk_lock_sha256": sha(args.zisk / "Cargo.lock"),
         "seed_lock_sha256": sha(args.work / "source/Cargo.lock"), "allowed_packages_sha256": sha(args.work / "allowed-packages.json")})


def check_source(args):
    prepared = json.loads((args.work / "prepare.json").read_text())
    require(files(args.work / "source") == prepared["source_files"], "helper source changed")
    require(args.toolchain == prepared["toolchain"], "toolchain changed")
    require(sha(args.work / "allowed-packages.json") == prepared["allowed_packages_sha256"], "allowed package list changed")
    for name, expected in prepared["helpers"].items():
        require(sha(Path(__file__).with_name(name)) == expected, "launch helper changed; use a fresh work directory")


def run(args, label, argv, offline=False, extra_env=None, expected=0):
    stem = args.work / "logs" / f"{time.time_ns()}-{label}"
    stem.parent.mkdir(exist_ok=True)
    command = list(map(str, argv))
    env = os.environ.copy()
    env.update(extra_env or {})
    if offline:
        env["CARGO_NET_OFFLINE"] = "true"
    save(stem.with_suffix(".command.json"), {"argv": command, "cwd": str(args.work / "source"),
         "offline": offline, "overrides": extra_env or {},
         "environment": {k: env.get(k) for k in ["RUSTUP_TOOLCHAIN", "CARGO_TARGET_DIR", "LIBCLANG_PATH", "PATH", "ZISK_NATIVE_JOBS", "CARGO_BUILD_JOBS", "ZISK_MAKE_LOCK", "RAYON_NUM_THREADS", "OMP_NUM_THREADS"]}})
    print(label, flush=True)
    started = time.time()
    with stem.with_suffix(".stdout").open("xb") as stdout, stem.with_suffix(".stderr").open("xb") as stderr:
        result = subprocess.run(command, cwd=args.work / "source", env=env, stdout=stdout, stderr=stderr)
    save(stem.with_suffix(".result.json"), {"exit_status": result.returncode, "elapsed_seconds": time.time() - started,
         "stdout_sha256": sha(stem.with_suffix(".stdout")), "stderr_sha256": sha(stem.with_suffix(".stderr"))})
    require(result.returncode == expected, f"{label} failed: {stem}.stderr")
    return stem.with_suffix(".stdout")


def audit_resolution(args, metadata):
    allowed = {key(p): p for p in json.loads((args.work / "allowed-packages.json").read_text())}
    resolved_lock = tomllib.loads((args.work / "source/Cargo.lock").read_text())
    final = {}
    for package in resolved_lock["package"]:
        if package["name"] == NAME:
            continue
        identity = key(package)
        require(identity in allowed, f"resolution selected an unpinned package: {identity}")
        require(package.get("checksum") == allowed[identity].get("checksum"), "registry checksum drift")
        final[identity] = package
    packages = {p["id"]: p for p in metadata["packages"]}
    features = {}
    for node in metadata["resolve"]["nodes"]:
        package = packages[node["id"]]
        if package["name"] == NAME:
            continue
        require(key(package) in final, "Cargo metadata disagrees with lock")
        if package["name"] in ["zisk-core", "zisk-riscv", "zisk-transpiler-common", "zisk-transpiler-riscv"]:
            require(package["source"] == SDK_SOURCE, "transpiler SDK identity changed")
            require(set(node["features"]) <= {"default", "zba_native"} and "zba_native" in node["features"],
                    f"unexpected transpiler features: {package['name']} {node['features']}")
            features[package["name"]] = node["features"]
    require(len(features) == 4, "incomplete transpiler feature audit")
    guards = json.loads((args.work / "source/source_guards.json").read_text())
    actual = {}
    for name, hashes in guards["native_sources"].items():
        package = next(p for p in packages.values() if p["name"] == name)
        directory = Path(package["manifest_path"]).parent
        for relative, expected in hashes.items():
            path = directory / relative
            require(sha(path) == expected, f"native CPU implementation/ABI changed: {path}")
            actual[str(path)] = expected
    sdk = next(p for p in packages.values() if p["name"] == "zisk-core")
    sdk_dir = Path(sdk["manifest_path"]).parent.parent
    commit = run(args, "sdk-commit", ["git", "-C", sdk_dir, "rev-parse", "HEAD"])
    require(commit.read_text().strip() == PIN, "SDK checkout commit differs")
    status = run(args, "sdk-source-status", ["git", "-C", sdk_dir, "status", "--porcelain", "--untracked-files=no"])
    require(not status.read_text().strip(), "resolved SDK has tracked source changes")
    for _, (relative, expected) in guards["copied_sources"].items():
        require(sha(sdk_dir / relative) == expected, "resolved SDK differs from copied CustomRom source")
    accepted = {key(p): p for p in tomllib.loads((args.work / "extractor-original.lock").read_text())["package"] if p["name"] != "monad-zisk-proof-fixture"}
    return {"resolved_lock_sha256": sha(args.work / "source/Cargo.lock"), "transpiler_features": features,
            "native_sources": actual, "added_package_identities": [list(k) for k in sorted(set(final) - set(accepted))],
            "removed_package_identities": [list(k) for k in sorted(set(accepted) - set(final))],
            "version_checksum_changes_outside_accepted_locks": False, "sdk_commit": PIN,
            "null_device_pointer_justification": "Pinned CPU write_custom_commit_cpu does not read d_buffers_; CPU backend is selected explicitly and separately confirmed at build.",
            "frontend_library_substitution": False}


def resolve(args):
    check_source(args)
    cargo = ["cargo", "+" + args.toolchain]
    # This first resolution may update only the private seed lock. The complete
    # resulting package identities/checksums/features are checked before build.
    log = run(args, "resolve", cargo + ["metadata", "--format-version", "1"])
    metadata = json.loads(log.read_text())
    guard = audit_resolution(args, metadata)
    guard["metadata_sha256"] = sha(log)
    guard["prepare_sha256"] = sha(args.work / "prepare.json")
    save(args.work / "build-guard.json", guard)
    new(args.work / "resolved-Cargo.lock", (args.work / "source/Cargo.lock").read_bytes())
    run(args, "fetch-locked", cargo + ["fetch", "--locked"])
    check_source(args)


def build(args):
    check_source(args)
    guard = json.loads((args.work / "build-guard.json").read_text())
    require(sha(args.work / "source/Cargo.lock") == guard["resolved_lock_sha256"], "resolved lock changed")
    for path, expected in guard["native_sources"].items():
        require(sha(Path(path)) == expected, "guarded native source changed")
    require(not Path("/usr/local/cuda/bin/nvcc").exists() and shutil.which("nvcc") is None, "CUDA detected; do not auto-select another backend")
    require(sha(Path(shutil.which("make"))) == sha(Path(__file__).with_name("zisk_bounded_make.py")), "unbounded make on PATH")
    log = run(args, "build", ["cargo", "+" + args.toolchain, "build", "--release", "--locked", "--offline", "--bin", NAME,
        "--message-format=json-render-diagnostics", "-j", os.environ.get("CARGO_BUILD_JOBS", "2")], offline=True,
        extra_env={"PROGRAM_KEY_GUARD_SHA256": sha(args.work / "build-guard.json")})
    messages = [json.loads(line) for line in log.read_text().splitlines() if line.startswith("{")]
    native = [m for m in messages if m.get("reason") == "build-script-executed" and "proofman-starks-lib-c" in m.get("package_id", "")]
    require(len(native) == 1 and ["STARKS_BUILD_MODE", "CPU"] in native[0].get("env", []), "native CPU mode not confirmed")
    artifact = [m for m in messages if m.get("reason") == "compiler-artifact" and m.get("target", {}).get("name") == NAME and m.get("executable")]
    require(len(artifact) == 1, "missing/ambiguous executable")
    binary = Path(artifact[0]["executable"])
    destination = args.work / "bin" / NAME
    new(destination, binary.read_bytes())
    destination.chmod(0o700)
    run(args, "load-smoke", [destination], expected=2)
    libraries = {}
    for directory in native[0].get("linked_paths", []):
        lib = Path(directory.removeprefix("native=")) / "libstarks.a"
        if lib.is_file():
            libraries[str(lib)] = sha(lib)
    require(libraries, "native archive provenance missing")
    save(args.work / "build.json", {"binary_sha256": sha(destination), "binary_bytes": destination.stat().st_size,
         "build_guard_sha256": sha(args.work / "build-guard.json"), "native_backend": "CPU", "native_libraries": libraries,
         "program_key_derivation_run": False})
    check_source(args)


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["prepare", "resolve", "build"])
    for name in ["source", "work", "zisk", "extractor-lock"]:
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--toolchain", default="1.94.1")
    args = parser.parse_args()
    for name in ["source", "work", "zisk", "extractor_lock"]:
        setattr(args, name, getattr(args, name).resolve())
    require(not any((p / ".git").exists() for p in [args.work, *args.work.parents]), "work must be private/outside Git")
    {"prepare": prepare, "resolve": resolve, "build": build}[args.stage](args)


if __name__ == "__main__":
    main()
