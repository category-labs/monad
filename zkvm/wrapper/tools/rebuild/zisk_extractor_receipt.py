#!/usr/bin/env python3
"""Provenance and serial commands for the pinned proof-fixture extractor."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time
import tomllib

PIN = "306a9c934ba4947b1d586d69b67120f8b4c41466"
SDK_SOURCE = f"git+https://github.com/0xPolygonHermez/zisk.git?rev={PIN}#{PIN}"
FILES = ["Cargo.toml", "Cargo.lock", "src/main.rs", "README.md"]
NATIVE_PACKAGES = {"proofman-starks-lib-c", "proofman-starks-src", "proofman-common", "proofman-fields"}
# Audited at ProofMan 8db05c95...; it tests exactly the two nvcc locations
# checked by cpu_guard and only initializes native Git submodules for GPU.
NATIVE_BUILD_SCRIPT = "014fe0f7086b6244573b4b64be2041f82e785eb95ce0966a92b50288ed2799c3"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def save(path, value):
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, sort_keys=True, indent=2)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())


def copy_new(source, destination):
    destination.parent.mkdir(parents=True, exist_ok=True)
    with source.open("rb") as src, destination.open("xb") as dst:
        shutil.copyfileobj(src, dst, 1024 * 1024)
        dst.flush()
        os.fsync(dst.fileno())
    require(sha(source) == sha(destination), "copy read-back failed")


def record_environment():
    names = ["PATH", "CARGO_TARGET_DIR", "CARGO_HOME", "RUSTUP_TOOLCHAIN", "LIBCLANG_PATH",
             "CC", "CXX", "CFLAGS", "CXXFLAGS", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
             "CARGO_BUILD_JOBS", "ZISK_NATIVE_JOBS", "ZISK_MAKE_LOCK", "ZISK_MAKE_LOG",
             "LD_LIBRARY_PATH", "OMP_NUM_THREADS", "RAYON_NUM_THREADS"]
    return {name: os.environ.get(name) for name in names}


def run(args, label, command, expected=0, offline=False):
    logs = args.work / "logs"
    logs.mkdir(exist_ok=True)
    stem = logs / f"{time.time_ns()}-{label}"
    env = os.environ.copy()
    if offline:
        env["CARGO_NET_OFFLINE"] = "true"
    started = time.time()
    command = list(map(str, command))
    save(stem.with_suffix(".command.json"), {"argv": command, "cwd": str(args.work / "source"),
         "environment": record_environment(), "cargo_net_offline": offline})
    print(f"[{label}] {' '.join(command)}", flush=True)
    with stem.with_suffix(".stdout").open("xb") as out, stem.with_suffix(".stderr").open("xb") as err:
        result = subprocess.run(command, cwd=args.work / "source", env=env, stdout=out, stderr=err)
    save(stem.with_suffix(".receipt.json"), {"exit_status": result.returncode,
         "elapsed_seconds": time.time() - started, "stdout_sha256": sha(stem.with_suffix(".stdout")),
         "stderr_sha256": sha(stem.with_suffix(".stderr"))})
    require(result.returncode == expected, f"{label} failed; see {stem}.stderr")
    return stem.with_suffix(".stdout"), stem.with_suffix(".stderr")


def prepare(args):
    require(not args.work.exists(), "prepare requires a fresh private work directory")
    args.work.mkdir(parents=True, mode=0o700)
    sources = {}
    for name in FILES:
        copy_new(args.source / name, args.work / "source" / name)
        sources[name] = sha(args.source / name)
    manifest = tomllib.loads((args.work / "source/Cargo.toml").read_text())
    dep = manifest["dependencies"]["zisk-common"]
    require(dep["rev"] == PIN and dep["git"] == "https://github.com/0xPolygonHermez/zisk.git", "extractor SDK pin changed")
    require(dep["default-features"] is False, "extractor jemalloc setting changed")
    lock = tomllib.loads((args.work / "source/Cargo.lock").read_text())
    sdk = next(p for p in lock["package"] if p["name"] == "zisk-common")
    require(sdk["source"] == SDK_SOURCE, "SDK lock identity changed")
    for package in lock["package"]:
        if package["name"] in NATIVE_PACKAGES:
            require(package["source"] == "registry+https://github.com/rust-lang/crates.io-index"
                    and package["version"] == "1.3.1-alpha" and "checksum" in package,
                    "native dependency is no longer the locked registry SDK")
    scripts = {}
    for name in ["zisk_extractor_build.sh", "zisk_extractor_receipt.py", "zisk_build_limits.sh",
                 "zisk_environment.sh", "zisk_bounded_make.py"]:
        path = Path(__file__).with_name(name)
        copy_new(path, args.work / "launch-sources" / name)
        scripts[name] = sha(path)
    save(args.work / "prepare.json", {"format": "pinned-zisk-extractor-build-v1", "source_files": sources,
         "launch_scripts": scripts, "sdk_source": SDK_SOURCE, "toolchain": args.toolchain,
         "environment": record_environment(),
         "native_reuse_policy": "Cargo cache reuse only for matching source IDs/features. No substitution of the path-based frontend libstarks.a for registry SDK artifacts.",
         "cpu_selection": "Original manifest unchanged. No transitive cpu-only feature is exposed by zisk-common; fail closed if nvcc is detectable, then require STARKS_BUILD_MODE=CPU from Cargo build-script output."})


def check_source(args):
    receipt = json.loads((args.work / "prepare.json").read_text())
    require(receipt["toolchain"] == args.toolchain, "host toolchain selection changed")
    for name, digest in receipt["source_files"].items():
        require(sha(args.work / "source" / name) == digest, f"extractor input changed: {name}")
    for name, digest in receipt["launch_scripts"].items():
        require(sha(Path(__file__).with_name(name)) == digest, "launch script changed; use a new work directory")
    return receipt


def fetch(args):
    check_source(args)
    cargo = ["cargo", "+" + args.toolchain]
    run(args, "fetch-locked", cargo + ["fetch", "--locked"])
    metadata_path, _ = run(args, "metadata-locked", cargo + ["metadata", "--locked", "--offline", "--format-version", "1"], offline=True)
    metadata = json.loads(metadata_path.read_text())
    lock = tomllib.loads((args.work / "source/Cargo.lock").read_text())
    locked = {(p["name"], p["version"], p.get("source")): p for p in lock["package"]}
    packages = []
    sdk_root = None
    for package in metadata["packages"]:
        key = (package["name"], package["version"], package.get("source"))
        require(key in locked, f"resolved package not in pinned lock: {key}")
        manifest = Path(package["manifest_path"])
        entry = {"name": package["name"], "version": package["version"], "source": package.get("source"),
                 "manifest_sha256": sha(manifest), "manifest_path": str(manifest),
                 "locked_checksum": locked[key].get("checksum")}
        if package["name"] == "zisk-common":
            require(package["source"] == SDK_SOURCE, "resolved SDK is not pinned Git source")
            sdk_root = manifest.parent.parent
        if package["name"] in NATIVE_PACKAGES:
            directory = manifest.parent
            if package["name"] == "proofman-starks-lib-c":
                require(sha(directory / "build.rs") == NATIVE_BUILD_SCRIPT,
                        "published native build script differs from the audited CPU guard; review before building")
            for build_script in [directory / "build.rs", directory / "src/lib.rs"]:
                if build_script.is_file():
                    copy_new(build_script, args.work / "dependency-provenance" / package["name"] / build_script.relative_to(directory))
            # Preserve the Cargo-authenticated native-source crate archives.
            cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
            matches = list((cargo_home / "registry/cache").glob(f"*/{package['name']}-{package['version']}.crate"))
            require(len(matches) == 1 and sha(matches[0]) == entry["locked_checksum"], "native crate archive checksum mismatch")
            copy_new(matches[0], args.work / "dependency-provenance" / matches[0].name)
        packages.append(entry)
    require(sdk_root is not None, "resolved SDK missing")
    commit, _ = run(args, "sdk-git-identity", ["git", "-C", sdk_root, "rev-parse", "HEAD"])
    require(commit.read_text().strip() == PIN, "Cargo Git checkout commit mismatch")
    # ZisK's pinned Git tree has no submodules. GPU-only ProofMan submodule
    # initialization is ruled out by the CPU guard in build().
    require(not (sdk_root / ".gitmodules").exists(), "SDK now requires unreviewed submodule fetching")
    source_status, _ = run(args, "sdk-git-status", ["git", "-C", sdk_root, "status", "--porcelain", "--untracked-files=no"])
    require(not source_status.read_text().strip(), "Cargo SDK source tree is dirty")
    save(args.work / "dependencies.json", {"packages": packages, "metadata_sha256": sha(metadata_path),
         "sdk_root": str(sdk_root), "sdk_commit": PIN, "cargo_lock_sha256": sha(args.work / "source/Cargo.lock")})
    check_source(args)


def cpu_guard():
    require(not Path("/usr/local/cuda/bin/nvcc").exists() and shutil.which("nvcc") is None,
            "GPU toolkit detectable; original SDK would auto-enable CUDA. Do not hide or substitute it; add an explicit reviewed feature overlay instead.")
    require((Path(os.environ["LIBCLANG_PATH"]) / "libclang.so").is_file(), "bindgen libclang missing")
    for name in ["mpicc", "pkg-config", "nasm", "make"]:
        require(shutil.which(name) is not None, f"native build prerequisite missing: {name}")
    bounded_make = Path(shutil.which("make")).resolve()
    require(sha(bounded_make) == sha(Path(__file__).with_name("zisk_bounded_make.py")), "make is not the process-local bounded wrapper")
    require(os.environ.get("ZISK_MAKE_LOCK"), "native-make serialization lock missing")


def build(args):
    check_source(args)
    dependencies = json.loads((args.work / "dependencies.json").read_text())
    require(dependencies["cargo_lock_sha256"] == sha(args.work / "source/Cargo.lock"), "dependency lock changed after fetch")
    native_package = next(p for p in dependencies["packages"] if p["name"] == "proofman-starks-lib-c")
    require(sha(Path(native_package["manifest_path"]).parent / "build.rs") == NATIVE_BUILD_SCRIPT,
            "native build script changed after fetch")
    cpu_guard()
    run(args, "rustc-version", ["rustc", "+" + args.toolchain, "-vV"])
    log, _ = run(args, "build-extractor", ["cargo", "+" + args.toolchain, "build", "--release", "--locked", "--offline",
        "--bin", "monad-zisk-proof-fixture", "--message-format=json-render-diagnostics", "-j", os.environ.get("CARGO_BUILD_JOBS", "2")], offline=True)
    messages = [json.loads(line) for line in log.read_text().splitlines() if line.startswith("{")]
    native = [m for m in messages if m.get("reason") == "build-script-executed" and "proofman-starks-lib-c" in m.get("package_id", "")]
    require(len(native) == 1 and ["STARKS_BUILD_MODE", "CPU"] in native[0].get("env", []), "Cargo did not confirm the CPU native backend")
    artifacts = [m for m in messages if m.get("reason") == "compiler-artifact" and m.get("target", {}).get("name") == "monad-zisk-proof-fixture" and m.get("executable")]
    require(len(artifacts) == 1, "missing/ambiguous extractor executable")
    executable = Path(artifacts[0]["executable"])
    copy_new(executable, args.work / "bin/monad-zisk-proof-fixture")
    preserved = args.work / "bin/monad-zisk-proof-fixture"
    preserved.chmod(0o700)
    _, usage = run(args, "extractor-load-smoke", [preserved], expected=2)
    require("usage: monad-zisk-proof-fixture" in usage.read_text(), "extractor failed to load its runtime libraries")
    ldd, _ = run(args, "extractor-shared-libraries", ["ldd", preserved])
    require("not found" not in ldd.read_text(), "extractor runtime dependency missing")
    native_libraries = {}
    for directory in native[0].get("linked_paths", []):
        path = Path(directory.removeprefix("native=")) / "libstarks.a"
        if path.is_file():
            native_libraries[str(path)] = {"sha256": sha(path), "bytes": path.stat().st_size}
    require(native_libraries, "native library provenance missing")
    save(args.work / "build.json", {"binary": {"path": str(preserved), "sha256": sha(preserved), "bytes": preserved.stat().st_size},
         "sdk_source": SDK_SOURCE, "native_backend": "CPU", "native_libraries": native_libraries,
         "cargo_build_script": native[0], "dependencies_sha256": sha(args.work / "dependencies.json"),
         "prepare_sha256": sha(args.work / "prepare.json"), "ldd_sha256": sha(ldd),
         "runtime_load_smoke": "expected usage/exit2", "cryptographic_proof_verification_run": False})
    check_source(args)


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["prepare", "fetch", "build"])
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--toolchain", required=True)
    args = parser.parse_args()
    args.source = args.source.resolve(strict=True)
    args.work = args.work.resolve()
    require(not any((p / ".git").exists() for p in [args.work, *args.work.parents]), "extractor artifacts must be outside Git")
    {"prepare": prepare, "fetch": fetch, "build": build}[args.stage](args)


if __name__ == "__main__":
    main()
