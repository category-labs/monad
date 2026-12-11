#!/usr/bin/env python3
"""Versioned local rebuild of the public-seed Phase 1 Monad L2 scenario.

Outputs, including manifests containing state roots, belong in a private cache.
The historical exact ELF identity is checked separately from semantic replay.
"""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import time

PIN = "3e01251d5df91144c1a8cd282bc3a53a44ed394a"
OLD_ELF = "e69f8f7f1e94a4a9def66b94a2d46371344d9a0517b4370cb875c7550bf9609f"
TOOLS = Path(__file__).resolve().parent
SK = "00000000000000000000000000000000000000000000000000000000cafef00d"
SALT = "000000000000000000000000000000000000000000000000000000005a1700d5"
SEED = "0000000000000000000000000000000000000000000000000000000000000001"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def save_json(path, value):
    with path.open("x", encoding="utf8") as handle:
        json.dump(value, handle, indent=2)
        handle.write("\n")


def save_bytes(path, value):
    with path.open("xb") as handle:
        handle.write(value)


class Runner:
    def __init__(self, work):
        self.work = work

    def run(self, label, command, cwd=None, env=None, capture=False):
        command = [str(item) for item in command]
        record = {"argv": command, "cwd": str(cwd or Path.cwd()),
                  "environment_overrides": env or {}, "started_unix": time.time()}
        save_json(self.work / (label + ".command.json"), record)
        print(label, flush=True)
        with (self.work / (label + ".log")).open("xb") as log:
            result = subprocess.run(command, cwd=cwd, env={**os.environ, **(env or {})},
                                    stdout=log, stderr=subprocess.STDOUT, check=False)
        save_json(self.work / (label + ".result.json"),
                  {"returncode": result.returncode, "finished_unix": time.time()})
        require(result.returncode == 0, f"{label} failed; inspect its private log")
        return (self.work / (label + ".log")).read_text(errors="replace") if capture else ""


def check_source(source):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(source), *args], text=True).strip()
    require(git("rev-parse", "HEAD") == PIN, "source is not the accepted Monad revision")
    require(not git("status", "--porcelain", "--untracked-files=normal"),
            "source checkout must be clean; keep rebuild tools/output outside it")
    # The root scheduler initializes only build submodules, omitting large test corpora.
    for name in ["BLAKE3", "asmjit", "blst", "c-kzg-4844", "concurrentqueue", "cthash",
                 "ethash", "evmc", "fiber", "immer", "intx", "komihash", "magic_enum",
                 "nanobench", "nlohmann_json", "quill", "silkpre", "unordered_dense", "zkevm-standards"]:
        lines = subprocess.check_output(["git", "-C", str(source), "submodule", "status", "--recursive",
                                         "third_party/" + name], text=True).splitlines()
        require(lines and all(line.startswith(" ") for line in lines),
                f"build submodule {name} is missing or differs from its pin")


def deployment(keys):
    return {
        "MONAD_ZKVM_L2": "ON", "MONAD_ZKVM_L2_CHAIN_ID": "1",
        "MONAD_ZKVM_L2_REVISION": "MONAD_FOUR",
        "MONAD_ZKVM_L2_SPOKE": "0x0000000000000000000000000000000000001001",
        "MONAD_ZKVM_L2_PENDING_SLOT": "1",
        "MONAD_ZKVM_L2_OPERATOR_PK_X": keys["operator_pk_x"],
        "MONAD_ZKVM_L2_OPERATOR_PK_ODD": str(keys["operator_pk_odd"]),
        "MONAD_ZKVM_L2_SALT_COMMITMENT": keys["salt_commitment"],
        "MONAD_ZKVM_L2_CIPHER": "ecdh-poseidon2", "MONAD_ZKVM_L2_HASH": "poseidon2",
        "MONAD_ZKVM_L2_TRIE_HASH": "poseidon2", "MONAD_ZKVM_L2_SIGNATURE_HASH": "poseidon2",
        "MONAD_ZKVM_NO_DIRTY_ACCOUNTS": "OFF", "MONAD_ZKVM_OFFICIAL_PROFILE": "OFF",
    }


def statement_from_manifest(work, keys):
    with (work / "corpus" / "manifest.csv").open(newline="") as handle:
        rows = [row for row in csv.DictReader(handle) if row["scenario"] == "spoke" and row["number"] == "2"]
    require(len(rows) == 1 and rows[0]["txs"] == "3", "expected exactly one three-transaction spoke block 2")
    row = rows[0]
    words = [bytes.fromhex(row[name].removeprefix("0x"))
             for name in ("pre_commitment", "commitment", "anchor", "seq_anchor")]
    require(all(len(word) == 32 for word in words), "manifest commitment length mismatch")
    key = bytes([2 + keys["operator_pk_odd"]]) + bytes.fromhex(keys["operator_pk_x"][2:])
    salt = bytes.fromhex(keys["salt_commitment"][2:])
    expected = (1).to_bytes(8, "big") + (2).to_bytes(8, "big") + b"".join(words) + key + salt
    require(len(expected) == 209, "statement ABI changed")
    for name in ("pre_root", "post_root"):
        require(bytes.fromhex(row[name].removeprefix("0x")) not in expected,
                "unblinded state root occurs in public statement")
    return expected


def native(args):
    source = args.source.resolve(strict=True)
    require(args.work.is_absolute(), "--work must be absolute")
    work = args.work.resolve()
    require(not work.exists(), "--work must be a fresh absolute directory")
    require(not work.is_relative_to(source), "private fixture output must be outside source")
    check_source(source)
    work.mkdir(mode=0o700, parents=False)
    runner = Runner(work)
    helper = work / "fixture-keys"
    runner.run("helper-build", [args.cxx, "-std=c++23", "-O2", "-I", source,
               TOOLS / "monad_fixture_keys.cpp", source / "category/core/poseidon2.cpp",
               "-lcrypto", "-o", helper])
    keys = json.loads(runner.run("helper-values", [helper], capture=True))
    require(keys["operator_pk_odd"] in (0, 1), "invalid compressed-key parity")
    for name in ("operator_pk_x", "salt_commitment"):
        require(re.fullmatch(r"0x[0-9a-f]{64}", keys[name]), "invalid helper field")
    save_json(work / "fixture-keys.json", keys)
    config = deployment(keys)
    save_json(work / "deployment.json", config)
    build = work / "native-build"
    args_cmake = ["cmake", "-G", "Ninja", "-S", source, "-B", build,
                  "-DCMAKE_BUILD_TYPE=Release", "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON",
                  f"-DCMAKE_C_COMPILER={args.cc}", f"-DCMAKE_CXX_COMPILER={args.cxx}",
                  f"-DCMAKE_TOOLCHAIN_FILE={source}/category/core/toolchains/gcc-avx2.cmake",
                  f"-DCMAKE_PROJECT_monad_INCLUDE={TOOLS}/monad_fixture_warning.cmake",
                  "-DMONAD_COMPILER_TESTING=OFF", "-DMONAD_COMPILER_BENCHMARKS=OFF"]
    args_cmake += [f"-D{name}={value}" for name, value in config.items()]
    runner.run("native-configure", args_cmake)
    runner.run("native-build", ["cmake", "--build", build, "--parallel", args.jobs,
               "--target", "monad-zkvm-corpus-gen", "monad-zkvm-x86-test-runner"])
    generator = build / "zkvm/guest/monad-zkvm-corpus-gen"
    native_runner = build / "zkvm/guest/monad-zkvm-x86-test-runner"
    outputs = runner.run("corpus-pubkey", [generator, "--pubkey", SK], capture=True)
    outputs += runner.run("corpus-salt", [generator, "--salt-commitment", SALT], capture=True)
    outputs += runner.run("corpus-spoke", [generator, "--spoke-address"], capture=True)
    reproduced = dict(line.split("=", 1) for line in outputs.splitlines() if line.startswith("MONAD_ZKVM_"))
    for name in ("MONAD_ZKVM_L2_OPERATOR_PK_X", "MONAD_ZKVM_L2_OPERATOR_PK_ODD",
                 "MONAD_ZKVM_L2_SALT_COMMITMENT", "MONAD_ZKVM_L2_SPOKE"):
        require(reproduced.get(name) == config[name], f"independent helper mismatch: {name}")
    runner.run("corpus-generate", [generator, "--out", work / "corpus", "--scenario", "spoke",
               "--ancestors", "reached", "--seed", SEED, "--sk", SK, "--salt", SALT])
    witness = work / "corpus/spoke-00000002.witness"
    runner.run("native-execute", [native_runner, "--input", witness, "--output", work / "native-statement.bin"])
    expected = statement_from_manifest(work, keys)
    require((work / "native-statement.bin").read_bytes() == expected, "native statement differs from manifest")
    save_bytes(work / "expected-statement.bin", expected)
    save_bytes(work / "expected-output.bin", expected + bytes(47))
    payload = witness.read_bytes()
    framed = len(payload).to_bytes(8, "little") + payload
    framed += bytes(-len(framed) % 8)
    save_bytes(work / "guest-input.bin", framed)
    save_json(work / "native-receipt.json", {
        "format": "monad-l2-native-rebuild-v1", "monad_revision": PIN,
        "native_matches_independent_manifest": True, "statement_bytes": 209,
        "scenario": "spoke", "block": 2, "transactions": 3,
        "public_test_seeds": {"operator": SK, "salt": SALT, "corpus": SEED},
        "source": str(source), "deployment": config,
        "files": {str(p.relative_to(work)): {"bytes": p.stat().st_size, "sha256": digest(p)}
                  for p in [helper, witness, work / "guest-input.bin", work / "expected-statement.bin",
                            work / "expected-output.bin", work / "native-statement.bin"]},
        "exact_historical_witness_reproduction": "unknown: historical witness receipt was private and is unavailable",
    })


def compare(args):
    work = args.work.resolve(strict=True)
    require((work / "native-receipt.json").is_file(), "native acceptance receipt missing")
    keys = json.loads((work / "fixture-keys.json").read_text())
    expected = statement_from_manifest(work, keys)
    require((work / "native-statement.bin").read_bytes() == expected, "native statement changed")
    require(args.output.read_bytes() == expected + bytes(47),
            "emulator must match all256 expected bytes, including47 zero padding bytes")
    receipt = {"format": "monad-l2-native-emulator-rebuild-v1", "native_and_emulator_match": True,
               "compared_bytes": 256, "statement_bytes": 209, "padding_bytes": 47,
               "elf_sha256": digest(args.elf), "elf_bytes": args.elf.stat().st_size,
               "historical_elf_sha256": OLD_ELF, "historical_elf_match": digest(args.elf) == OLD_ELF,
               "statement_sha256": hashlib.sha256(expected).hexdigest(), "emulator_output_sha256": digest(args.output)}
    save_json(work / "native-emulator-receipt.json", receipt)
    if args.require_historical_elf:
        require(receipt["historical_elf_match"], "rebuilt ELF differs: derive a new independent program key/profile")


def guest(args):
    source = args.source.resolve(strict=True)
    work = args.work.resolve(strict=True)
    require((work / "native-receipt.json").is_file(), "native fixture must be accepted first")
    check_source(source)
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]{0,63}", args.attempt_name),
            "guest attempt name must contain only ASCII letters, digits, underscore or hyphen")
    attempts = work / "guest-attempts"
    require(not attempts.is_symlink(), "guest attempt directory must not be a symlink")
    attempts.mkdir(mode=0o700, exist_ok=True)
    attempt = attempts / args.attempt_name
    attempt.mkdir(mode=0o700)
    require(not (work / "monad-zkvm-zisk").exists() and not (work / "monad-zkvm-zisk.build.json").exists(),
            "guest ELF/build receipt already exists; do not overwrite an accepted attempt")
    save_json(attempt / "attempt.json", {
        "name": args.attempt_name, "rebuild_script_sha256": digest(Path(__file__)),
        "fetch_scope": "all locked targets",
        "fetch_reason": "cargo-zisk adds guest target features after the preparatory fetch; fetching only the bare RISC-V target omitted blst 0.3.16 needed by the actual offline build.",
    })
    runner = Runner(attempt)
    toolchain = args.toolchain.resolve(strict=True)
    prefix = next((name for name in ("riscv64-none-elf-", "riscv64-unknown-elf-", "riscv-none-elf-")
                   if (toolchain / "bin" / (name + "g++")).is_file()), None)
    require(prefix is not None, "no RISC-V GCC in toolchain")
    cc = toolchain / "bin" / (prefix + "gcc")
    cxx = toolchain / "bin" / (prefix + "g++")
    version = runner.run("guest-cxx-version", [cxx, "-dumpfullversion"], capture=True).strip()
    require(version == "15.2.0", "guest requires GCC15.2.0 with DMA patch")
    rust_version = runner.run("guest-rust-version", ["rustup", "run", args.rust_toolchain, "rustc", "-vV"], capture=True)
    require("release: 1.94.0-dev" in rust_version and "LLVM version: 21.1.8" in rust_version,
            "guest Rust toolchain differs from the pinned4.0.0 archive")
    runner.run("guest-cli-version", [args.cargo_zisk, "--version"])
    # Validate DMA lowering before starting the full guest build.
    probe = attempt / "guest-dma-probe.cpp"
    save_bytes(probe, b"#include <cstring>\nextern void sink(void*);\nvoid f(void*d,const void*s){std::memcpy(d,s,32);sink(d);}\n")
    assembly = attempt / "guest-dma-probe.s"
    runner.run("guest-dma-probe", [cxx, "-O2", "-march=rv64ima_zicsr", "-mabi=lp64",
               "-mcmodel=medany", "-mzisk-dma", "-S", probe, "-o", assembly])
    require(re.search(r"csrs?\s+.*0x813", assembly.read_text()), "GCC accepts DMA flag but emits no marker")
    keys = json.loads((work / "fixture-keys.json").read_text())
    config = deployment(keys)
    # Only documented required codegen changes are enabled. Other values below
    # make the pinned source defaults explicit; the lost build.json is not known.
    config.update({"MONAD_ZKVM_ZISK_DMA": "ON", "MONAD_ZKVM_WIDE_MEMORY_SIZE": "ON",
                   "MONAD_ZKVM_KECCAKF_MEMO": "ON", "MONAD_ZKVM_VARCODE_CACHE": "OFF",
                   "MONAD_ZKVM_NO_MERGE_CONSTRAINTS": "OFF",
                   "CMAKE_EXPORT_COMPILE_COMMANDS": "ON",
                   "CMAKE_PROJECT_monad-zkvm-guest_INCLUDE": str(TOOLS / "monad_fixture_warning.cmake")})
    include = runner.run("guest-gcc-include", [cc, "-print-file-name=include"], capture=True).strip()
    include_fixed = runner.run("guest-gcc-include-fixed", [cc, "-print-file-name=include-fixed"], capture=True).strip()
    target_headers = toolchain / "riscv-none-elf/include"
    require(target_headers.is_dir() and Path(include).is_dir(), "target C headers missing")
    clang_args = ["--target=riscv64-unknown-elf", "-isystem", include]
    if Path(include_fixed).is_dir():
        clang_args += ["-isystem", include_fixed]
    clang_args += ["-isystem", str(target_headers), "-include", "stdint.h"]
    env = {"RISCV_TOOLCHAIN_DIR": str(toolchain),
           "CC_riscv64ima_zisk_zkvm_elf": str(cc), "CXX_riscv64ima_zisk_zkvm_elf": str(cxx),
           "MONAD_ZKVM_GIT_COMMIT": PIN,
           "MONAD_ZKVM_CMAKE_DEFINES": ";".join(f"{k}={v}" for k, v in config.items()),
           "BINDGEN_EXTRA_CLANG_ARGS_riscv64ima_zisk_zkvm_elf": shlex.join(clang_args),
           "CMAKE_BUILD_PARALLEL_LEVEL": str(args.jobs), "CARGO_BUILD_JOBS": str(args.jobs),
           "RUSTFLAGS": "", "LIBCLANG_PATH": str(args.libclang),
           "PATH": str(toolchain / "bin") + os.pathsep + os.environ["PATH"]}
    require("MONAD_ZKVM_OFFICIAL_PROFILE" not in os.environ,
            "unset ambient MONAD_ZKVM_OFFICIAL_PROFILE before building this L2")
    guest_source = source / "zkvm/zisk"
    require(not (guest_source / "target/guest-build").exists(),
            "guest CMake cache must be fresh: use a new clean checkout, do not reuse another configuration")
    lock_hash = digest(guest_source / "Cargo.lock")
    # Fetch every package/target from the lock. cargo-zisk adds target features
    # later; a bare-target fetch can miss dependencies of its actual build.
    runner.run("guest-fetch", ["cargo", "+" + args.rust_toolchain, "fetch", "--locked"],
               cwd=guest_source, env=env)
    env["CARGO_NET_OFFLINE"] = "true"
    runner.run("guest-build", [args.cargo_zisk, "build", "--release", "--bin", "monad-zkvm-zisk",
               "--toolchain-name", args.rust_toolchain], cwd=guest_source, env=env)
    require(digest(guest_source / "Cargo.lock") == lock_hash, "guest Cargo.lock changed")
    built_elf = guest_source / "target/elf/riscv64ima-zisk-zkvm-elf/release/monad-zkvm-zisk"
    require(built_elf.is_file(), "guest build did not produce the expected ELF")
    elf = work / "monad-zkvm-zisk"
    with built_elf.open("rb") as src, elf.open("xb") as dst:
        shutil.copyfileobj(src, dst)
    elf.chmod(0o700)
    actual = digest(elf)
    save_json(work / "monad-zkvm-zisk.build.json", {
        "format": "monad-l2-reconstructed-build-v1", "monad_revision": PIN,
        "elf_bytes": elf.stat().st_size, "elf_sha256": actual,
        "historical_elf_sha256": OLD_ELF, "historical_elf_match": actual == OLD_ELF,
        "historical_build_config_recovered": False,
        "config_provenance": "Deployment semantics and DMA/WIDE documented in PHASE1_STATUS; other explicit switches retain pinned source defaults.",
        "cmake_definitions": config, "guest_cargo_lock_sha256": lock_hash,
        "rust_toolchain_alias": args.rust_toolchain, "rust_version": rust_version,
        "guest_attempt": args.attempt_name, "guest_command_receipts": str(attempt.relative_to(work)),
        "fetch_scope": "all locked targets",
        "compiler_sha256": digest(cxx), "cargo_zisk_sha256": digest(args.cargo_zisk),
        "rebuild_script_sha256": digest(Path(__file__)),
        "warning_adaptation_sha256": digest(TOOLS / "monad_fixture_warning.cmake"),
    })
    check_source(source)


def emulate(args):
    work = args.work.resolve(strict=True)
    elf = work / "monad-zkvm-zisk"
    output = work / "emulator-output.bin"
    require(not output.exists(), "emulator output already exists")
    Runner(work).run("guest-emulate", [args.ziskemu, "-e", elf,
                     "-i", work / "guest-input.bin", "-o", output])
    args.elf = elf
    args.output = output
    compare(args)


def finalize_native(args):
    """Preserve executable/build provenance independently of disposable objects."""
    work = args.work.resolve(strict=True)
    receipt = json.loads((work / "native-receipt.json").read_text())
    require(receipt["monad_revision"] == PIN and receipt["native_matches_independent_manifest"],
            "native acceptance receipt is invalid")
    binaries = work / "bin"
    provenance = work / "native-provenance"
    require(not binaries.exists() and not provenance.exists(), "native provenance already finalized")
    binaries.mkdir(mode=0o700)
    provenance.mkdir(mode=0o700)
    copies = [(work / "native-build/zkvm/guest" / name, binaries / name)
              for name in ("monad-zkvm-corpus-gen", "monad-zkvm-x86-test-runner")]
    copies += [(work / "native-build" / name, provenance / name)
               for name in ("compile_commands.json", "CMakeCache.txt")]
    copies += [(TOOLS / name, provenance / name)
               for name in ("monad_fixture_keys.cpp", "monad_fixture_warning.cmake")]
    for original, preserved in copies:
        with original.open("rb") as src, preserved.open("xb") as dst:
            shutil.copyfileobj(src, dst)
        preserved.chmod(0o700 if preserved.parent == binaries else 0o600)
        require(digest(original) == digest(preserved), "native preservation copy mismatch")
    inputs = [preserved for _, preserved in copies]
    inputs += [work / name for name in ("deployment.json", "fixture-keys.json", "fixture-keys",
               "native-receipt.json", "corpus/manifest.csv", "helper-build.command.json",
               "native-configure.command.json", "native-build.command.json")]
    save_json(work / "native-preservation.json", {
        "format": "monad-l2-native-preservation-v1", "monad_revision": PIN,
        "files": {str(path.relative_to(work)): {"bytes": path.stat().st_size, "sha256": digest(path)}
                  for path in inputs},
        "omit_from_portable_bundle": ["native-build/"],
        "script_snapshots": "The launch scheduler preserves immutable stage-script snapshots separately.",
    })


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    command = sub.add_parser("native")
    command.add_argument("--source", type=Path, required=True)
    command.add_argument("--work", type=Path, required=True)
    command.add_argument("--jobs", type=int, default=2)
    command.add_argument("--cc", default="gcc-15")
    command.add_argument("--cxx", default="g++-15")
    command.set_defaults(action=native)
    command = sub.add_parser("guest")
    command.add_argument("--source", type=Path, required=True)
    command.add_argument("--work", type=Path, required=True)
    command.add_argument("--toolchain", type=Path, required=True)
    command.add_argument("--cargo-zisk", type=Path, required=True)
    command.add_argument("--rust-toolchain", required=True)
    command.add_argument("--attempt-name", default="guest-01",
                         help="fresh receipt/probe subdirectory under work/guest-attempts")
    command.add_argument("--libclang", type=Path, default=Path("/usr/lib/llvm-19/lib"))
    command.add_argument("--jobs", type=int, default=2)
    command.set_defaults(action=guest)
    command = sub.add_parser("emulate")
    command.add_argument("--work", type=Path, required=True)
    command.add_argument("--ziskemu", type=Path, required=True)
    command.add_argument("--require-historical-elf", action="store_true")
    command.set_defaults(action=emulate)
    command = sub.add_parser("finalize-native")
    command.add_argument("--work", type=Path, required=True)
    command.set_defaults(action=finalize_native)
    command = sub.add_parser("compare")
    command.add_argument("--work", type=Path, required=True)
    command.add_argument("--elf", type=Path, required=True)
    command.add_argument("--output", type=Path, required=True)
    command.add_argument("--require-historical-elf", action="store_true")
    command.set_defaults(action=compare)
    args = parser.parse_args()
    if hasattr(args, "jobs"):
        require(args.jobs >= 1, "jobs must be positive")
    args.action(args)


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(f"monad fixture: {error}", file=sys.stderr)
        sys.exit(1)
