#!/usr/bin/env python3
"""Build/run the pinned fixed-data algorithms without the native prover.

The root scheduler owns execution. All compiler/generator subprocesses are
serial; prepare only copies/checks source and emits small harness files.
"""
from __future__ import annotations

import argparse
import array
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import time

TOOLS = Path(__file__).resolve().parent
P = 0xFFFFFFFF00000001
TABLES = {
    "arith": ("ArithFrops", 2068210, "state-machines/arith/src/arith_frops_fixed.bin"),
    "binary-basic": ("BinaryBasicFrops", 18663811, "state-machines/binary/src/binary_basic_frops_fixed.bin"),
    "binary-extension": ("BinaryExtensionFrops", 3528279, "state-machines/binary/src/binary_extension_frops_fixed.bin"),
    "jump-dest": ("JumpDestBitmapTable", 137974, "precompiles/evm/src/jump_dest_bitmap_table_fixed.bin"),
}
ENTRYPOINTS = {
    "arith_entry": "state-machines/arith/src/arith_frops_fixed_gen.rs",
    "basic_entry": "state-machines/binary/src/binary_basic_frops_fixed_gen.rs",
    "extension_entry": "state-machines/binary/src/binary_extension_frops_fixed_gen.rs",
    "jump_entry": "precompiles/evm/src/jump_dest_bitmap_table_gen.rs",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write_new(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())


def json_new(path, value):
    write_new(path, (json.dumps(value, indent=2, sort_keys=True) + "\n").encode())


def inventory(root):
    return {p.relative_to(root).as_posix(): {"sha256": sha(p), "bytes": p.stat().st_size}
            for p in sorted(root.rglob("*")) if p.is_file()}


def source_check(args):
    expected = json.loads((TOOLS / "fixed_sources.json").read_text())
    for family, root in [("zisk", args.zisk), ("proofman", args.proofman)]:
        for name, digest in expected[family].items():
            require(sha(root / name) == digest, f"pinned source differs: {family}/{name}")
    return expected


def dispatch_source(zisk):
    tables = [zisk / name for name in ["state-machines/arith/src/arith_frops.rs",
              "state-machines/binary/src/binary_basic_frops.rs",
              "state-machines/binary/src/binary_extension_frops.rs"]]
    constants = set().union(*(set(re.findall(r"ZiskOp::([A-Z][A-Z0-9_]*)", p.read_text())) for p in tables))
    operations = (zisk / "core/src/zisk_ops.rs").read_text()
    # These are literal entries in define_ops!, whose call_ab arm is exactly
    # Self::$name => $call_ab_fn(a,b). The source hash pins that macro as well.
    pattern = r'\(\s*(\w+),\s*"([a-z0-9_]+)",\s*\w+,\s*\w+,\s*(0x[0-9a-fA-F]+),\s*\w+,\s*\w+,\s*\w+,\s*(\w+),\s*\w+\s*\)'
    mapping = {}
    ops = (zisk / "core/src/ops_core.rs").read_text()
    for variant, name, opcode, function in re.findall(pattern, operations):
        if name.upper() in constants:
            require(name.upper() not in mapping, f"duplicate operation {name}")
            require(re.search(r"pub (?:const )?fn " + re.escape(function) + r"\(", ops),
                    f"operation is not in the pure pinned module: {function}")
            mapping[name.upper()] = {"name": name, "variant": variant, "opcode": int(opcode, 16), "function": function}
    require(set(mapping) == constants, f"unresolved opcode constants: {constants - set(mapping)}")
    ordered = sorted(mapping.items(), key=lambda item: item[1]["opcode"])
    require(len({row["opcode"] for _, row in ordered}) == len(ordered), "duplicate opcodes")
    result = ["pub mod zisk_ops {", "#[derive(Clone, Copy, Debug)] pub struct ZiskOp(u8);", "impl ZiskOp {"]
    result += [f"pub const {key}: u8 = {row['opcode']};" for key, row in ordered]
    codes = " | ".join(str(row["opcode"]) for _, row in ordered)
    result += [f"pub fn try_from_code(code:u8)->Result<Self,&'static str>{{match code {{{codes}=>Ok(Self(code)), _=>Err(\"unsupported opcode\")}}}}"]
    result += ["#[inline] pub fn call_ab(&self,a:u64,b:u64)->(u64,bool){match self.0 {"]
    result += [f"{row['opcode']} => crate::ops_core::{row['function']}(a,b)," for _, row in ordered]
    result += ["_=>unreachable!() }}", "pub fn name(&self)-> &'static str {match self.0 {"]
    result += [f"{row['opcode']} => \"{row['name']}\"," for _, row in ordered]
    result += ["_=>unreachable!() }}", "}}"]
    return "\n".join(result), dict(ordered)


def prepare(args):
    expected = source_check(args)
    require(not args.work.exists(), "prepare requires a fresh work directory")
    args.work.mkdir(parents=True, mode=0o700)
    src = args.work / "src"
    src.mkdir()
    changes = {}
    for family, root in [("zisk", args.zisk), ("proofman", args.proofman)]:
        for name in expected[family]:
            data = (root / name).read_bytes()
            if family == "zisk" and name in ENTRYPOINTS.values():
                require(data.count(b"fn main()") == 1, "unexpected entrypoint")
                data = data.replace(b"fn main()", b"pub fn main()", 1)
                data = re.sub(rb"(?m)^mod (\w+);$", rb"pub mod \1;", data)
                changes[name] = "Visibility only: main and its table module are public for the harness."
            write_new(src / "upstream" / family / name, data)
    dispatch, mapping = dispatch_source(args.zisk)
    modules = [dispatch,
        '#[path="upstream/zisk/core/src/ops_core.rs"] mod ops_core;',
        '#[path="upstream/zisk/state-machines/frequent-ops/src/frequent_ops_helpers.rs"] mod helpers;',
        'pub use helpers::FrequentOpsHelpers;',
        '#[path="upstream/zisk/precompiles/helpers/src/jump_dest/table.rs"] mod jump_table;',
        'pub use jump_table::{build_jump_dest_bitmap_table, JUMP_DEST_BITMAP_TABLE_ROWS};']
    modules += [f'#[path="upstream/zisk/{name}"] mod {module};' for module, name in ENTRYPOINTS.items()]
    template = (TOOLS / "fixed_runtime.rs").read_text()
    require(template.count("// __GENERATED_MODULES__") == 1, "runtime insertion marker changed")
    write_new(src / "main.rs", template.replace("// __GENERATED_MODULES__", "\n".join(modules)).encode())
    original = (args.proofman / "pil2-stark/src/starkpil/fixed_cols.hpp").read_text()
    require(original.count("const int FIXED_POLS_SECTION") == 1, "writer extraction anchor changed")
    original = original[original.index("const int FIXED_POLS_SECTION"):]
    prefix = '#include <cstdint>\n#include <sys/types.h>\n#include <string>\n#include "binfile_writer.hpp"\nusing std::string;\nstruct Goldilocks { using Element = uint64_t; };\n'
    probe = (TOOLS / "fixed_writer_probe.cpp").read_text()
    require(probe.count("// __ORIGINAL_WRITER__") == 1, "writer probe insertion marker changed")
    write_new(src / "writer_probe.cpp", probe.replace("// __ORIGINAL_WRITER__", prefix + original).encode())
    json_new(args.work / "prepare.json", {
        "format": "zisk-fixed-generators-exact-source-v1", "pinned_sources": expected,
        "source_roots": {"zisk": str(args.zisk), "proofman": str(args.proofman)},
        "source_edits": changes, "opcode_dispatch": mapping,
        "writer_extraction": "Original FixedPolsInfo and writeFixedColsBin verbatim; Goldilocks::Element is uint64_t; original BinFileWriter compiled unchanged.",
        "field_adapter": "Only ZERO/from_u8/from_u32/from_u64/from_bool used; no arithmetic. Every stored value asserted < Goldilocks p.",
        "prepared_files": inventory(src),
        "harness_files": {name: sha(TOOLS / name) for name in ["fixed_generators.py", "fixed_sources.json", "fixed_runtime.rs", "fixed_writer_probe.cpp"]},
        "pil_hash_alone_attests_fixed_values": False,
    })


def check_prepared(args):
    receipt = json.loads((args.work / "prepare.json").read_text())
    require(inventory(args.work / "src") == receipt["prepared_files"], "prepared source changed")
    for name, digest in receipt["harness_files"].items():
        require(sha(TOOLS / name) == digest, "harness changed; prepare a new work directory")
    source_check(args)
    return receipt


def run(args, label, argv, extra_env=None):
    logs = args.work / "logs"
    logs.mkdir(exist_ok=True)
    stem = logs / f"{time.time_ns()}-{label}"
    env = os.environ.copy()
    env.update({"OMP_NUM_THREADS": "1", "RAYON_NUM_THREADS": "1"})
    env.update(extra_env or {})
    started = time.time()
    print(f"[{label}] {' '.join(map(str, argv))}", flush=True)
    json_new(stem.with_suffix(".command.json"), {"argv": list(map(str, argv)), "cwd": str(args.work),
             "environment_overrides": {"OMP_NUM_THREADS": "1", "RAYON_NUM_THREADS": "1", **(extra_env or {})}})
    with stem.with_suffix(".stdout").open("xb") as out, stem.with_suffix(".stderr").open("xb") as err:
        completed = subprocess.run(list(map(str, argv)), cwd=args.work, env=env, stdout=out, stderr=err)
    json_new(stem.with_suffix(".receipt.json"), {"exit_status": completed.returncode, "elapsed_seconds": time.time() - started,
             "stdout_sha256": sha(stem.with_suffix(".stdout")), "stderr_sha256": sha(stem.with_suffix(".stderr"))})
    require(completed.returncode == 0, f"{label} failed: {stem}.stderr")
    return stem.with_suffix(".stdout")


def build(args):
    check_prepared(args)
    binary = args.work / "bin"
    binary.mkdir(exist_ok=True)
    run(args, "rustc-version", [args.rustc, "-vV"])
    run(args, "cxx-version", [args.cxx, "--version"])
    run(args, "build-generator", [args.rustc, "--edition=2021", "-C", "opt-level=3", "-C", "codegen-units=1",
        args.work / "src/main.rs", "-o", binary / "fixed-generator"], {"CARGO_PKG_VERSION": "1.3.1-alpha"})
    writer = args.work / "src/upstream/proofman/pil2-stark/src/rapidsnark"
    run(args, "build-original-writer", [args.cxx, "-std=c++20", "-O2", "-fopenmp", "-I", writer,
        args.work / "src/writer_probe.cpp", writer / "binfile_writer.cpp", "-o", binary / "original-writer-probe"])
    json_new(args.work / "build.json", {"binaries": inventory(binary), "prepare_sha256": sha(args.work / "prepare.json")})


def check_binaries(args):
    check_prepared(args)
    build_receipt = json.loads((args.work / "build.json").read_text())
    require(inventory(args.work / "bin") == build_receipt["binaries"], "compiled binary changed")
    require(sha(args.work / "prepare.json") == build_receipt["prepare_sha256"], "prepare receipt changed")


def cstring(stream):
    result = bytearray()
    for _ in range(4096):
        value = stream.read(1)
        require(value, "truncated string")
        if value == b"\0":
            return result.decode("utf-8")
        result.extend(value)
    raise ValueError("oversized string")


def parse_output(path, air, rows):
    """Independent bounded-memory parser checks all serialized values."""
    def integer(stream, size):
        data = stream.read(size)
        require(len(data) == size, "truncated integer")
        return int.from_bytes(data, "little")
    with path.open("rb") as stream:
        require(stream.read(4) == b"cnst", "wrong fixed magic")
        require([integer(stream, 4) for _ in range(3)] == [1, 1, 1], "wrong version/sections/id")
        require(integer(stream, 8) == path.stat().st_size - 24, "wrong section byte size")
        require(cstring(stream) == "Zisk" and cstring(stream) == air, "wrong AIR name")
        require(integer(stream, 8) == rows, "wrong row count")
        count = integer(stream, 4)
        require(count == (3 if air == "WriterProbe" else 4 if air == "JumpDestBitmapTable" else 8), "wrong column count")
        columns = []
        for _ in range(count):
            name = cstring(stream)
            dimensions = integer(stream, 4)
            require(dimensions <= 2, "unexpected dimensionality")
            lengths = [integer(stream, 4) for _ in range(dimensions)]
            remaining = rows
            minimum, maximum = P, 0
            while remaining:
                take = min(remaining, 131072)
                data = stream.read(take * 8)
                require(len(data) == take * 8, "truncated values")
                values = array.array("Q")
                values.frombytes(data)
                require(values.itemsize == 8, "unexpected u64 representation")
                if sys.byteorder != "little":
                    values.byteswap()
                minimum = min(minimum, min(values))
                maximum = max(maximum, max(values))
                require(maximum < P, "noncanonical fixed value")
                remaining -= take
            columns.append({"name": name, "lengths": lengths, "minimum": minimum if rows else None,
                            "maximum": maximum if rows else None})
        require(stream.read(1) == b"", "trailing fixed-file bytes")
    if air == "JumpDestBitmapTable":
        names = ["STATE_CDATA4_MEM_LOAD", "BYTES_USED", "BITMAP_BYTE", "STATE_OUT"]
        shape = [(f"{air}.{name}", []) for name in names]
        bounds = [(1 << 39) - 1, 8, 255, 33]
    elif air != "WriterProbe":
        names = ["OP", "A", "A", "B", "B", "C", "C", "FLAG"]
        shape = list(zip([f"{air}.{name}" for name in names], [[], [0], [1], [0], [1], [0], [1], []]))
        bounds = [255] + [0xFFFFFFFF] * 6 + [1]
    else:
        shape = [("WriterProbe.scalar", []), ("WriterProbe.array", [2, 3]), ("WriterProbe.empty_values", [0])]
        bounds = [P - 1] * 3
    require([(x["name"], x["lengths"]) for x in columns] == shape, "fixed-column schema/order mismatch")
    require(all(x["maximum"] is None or x["maximum"] <= bound for x, bound in zip(columns, bounds)), "fixed value exceeds column bound")
    return {"air": air, "rows": rows, "columns": columns, "bytes": path.stat().st_size, "sha256": sha(path)}


def check_writer(args):
    check_binaries(args)
    directory = args.work / "writer-equivalence"
    directory.mkdir()
    results = []
    for empty in (False, True):
        suffix = "empty" if empty else "nonempty"
        rust = directory / (suffix + "-rust.bin")
        cpp = directory / (suffix + "-cpp.bin")
        run(args, "rust-writer-" + suffix, [args.work / "bin/fixed-generator", "probe-empty" if empty else "probe", "--output", rust])
        run(args, "original-writer-" + suffix, [args.work / "bin/original-writer-probe", cpp, suffix])
        require(rust.read_bytes() == cpp.read_bytes(), "standalone writer differs from original C++ writer")
        results.append(parse_output(rust, "WriterProbe", 0 if empty else 5))
    json_new(args.work / "writer-equivalence.json", {"byte_identical": True, "cases": results,
             "scope": "Metadata, zero/nonzero rows, scalar/multidimensional columns, canonical boundary values; not a full-generator independent implementation."})


def generate(args):
    check_binaries(args)
    require(json.loads((args.work / "writer-equivalence.json").read_text())["byte_identical"], "writer equivalence not accepted")
    directory = args.work / "output"
    directory.mkdir(exist_ok=True)
    for mode in args.tables:
        air, rows, _ = TABLES[mode]
        path = directory / (mode + ".bin")
        require(not path.exists(), f"output already exists: {path}; validate its receipt instead of overwriting")
        log = run(args, "generate-" + mode, [args.work / "bin/fixed-generator", mode, "--output", path])
        audits = [json.loads(line.removeprefix("FIXED_AUDIT ")) for line in log.read_text().splitlines() if line.startswith("FIXED_AUDIT ")]
        require(len(audits) == 1 and audits[0]["all_values_validated"], "missing in-process semantic validation")
        parsed = parse_output(path, air, rows)
        require(audits[0]["bytes"] == parsed["bytes"] and audits[0]["rows"] == rows and audits[0]["air"] == air,
                "generator and independent parser disagree")
        json_new(directory / (mode + ".json"), {"parsed_output": parsed, "generator_audit": audits[0],
                 "build_receipt_sha256": sha(args.work / "build.json"),
                 "writer_equivalence_sha256": sha(args.work / "writer-equivalence.json")})


def install(args):
    check_binaries(args)
    installed = {}
    for mode in args.tables:
        _, _, relative = TABLES[mode]
        original = args.work / "output" / (mode + ".bin")
        receipt = json.loads(original.with_suffix(".json").read_text())
        require(sha(original) == receipt["parsed_output"]["sha256"], "generated file differs from validated receipt")
        require(receipt["build_receipt_sha256"] == sha(args.work / "build.json"), "output belongs to another build")
        require(receipt["writer_equivalence_sha256"] == sha(args.work / "writer-equivalence.json"), "writer receipt changed")
        destination = args.zisk / relative
        if destination.exists():
            require(sha(destination) == sha(original), f"refusing to overwrite different fixed data: {destination}")
        else:
            with original.open("rb") as src, destination.open("xb") as dst:
                shutil.copyfileobj(src, dst, 1024 * 1024)
            require(sha(destination) == sha(original), "installed fixed data failed read-back hash")
        installed[relative] = {"sha256": sha(destination), "bytes": destination.stat().st_size}
    json_new(args.work / f"install-{time.time_ns()}.json", installed)


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["prepare", "build", "check-writer", "generate", "install", "all"])
    parser.add_argument("--zisk", type=Path, required=True)
    parser.add_argument("--proofman", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--cxx", default="g++-15")
    parser.add_argument("--tables", nargs="+", choices=list(TABLES), default=list(TABLES))
    args = parser.parse_args()
    args.zisk = args.zisk.resolve(strict=True)
    args.proofman = args.proofman.resolve(strict=True)
    args.work = args.work.resolve()
    require(not any((parent / ".git").exists() for parent in [args.work, *args.work.parents]), "work must be outside Git")
    require(len(args.tables) == len(set(args.tables)), "duplicate table selection")
    require(sys.byteorder == "little", "original C++ writer comparison requires a little-endian host")
    operations = {"prepare": prepare, "build": build, "check-writer": check_writer, "generate": generate, "install": install}
    if args.stage == "all":
        for operation in operations.values():
            operation(args)
    else:
        operations[args.stage](args)


if __name__ == "__main__":
    main()
