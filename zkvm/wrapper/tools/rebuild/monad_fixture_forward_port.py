#!/usr/bin/env python3
"""Apply the pinned DMA additions to pristine GCC15.2, with exact-context checks.

The GCC14 patch cannot be applied in sequence to GCC15: memory expander
contexts, prototypes and the option-file tail changed. Preserve its helper
code/insns verbatim and use the existing GCC15 adaptation for its expanders.
"""
import argparse
import difflib
import hashlib
import json
from pathlib import Path
import re


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def hunks(patch, name):
    sections = re.split(r"(?m)^diff .*\n", patch)
    section = next(s for s in sections if s.startswith("--- a/gcc/config/riscv/" + name + "\t")
                   or s.startswith("--- a/gcc/config/riscv/" + name + "\n"))
    return [part.splitlines(keepends=True) for part in re.split(r"(?m)^@@[^\n]*\n", section)[1:]]


def sides(hunk):
    old = "".join(line[1:] for line in hunk if line.startswith((" ", "-")))
    new = "".join(line[1:] for line in hunk if line.startswith((" ", "+")))
    return old, new


def replace_once(text, old, new, label):
    require(text.count(old) == 1, f"expected one exact {label} context, got {text.count(old)}")
    return text.replace(old, new, 1)


def apply_hunk(text, hunk, label):
    return replace_once(text, *sides(hunk), label)


def additions(hunk):
    return "".join(line[1:] for line in hunk if line.startswith("+"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gcc-source", type=Path, required=True)
    parser.add_argument("--monad-source", type=Path, required=True)
    parser.add_argument("--report-dir", type=Path, required=True)
    args = parser.parse_args()
    patch_dir = args.monad_source / "zkvm/toolchain/zisk-dma-gcc"
    patch1_path = patch_dir / "0001-riscv-zisk-dma-lowering-14.3.0.patch"
    patch2_path = patch_dir / "0002-riscv.md-forward-port-15.2.0.diff"
    patch1 = patch1_path.read_text()
    patch2 = patch2_path.read_text()
    root = args.gcc_source / "gcc/config/riscv"
    names = ["riscv.h", "riscv.md", "riscv.opt", "riscv-protos.h", "riscv-string.cc"]
    original = {name: (root / name).read_text() for name in names}
    require(all("ZISK_DMA" not in data and "riscv_zisk_" not in data for data in original.values()),
            "forward-port requires pristine GCC files; preserve and restore a failed attempt first")
    changed = dict(original)
    changed["riscv.h"] = apply_hunk(original["riscv.h"], hunks(patch1, "riscv.h")[0], "ratio macros")
    changed["riscv.opt"] = apply_hunk(original["riscv.opt"], hunks(patch1, "riscv.opt")[0], "TLS option anchor")
    protos = additions(hunks(patch1, "riscv-protos.h")[0])
    anchor = "extern bool riscv_expand_block_move (rtx, rtx, rtx);\n"
    changed["riscv-protos.h"] = replace_once(original["riscv-protos.h"], anchor, anchor + protos, "string prototypes")
    changed["riscv-string.cc"] += additions(hunks(patch1, "riscv-string.cc")[0])
    md_hunks = hunks(patch1, "riscv.md")
    md = apply_hunk(original["riscv.md"], md_hunks[0], "UNSPEC enum")
    cpy = "  if (riscv_expand_block_move (operands[0], operands[1], operands[2]))\n"
    md = replace_once(md, cpy,
                     "  if (riscv_zisk_expand_cpymem (operands[0], operands[1], operands[2]))\n"
                     "    DONE;\n  else if (riscv_expand_block_move (operands[0], operands[1], operands[2]))\n",
                     "GCC15 cpymem expander")
    instruction_additions = additions(md_hunks[1])
    start = instruction_additions.index(";; memset, count and fill both immediate.\n")
    instructions = instruction_additions[start:]
    require(instructions.count("(define_insn ") == 6 and "(define_expand " not in instructions,
            "expected exactly six original DMA instruction definitions")
    anchor = ";; Expand in-line code to clear the instruction cache between operand[0] and\n"
    md = replace_once(md, anchor, instructions + anchor, "DMA instruction insertion")
    # The second hunk of patch0002 removes duplicate GCC14 expanders, which we
    # intentionally did not add. The other three patch existing GCC15 expanders.
    adaptation = [part.splitlines(keepends=True) for part in re.split(r"(?m)^@@[^\n]*\n", patch2)[1:]]
    require(len(adaptation) == 4, "GCC15 adaptation hunk count changed")
    for index in (0, 2, 3):
        md = apply_hunk(md, adaptation[index], f"GCC15 memory expander hunk{index}")
    for expander in ("cpymem<mode>", "setmem<mode>", "movmem<mode>", "cmpmemsi"):
        require(md.count('(define_expand "' + expander + '"') == 1,
                f"duplicate or missing {expander}")
    changed["riscv.md"] = md
    require(not args.report_dir.exists(), "report directory must be fresh")
    args.report_dir.mkdir(parents=True, mode=0o700)
    differences = []
    receipt = {"format": "monad-zisk-gcc15-dma-forwardport-v1", "inputs": {}, "files": {}}
    for path in (patch1_path, patch2_path, Path(__file__)):
        receipt["inputs"][path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    for name in names:
        differences.extend(difflib.unified_diff(original[name].splitlines(keepends=True),
            changed[name].splitlines(keepends=True), fromfile="a/gcc/config/riscv/" + name,
            tofile="b/gcc/config/riscv/" + name))
        receipt["files"][name] = {"before_sha256": hashlib.sha256(original[name].encode()).hexdigest(),
                                  "after_sha256": hashlib.sha256(changed[name].encode()).hexdigest()}
    (args.report_dir / "gcc15-dma.patch").write_text("".join(differences), newline="\n")
    (args.report_dir / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    # All contexts and payload counts have been checked before any source write.
    for name in names:
        (root / name).write_text(changed[name], newline="\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
