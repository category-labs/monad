# Copyright (C) 2025-26 Category Labs, Inc.
#
# This program is free software: you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 3 of the License, or
# (at your option) any later version.
#
# This program is distributed in the hope that it will be useful,
# but WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
# GNU General Public License for more details.
#
# You should have received a copy of the GNU General Public License
# along with this program.  If not, see <http://www.gnu.org/licenses/>.

"""Run the guest built with MONAD_ZKVM_GAS_SELFTEST=ON.

Build the eager reference with MONAD_ZKVM_GAS_CHECK_EVERY_OPCODE=ON as well;
both must pass.
"""

import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

# Bit N of the first mask: the interpreter cases of deferred_gas_test.cpp.
CASES = [
    "STOP", "padded STOP", "truncated PUSH", "RETURN", "REVERT", "GAS",
    "backward JUMP", "untaken JUMPI", "INVALID", "stack underflow", "MLOAD",
    "SSTORE", "TSTORE", "SELFDESTRUCT", "LOG0", "SLOAD",
    "BLOCKHASH after OOG", "SELFBALANCE after OOG", "TLOAD after OOG",
    "BLOCKHASH gas boundary", "SELFBALANCE gas boundary", "TLOAD gas boundary",
    "stack overflow", "CALL", "pure chain gas sweep", "exact-gas RETURN",
    "exact-gas REVERT", "affordable host reads",
    "dynamic effects, allocations and copy loops",
    "selector chains and calldata fusions", "mask widths and gas boundaries",
    "immediate AND masks",
]

# Bit N of the second mask: its state cases.
STATE_CASES = [
    "writes completed", "accepted child / rejected parent",
    "OOG before STOP", "OOG before RETURN", "OOG before REVERT",
    "OOG before INVALID",
]

# Bit N of the third mask: its cases of frames short of gas.
SHORT_CASES = [
    "interpreter cases", "first unpaid charge",
    "outcome after a call", "first unpaid charge after a call",
    "unpaid SDIV",
]


def failed(mask, names):
    return [name for n, name in enumerate(names) if mask >> n & 1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--ziskemu", default="ziskemu")
    args = parser.parse_args()

    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        input_path = directory / "empty.input"
        output_path = directory / "gas.output"
        input_path.write_bytes(b"")
        result = subprocess.run(
            [
                args.ziskemu,
                "-e",
                str(args.elf),
                "--legacy-inputs",
                str(input_path),
                "-o",
                str(output_path),
            ],
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        output = output_path.read_bytes() if output_path.exists() else b""
        # The guest writes the interpreter cases' mask, a completion marker,
        # then the masks of the state and short-of-gas cases.
        if result.returncode != 0 or output[4:8] != b"GAS3":
            raise SystemExit(
                f"FAIL: exit {result.returncode}, output {output[:12].hex()}\n"
                f"{result.stdout}{result.stderr}"
            )
        mask = int.from_bytes(output[:4], "little")
        state_mask = int.from_bytes(output[8:12], "little")
        short_mask = int.from_bytes(output[12:16], "little")
        if mask != 0 or state_mask != 0 or short_mask != 0:
            raise SystemExit(
                f"FAIL interpreter cases {failed(mask, CASES)}, "
                f"state cases {failed(state_mask, STATE_CASES)}, "
                f"short-of-gas cases {failed(short_mask, SHORT_CASES)}"
            )
        print(
            f"PASS {len(CASES)} interpreter, {len(STATE_CASES)} state and "
            f"{len(SHORT_CASES)} short-of-gas cases"
        )


if __name__ == "__main__":
    main()
