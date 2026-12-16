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

"""Run an ELF built with MONAD_ZKVM_OUTPUT_BUFFER_SELFTEST=ON."""

import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


CASES = (
    "shared pool heap accounting and 4096 warm requests",
    "IDENTITY, relay RETURN",
    "leaf RETURN, relay RETURN",
    "leaf REVERT, relay RETURN",
    "IDENTITY, relay REVERT",
    "leaf RETURN, relay REVERT",
    "leaf REVERT, relay REVERT",
    "CREATE, init RETURN",
    "CREATE, init REVERT",
    "CREATE2, init RETURN",
    "CREATE2, init REVERT",
    "sequential result copies",
    "RETURN growth and zero fill",
    "REVERT growth and zero fill",
    "RETURN / IDENTITY alternation at size boundaries",
    "REVERT / IDENTITY alternation at size boundaries",
    "empty outputs, invalid offsets/sizes and unpaid expansion",
    "witness code run in place",
    "IDENTITY calls over a 60 M gas block, heap still after one message",
    "RETURN calls over a 60 M gas block, heap still after one message",
    "grown EVM memory over 28 transactions, heap still after the first",
    "EVM memory rising a word per transaction, heap still after the first",
    "17.4 MiB in one capped transaction, second growth within the first buffer",
)

# Jumps over 0x5b push data, then returns its own code, which ends with a
# truncated PUSH32.
BORROWED_CODE = bytes.fromhex("600656615b5b5b385f5f39385ff37f5b")
CODE_ZERO_PADDING = 33


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--ziskemu", default="ziskemu")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        input_path = directory / "input"
        output_path = directory / "output"
        input_path.write_bytes(
            bytes([0, len(BORROWED_CODE)]).ljust(8, b"\0")
            + BORROWED_CODE + bytes(CODE_ZERO_PADDING))
        result = subprocess.run(
            [args.ziskemu, "-e", str(args.elf), "--legacy-inputs", str(input_path),
             "-o", str(output_path)], capture_output=True, text=True, timeout=120,
            check=False,
        )
        output = output_path.read_bytes() if output_path.exists() else b""
        if (result.returncode != 0 or len(output) < 32 or
                output[4:9] != b"BUF1" + bytes([len(CASES)])):
            raise SystemExit(
                f"FAIL self-test completion: exit {result.returncode}, output {output.hex()}\n"
                f"{result.stdout}{result.stderr}"
            )
        # ZisK pads its public output beyond the 32 bytes written by the test.
        failures = int.from_bytes(output[:4], "little")
        for i, name in enumerate(CASES):
            print(f"{'FAIL' if failures & (1 << i) else 'PASS'} {name}")
        if failures:
            raise SystemExit(f"failed case mask: {failures:#x}")

        for selector, name in ((1, "capacity overflow rejected"),
                               (2, "heap-exceeding allocation rejected")):
            input_path.write_bytes(bytes([selector]))
            output_path.unlink(missing_ok=True)
            result = subprocess.run(
                [args.ziskemu, "-e", str(args.elf), "--legacy-inputs", str(input_path),
                 "-o", str(output_path)], capture_output=True, text=True,
                timeout=120, check=False,
            )
            if result.returncode != 1 or "guest exited with code 1" not in result.stderr.lower():
                raise SystemExit(
                    f"FAIL {name}: expected guest rejection, exit {result.returncode}\n"
                    f"{result.stdout}{result.stderr}"
                )
            print(f"PASS {name}")


if __name__ == "__main__":
    main()
