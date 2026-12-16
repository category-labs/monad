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

"""Run the guest built with MONAD_ZKVM_CALLDATA_SELFTEST=ON."""

import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

EXPECTED_CASES = 1 + 2 * 5 + 6 * 8 * (34 + 12) + 256 * 8


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--ziskemu", default="ziskemu")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for seed in (0, 42, 255):
            input_path = directory / "input"
            output_path = directory / "output"
            input_path.write_bytes(bytes([seed]))
            output_path.unlink(missing_ok=True)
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
            if (
                result.returncode != 0
                or len(output) < 32
                or output[:8] != bytes(4) + b"CDT1"
                or int.from_bytes(output[8:12], "little") != EXPECTED_CASES
                # ZisK can pad its public-output file beyond our 32 bytes.
                or any(output[12:])
            ):
                raise SystemExit(
                    f"FAIL seed {seed}: exit {result.returncode}, output {output.hex()}\n"
                    f"{result.stdout}{result.stderr}"
                )
            print(f"PASS seed {seed}: {EXPECTED_CASES} production-counter comparisons")


if __name__ == "__main__":
    main()
