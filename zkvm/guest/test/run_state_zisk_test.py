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

"""Run the guest built with MONAD_ZKVM_STATE_SELFTEST=ON."""

import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--ziskemu", default="ziskemu")
    args = parser.parse_args()

    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        input_path = directory / "empty.input"
        output_path = directory / "state.output"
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
            timeout=60,
            check=False,
        )
        output = output_path.read_bytes() if output_path.exists() else b""
        # The guest writes the mask of failed cases, then a completion marker.
        if result.returncode != 0 or output[4:8] != b"STAT":
            raise SystemExit(
                f"FAIL: exit {result.returncode}, output {output[:8].hex()}\n"
                f"{result.stdout}{result.stderr}"
            )
        mask = int.from_bytes(output[:4], "little")
        if mask != 0:
            failed = [n for n in range(32) if mask >> n & 1]
            raise SystemExit(f"FAIL cases {failed}")
        print("PASS state rollback cases")


if __name__ == "__main__":
    main()
