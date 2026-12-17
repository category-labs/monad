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

"""Run an ELF built with MONAD_ZKVM_MPT_SELFTEST=ON."""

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
        input_path = Path(tmp) / "input"
        output_path = Path(tmp) / "output"
        input_path.write_bytes(b"")
        subprocess.run(
            [args.ziskemu, "-e", str(args.elf), "--legacy-inputs",
             str(input_path), "-o", str(output_path)],
            check=True, timeout=120,
        )
        output = output_path.read_bytes()
        if (len(output) < 32 or output[:8] != bytes(4) + b"MPT1"
                or int.from_bytes(output[8:12], "little") != 780):
            raise SystemExit(f"FAIL lookup selftest: {output.hex()}")
        print("PASS 780 differential ZisK lookups")


if __name__ == "__main__":
    main()
