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

"""Regenerate the NIST ACVP vectors in test/data/ml_dsa.

Takes the ML-DSA signature verification vectors from NIST's ACVP-Server
repository at the commit pinned below, checks the upstream file against its
pinned SHA-256, and writes the part category/crypto/ml_dsa_test.cpp reads:

    acvp_ml_dsa_65.json   the ML-DSA-65 tests of the pure external
                          interface, the one flexible authentication uses

The pre-hash group and the internal-interface groups are dropped, as are the
private keys and the fields verification does not read.

CLI:
    python3 scripts/fetch-ml-dsa-acvp-vectors.py           # rewrite
    python3 scripts/fetch-ml-dsa-acvp-vectors.py --check   # compare only
    python3 scripts/fetch-ml-dsa-acvp-vectors.py --repo ~/src/ACVP-Server

To take a newer upstream file, change UPSTREAM_COMMIT and UPSTREAM_SHA256
together, and the commit named in test/data/ml_dsa/README.md with them. A
failed hash check prints the hash it found.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
import urllib.request
from pathlib import Path

UPSTREAM_REPO = "usnistgov/ACVP-Server"
# Release v1.1.0.44, the commit scripts/fetch-slh-dsa-acvp-vectors.py pins.
UPSTREAM_COMMIT = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
UPSTREAM_PATH = "gen-val/json-files/ML-DSA-sigVer-FIPS204/internalProjection.json"
UPSTREAM_SHA256 = "4854f7925098fab1a5d934ad9d18c7173588257fded326749977630d5fe9173a"

PARAMETER_SET = "ML-DSA-65"
OUTPUT = "acvp_ml_dsa_65.json"
FIELDS = ("tcId", "testPassed", "reason", "pk", "context", "message", "signature")

DEFAULT_OUTPUT_DIR = Path(__file__).resolve().parent.parent / "test/data/ml_dsa"


def read_upstream(repo: Path | None) -> bytes:
    if repo is not None:
        return (repo / UPSTREAM_PATH).read_bytes()
    url = (
        f"https://raw.githubusercontent.com/{UPSTREAM_REPO}/"
        f"{UPSTREAM_COMMIT}/{UPSTREAM_PATH}"
    )
    with urllib.request.urlopen(url, timeout=120) as response:
        return response.read()


def keep_group(group: dict) -> bool:
    return (
        group["parameterSet"] == PARAMETER_SET
        and group["signatureInterface"] == "external"
        and group["preHash"] == "pure"
    )


def extract(upstream: dict) -> dict:
    groups = [
        {
            "tgId": group["tgId"],
            "signatureInterface": group["signatureInterface"],
            "tests": [
                {k: test[k] for k in FIELDS if k in test} for test in group["tests"]
            ],
        }
        for group in upstream["testGroups"]
        if keep_group(group)
    ]
    return {
        "source": f"{UPSTREAM_REPO} {UPSTREAM_PATH}",
        "vsId": upstream["vsId"],
        "revision": upstream["revision"],
        "testGroups": groups,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "--repo",
        type=Path,
        help="read the upstream file from this checkout of ACVP-Server "
        "instead of downloading it",
    )
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=DEFAULT_OUTPUT_DIR,
        help="directory to write to or, with --check, to compare "
        "(default: %(default)s)",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="write nothing, and fail if the file is not what would be written",
    )
    args = parser.parse_args()

    raw = read_upstream(args.repo)
    found = hashlib.sha256(raw).hexdigest()
    if found != UPSTREAM_SHA256:
        print(
            f"error: {UPSTREAM_PATH} has SHA-256 {found}, "
            f"expected {UPSTREAM_SHA256}",
            file=sys.stderr,
        )
        return 1

    text = json.dumps(extract(json.loads(raw)), indent=1) + "\n"
    output = args.output_dir / OUTPUT

    if not args.check:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(text)
    elif not output.is_file() or output.read_text() != text:
        print(f"error: {output} does not match {UPSTREAM_PATH}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
