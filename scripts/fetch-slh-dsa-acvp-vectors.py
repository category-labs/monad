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

"""Regenerate the NIST ACVP vectors in test/data/slh_dsa.

Takes the SLH-DSA vectors from NIST's ACVP-Server repository at the commit
pinned below, checks each upstream file against its pinned SHA-256, and
writes the parts category/crypto/slh_dsa_test.cpp reads. Both files keep
only the SLH-DSA-SHA2-128s groups that are not pre-hash, which are the pure
external interface and the internal interface:

    acvp_sha2_128s.json         every test of the signature verification
                                vectors
    acvp_sha2_128s_siggen.json  the tests of the signature generation
                                vectors whose context is 255 bytes, the
                                longest FIPS 205 allows

CLI:
    python3 scripts/fetch-slh-dsa-acvp-vectors.py           # rewrite
    python3 scripts/fetch-slh-dsa-acvp-vectors.py --check   # compare only
    python3 scripts/fetch-slh-dsa-acvp-vectors.py --repo ~/src/ACVP-Server

To take newer upstream files, change UPSTREAM_COMMIT and the two SHA-256
values together, and the commit named in test/data/slh_dsa/README.md with
them. A failed hash check prints the hash it found.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
import urllib.request
from pathlib import Path
from typing import Callable, NamedTuple

UPSTREAM_REPO = "usnistgov/ACVP-Server"
# Release v1.1.0.44.
UPSTREAM_COMMIT = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"

PARAMETER_SET = "SLH-DSA-SHA2-128s"
MAX_CONTEXT_SIZE = 255

DEFAULT_OUTPUT_DIR = (
    Path(__file__).resolve().parent.parent / "test/data/slh_dsa"
)


class Vectors(NamedTuple):
    upstream_path: str
    upstream_sha256: str
    output: str
    # Fields kept of each test, where present. A signature generation test
    # also holds the private key, which verification has no use for.
    fields: tuple[str, ...]
    keep_test: Callable[[dict], bool]


def has_longest_context(test: dict) -> bool:
    return len(test.get("context", "")) == 2 * MAX_CONTEXT_SIZE


VECTORS = (
    Vectors(
        upstream_path=(
            "gen-val/json-files/SLH-DSA-sigVer-FIPS205/"
            "internalProjection.json"
        ),
        upstream_sha256=(
            "fc63f0985992bad1e68d24a74b3eec2b82199b4a94b06ba7195b61c44ec092d0"
        ),
        output="acvp_sha2_128s.json",
        fields=(
            "tcId",
            "testPassed",
            "reason",
            "pk",
            "context",
            "message",
            "signature",
        ),
        keep_test=lambda test: True,
    ),
    Vectors(
        upstream_path=(
            "gen-val/json-files/SLH-DSA-sigGen-FIPS205/"
            "internalProjection.json"
        ),
        upstream_sha256=(
            "88ebee9d9aa95a38cd4ecf6c0bb63668782c3af9a931acbcd6364f86e6693347"
        ),
        output="acvp_sha2_128s_siggen.json",
        fields=("tcId", "pk", "context", "message", "signature"),
        keep_test=has_longest_context,
    ),
)


def read_upstream(vectors: Vectors, repo: Path | None) -> bytes:
    if repo is not None:
        return (repo / vectors.upstream_path).read_bytes()
    url = (
        f"https://raw.githubusercontent.com/{UPSTREAM_REPO}/"
        f"{UPSTREAM_COMMIT}/{vectors.upstream_path}"
    )
    with urllib.request.urlopen(url, timeout=120) as response:
        return response.read()


def extract(vectors: Vectors, upstream: dict) -> dict:
    groups = []
    for group in upstream["testGroups"]:
        if group["parameterSet"] != PARAMETER_SET:
            continue
        if group["preHash"] == "preHash":
            continue
        tests = [
            {k: test[k] for k in vectors.fields if k in test}
            for test in group["tests"]
            if vectors.keep_test(test)
        ]
        if not tests:
            continue
        groups.append(
            {
                "tgId": group["tgId"],
                "signatureInterface": group["signatureInterface"],
                "tests": tests,
            }
        )
    return {
        "source": f"{UPSTREAM_REPO} {vectors.upstream_path}",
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
        help="read the upstream files from this checkout of ACVP-Server "
        "instead of downloading them",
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
        help="write nothing, and fail if a file is not what would be written",
    )
    args = parser.parse_args()

    status = 0
    for vectors in VECTORS:
        raw = read_upstream(vectors, args.repo)
        found = hashlib.sha256(raw).hexdigest()
        if found != vectors.upstream_sha256:
            print(
                f"error: {vectors.upstream_path} has SHA-256 {found}, "
                f"expected {vectors.upstream_sha256}",
                file=sys.stderr,
            )
            status = 1
            continue

        text = json.dumps(extract(vectors, json.loads(raw)), indent=1) + "\n"
        output = args.output_dir / vectors.output

        if not args.check:
            output.write_text(text)
        elif not output.is_file() or output.read_text() != text:
            print(
                f"error: {output} does not match {vectors.upstream_path}",
                file=sys.stderr,
            )
            status = 1

    return status


if __name__ == "__main__":
    sys.exit(main())
