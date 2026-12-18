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

"""Regenerate the NIST ACVP and Wycheproof vectors in test/data/ml_dsa.

Takes the ML-DSA vectors from NIST's ACVP-Server repository and from C2SP's
Wycheproof repository at the commits pinned below, checks each upstream file
against its pinned SHA-256, and writes the parts
category/crypto/ml_dsa_test.cpp reads. The ACVP files keep only the groups
that sign through the pure external interface without an external mu, the
only one ml_dsa.hpp offers:

    acvp_sigver.json                    every test of those groups of the
                                        signature verification vectors
    acvp_siggen.json                    the tests of those groups of the
                                        signature generation vectors whose
                                        context is 255 bytes, the longest
                                        FIPS 204 allows
    wycheproof_mldsa_{44,65,87}_verify.json
                                        every Wycheproof verification test,
                                        without the DER encodings of the
                                        public keys

CLI:
    python3 scripts/fetch-ml-dsa-vectors.py           # rewrite
    python3 scripts/fetch-ml-dsa-vectors.py --check   # compare only

To take newer upstream files, change the commit and the SHA-256 values of a
repository together, and the commit named in test/data/ml_dsa/README.md with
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

ACVP_REPO = "usnistgov/ACVP-Server"
# Release v1.1.0.44.
ACVP_COMMIT = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"

WYCHEPROOF_REPO = "C2SP/wycheproof"
WYCHEPROOF_COMMIT = "cb2308fa39a7451e03405ef4796d62dc9924d82d"

MAX_CONTEXT_SIZE = 255

DEFAULT_OUTPUT_DIR = Path(__file__).resolve().parent.parent / "test/data/ml_dsa"


def is_pure_external(group: dict) -> bool:
    return (
        group["signatureInterface"] == "external"
        and group["preHash"] == "pure"
        and not group["externalMu"]
    )


def extract_acvp(
    upstream: dict,
    path: str,
    group_fields: tuple[str, ...],
    test_fields: tuple[str, ...],
    keep_test: Callable[[dict], bool],
) -> dict:
    groups = []
    for group in upstream["testGroups"]:
        if not is_pure_external(group):
            continue
        tests = [
            {k: test[k] for k in test_fields}
            for test in group["tests"]
            if keep_test(test)
        ]
        if tests:
            groups.append(
                {k: group[k] for k in group_fields} | {"tests": tests}
            )
    return {
        "source": f"{ACVP_REPO} {path}",
        "vsId": upstream["vsId"],
        "revision": upstream["revision"],
        "testGroups": groups,
    }


def extract_acvp_sigver(upstream: dict, path: str) -> dict:
    return extract_acvp(
        upstream,
        path,
        ("tgId", "parameterSet"),
        (
            "tcId",
            "testPassed",
            "reason",
            "pk",
            "context",
            "message",
            "signature",
        ),
        lambda test: True,
    )


def extract_acvp_siggen(upstream: dict, path: str) -> dict:
    # A signature generation test also holds the private key and, unless it
    # is deterministic, the signing randomness, which verification has no
    # use for
    return extract_acvp(
        upstream,
        path,
        ("tgId", "parameterSet", "deterministic"),
        ("tcId", "pk", "context", "message", "signature"),
        lambda test: len(test["context"]) == 2 * MAX_CONTEXT_SIZE,
    )


def extract_wycheproof(upstream: dict, path: str) -> dict:
    fields = ("tcId", "comment", "flags", "msg", "ctx", "sig", "result")
    return {
        "source": f"{WYCHEPROOF_REPO} {path}",
        "algorithm": upstream["algorithm"],
        "numberOfTests": upstream["numberOfTests"],
        "testGroups": [
            {
                "publicKey": group["publicKey"],
                "tests": [
                    {k: test[k] for k in fields if k in test}
                    for test in group["tests"]
                ],
            }
            for group in upstream["testGroups"]
        ],
    }


class Vectors(NamedTuple):
    repo: str
    commit: str
    upstream_path: str
    upstream_sha256: str
    output: str
    extract: Callable[[dict, str], dict]


def wycheproof(parameter_set: int, upstream_sha256: str) -> Vectors:
    name = f"mldsa_{parameter_set}_verify"
    return Vectors(
        repo=WYCHEPROOF_REPO,
        commit=WYCHEPROOF_COMMIT,
        upstream_path=f"testvectors_v1/{name}_test.json",
        upstream_sha256=upstream_sha256,
        output=f"wycheproof_{name}.json",
        extract=extract_wycheproof,
    )


VECTORS = (
    Vectors(
        repo=ACVP_REPO,
        commit=ACVP_COMMIT,
        upstream_path=(
            "gen-val/json-files/ML-DSA-sigVer-FIPS204/internalProjection.json"
        ),
        upstream_sha256=(
            "4854f7925098fab1a5d934ad9d18c7173588257fded326749977630d5fe9173a"
        ),
        output="acvp_sigver.json",
        extract=extract_acvp_sigver,
    ),
    Vectors(
        repo=ACVP_REPO,
        commit=ACVP_COMMIT,
        upstream_path=(
            "gen-val/json-files/ML-DSA-sigGen-FIPS204/internalProjection.json"
        ),
        upstream_sha256=(
            "ba88872cab864233a00a440bd8702fc6592ab28c46f556d608c82e36a6b0d3b6"
        ),
        output="acvp_siggen.json",
        extract=extract_acvp_siggen,
    ),
    wycheproof(
        44, "f70759c95146ff3057ae9708438f6e8d25ba822e3af11d2e87bb20d9a9c39d0e"
    ),
    wycheproof(
        65, "1ca235f61928421a173a171780beb00264ae9155dc33c52a11e1766cc7979034"
    ),
    wycheproof(
        87, "54adffe10f6dad7941ffd97f77ad4e5c85cb3a54d44cf5ce1c95cb1757b9ba14"
    ),
)


def read_upstream(vectors: Vectors) -> bytes:
    url = (
        f"https://raw.githubusercontent.com/{vectors.repo}/"
        f"{vectors.commit}/{vectors.upstream_path}"
    )
    with urllib.request.urlopen(url, timeout=120) as response:
        return response.read()


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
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
        raw = read_upstream(vectors)
        found = hashlib.sha256(raw).hexdigest()
        if found != vectors.upstream_sha256:
            print(
                f"error: {vectors.repo} {vectors.upstream_path} has SHA-256 "
                f"{found}, expected {vectors.upstream_sha256}",
                file=sys.stderr,
            )
            status = 1
            continue

        extracted = vectors.extract(json.loads(raw), vectors.upstream_path)
        text = json.dumps(extracted, indent=1) + "\n"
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
