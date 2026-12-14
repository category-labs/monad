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

"""Generate the type 0x40 FLEX_AUTH vectors in test/data/monad_type40_flex_vectors.json.

The vectors are independent of the code they test: keys, signatures and
keccak256 come from the OpenSSL command line, version 3.5 or later, which has
ML-DSA-65, SLH-DSA-SHA2-128s and KECCAK-256, and this script writes the RLP
itself. Keys come from fixed seeds and signing is deterministic, so the output
is reproducible.

    vectors   valid transactions: for each scheme a transfer, a contract
              creation, and a call with an access list
    invalid   transactions that one rule rejects, with the stage that rejects
              them: decode, validation or authentication

The C++ tests in category/execution and the Rust tests in monad-transaction,
monad-flex-auth and monad-exec-events read the file.

CLI:
    python3 scripts/fixtures/generate-flex-auth-vectors.py           # rewrite
    python3 scripts/fixtures/generate-flex-auth-vectors.py --check   # compare
    OPENSSL=/path/to/openssl python3 scripts/fixtures/generate-flex-auth-vectors.py
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / "test" / "data" / "monad_type40_flex_vectors.json"

CHAIN_ID = 20143  # MONAD_DEVNET_CHAIN_ID
OTHER_CHAIN_ID = 143
FEES = (2_000_000_000, 50_000_000_000)
RECIPIENT = bytes.fromhex("11" * 20)
INIT_CODE = bytes.fromhex("602a60005260206000f3")
CALL_DATA = bytes.fromhex("a9059cbb" + "00" * 12 + "11" * 20 + "00" * 31 + "64")
ACCESS_LIST = [(bytes.fromhex("22" * 20), [bytes(32), bytes(31) + b"\x01"])]
SYSTEM_SENDER = bytes.fromhex("6f49a8f621353f12378d0046e7d7e4b9b249dc9e")

# name -> (scheme_id, OpenSSL algorithm, key length, signature length, seed)
SCHEMES = {
    "ml-dsa-65": (0x01, "ML-DSA-65", 1952, 3309, "11" * 32),
    "slh-dsa-sha2-128s": (0x02, "SLH-DSA-SHA2-128s", 32, 7856, "22" * 48),
}

OPENSSL = os.environ.get("OPENSSL", "openssl")


def openssl(*args: str, data: bytes | None = None) -> bytes:
    return subprocess.run(
        [OPENSSL, *args], input=data, check=True, capture_output=True
    ).stdout


def check_openssl() -> None:
    version = openssl("version").decode()
    match = re.match(r"OpenSSL (\d+)\.(\d+)", version)
    if not match or (int(match[1]), int(match[2])) < (3, 5):
        sys.exit(
            f"needs OpenSSL 3.5 or later, found {version.strip()!r}; "
            "set OPENSSL to its path"
        )


def keccak256(data: bytes) -> bytes:
    return openssl("dgst", "-keccak-256", "-binary", data=data)


def rlp_length(length: int, offset: int) -> bytes:
    if length < 56:
        return bytes([offset + length])
    encoded = length.to_bytes((length.bit_length() + 7) // 8, "big")
    return bytes([offset + 55 + len(encoded)]) + encoded


def rlp_bytes(value: bytes) -> bytes:
    if len(value) == 1 and value[0] < 0x80:
        return value
    return rlp_length(len(value), 0x80) + value


def rlp_uint(value: int) -> bytes:
    return rlp_bytes(value.to_bytes((value.bit_length() + 7) // 8, "big"))


def rlp_list(items: list[bytes]) -> bytes:
    payload = b"".join(items)
    return rlp_length(len(payload), 0xC0) + payload


def entry(key: int, value: bytes) -> bytes:
    return rlp_list([rlp_uint(key), value])


def address(scheme_id: int, pp: bytes) -> bytes:
    return keccak256(bytes([scheme_id]) + pp)[12:]


class Key:
    def __init__(self, workdir: Path, name: str) -> None:
        scheme_id, algorithm, pp_len, sig_len, seed = SCHEMES[name]
        self.scheme_id = scheme_id
        self.sig_len = sig_len
        self.workdir = workdir
        self.pem = workdir / f"{name}.pem"
        openssl(
            "genpkey", "-algorithm", algorithm,
            "-pkeyopt", f"hexseed:{seed}", "-out", str(self.pem),
        )
        der = openssl("pkey", "-in", str(self.pem), "-pubout", "-outform", "DER")
        # The SubjectPublicKeyInfo ends with the raw FIPS 204 or 205 key
        self.pp = der[-pp_len:]
        self.address = address(scheme_id, self.pp)

    def sign(self, digest: bytes) -> bytes:
        message = self.workdir / "message.bin"
        message.write_bytes(digest)
        signature = openssl(
            "pkeyutl", "-sign", "-rawin", "-inkey", str(self.pem),
            "-in", str(message), "-pkeyopt", "deterministic:1",
        )
        assert len(signature) == self.sig_len
        signature_file = self.workdir / "signature.bin"
        signature_file.write_bytes(signature)
        openssl(
            "pkeyutl", "-verify", "-rawin", "-inkey", str(self.pem),
            "-in", str(message), "-sigfile", str(signature_file),
        )
        return signature


def features(
    *, nonce: int, gas: int, dest: bytes, value: int, data: bytes,
    access_list, auth, sender: bytes | None, ecdsa=None,
) -> list[bytes]:
    out = [
        entry(0x01, rlp_uint(nonce)),
        entry(0x02, rlp_uint(gas)),
        entry(0x03, rlp_list([
            entry(0x08, rlp_bytes(dest)),
            entry(0x09, rlp_uint(value)),
            entry(0x0A, rlp_bytes(data)),
        ])),
    ]
    if access_list is not None:
        out.append(entry(0x04, rlp_list([
            rlp_list([rlp_bytes(a), rlp_list([rlp_bytes(k) for k in keys])])
            for a, keys in access_list
        ])))
    if ecdsa is not None:
        out.append(entry(0x06, rlp_list([rlp_uint(v) for v in ecdsa])))
    out.append(entry(0x07, rlp_list([rlp_uint(FEES[0]), rlp_uint(FEES[1])])))
    if auth is not None:
        scheme_id, pp, auth_data = auth
        out.append(entry(0x0B, rlp_list(
            [rlp_uint(scheme_id), rlp_bytes(pp), rlp_bytes(auth_data)])))
    if sender is not None:
        out.append(entry(0x0C, rlp_bytes(sender)))
    return out


def encode(chain_id: int, feature_list: list[bytes], submission: bool) -> bytes:
    fields = [rlp_uint(chain_id), rlp_list(feature_list)]
    if submission:
        fields.append(rlp_list([]))
    return b"\x40" + rlp_list(fields)


def signed(
    key: Key, fields: dict, *, scheme_id: int | None = None,
    sender: bytes | None = b"", ecdsa=None, signing_chain_id: int = CHAIN_ID,
) -> dict:
    """Sign over the transaction with `auth_data` emptied, then fill it in."""
    scheme_id = key.scheme_id if scheme_id is None else scheme_id
    if sender == b"":
        sender = address(scheme_id, key.pp)
    unsigned = features(
        **fields, auth=(scheme_id, key.pp, b""), sender=sender, ecdsa=ecdsa)
    payload = encode(signing_chain_id, unsigned, False)
    digest = keccak256(payload)
    final = features(
        **fields, auth=(scheme_id, key.pp, key.sign(digest)), sender=sender,
        ecdsa=ecdsa)
    canonical = encode(CHAIN_ID, final, False)
    return {
        "scheme": scheme_id,
        "pp": "0x" + key.pp.hex(),
        "sender": None if sender is None else "0x" + sender.hex(),
        "signingPayload": "0x" + payload.hex(),
        "signingHash": "0x" + digest.hex(),
        "canonical": "0x" + canonical.hex(),
        "hash": "0x" + keccak256(canonical).hex(),
        "submission": "0x" + encode(CHAIN_ID, final, True).hex(),
    }


def generate() -> str:
    with tempfile.TemporaryDirectory() as tmp:
        keys = {name: Key(Path(tmp), name) for name in SCHEMES}
        cases = {
            "transfer": dict(nonce=7, gas=21_000, dest=RECIPIENT,
                             value=10**18, data=b"", access_list=None),
            "creation": dict(nonce=8, gas=200_000, dest=b"", value=0,
                             data=INIT_CODE, access_list=None),
            "access-list": dict(nonce=9, gas=200_000, dest=RECIPIENT, value=0,
                                data=CALL_DATA, access_list=ACCESS_LIST),
        }
        vectors = [
            {"name": f"{name}-{case}", **signed(key, fields)}
            for name, key in keys.items()
            for case, fields in cases.items()
        ]
        ml_dsa = keys["ml-dsa-65"]
        transfer = cases["transfer"]
        invalid = [
            {"name": "wrong-sender", "stage": "authentication",
             "rule": "SENDER is not the address of the key",
             **signed(ml_dsa, transfer,
                      sender=keys["slh-dsa-sha2-128s"].address)},
            {"name": "system-sender", "stage": "authentication",
             "rule": "SENDER is the system sender, not the address of the key",
             **signed(ml_dsa, transfer, sender=SYSTEM_SENDER)},
            {"name": "other-chain", "stage": "authentication",
             "rule": "the signature covers another chain ID",
             **signed(ml_dsa, transfer, signing_chain_id=OTHER_CHAIN_ID)},
            {"name": "inactive-scheme", "stage": "validation",
             "rule": "scheme 0x03 is not active",
             **signed(ml_dsa, transfer, scheme_id=0x03)},
            {"name": "scheme-key-mismatch", "stage": "validation",
             "rule": "an ML-DSA-65 key and signature named as SLH-DSA-SHA2-128s",
             **signed(ml_dsa, transfer, scheme_id=0x02)},
            {"name": "ecdsa-and-flex", "stage": "decode",
             "rule": "the ECDSA signature and FLEX_AUTH together",
             **signed(ml_dsa, transfer, ecdsa=(0, 1, 1))},
            {"name": "flex-without-sender", "stage": "decode",
             "rule": "FLEX_AUTH without SENDER",
             **signed(ml_dsa, transfer, sender=None)},
        ]
    document = {
        "source": "scripts/fixtures/generate-flex-auth-vectors.py, OpenSSL 3.5 or later",
        "chainId": CHAIN_ID,
        "vectors": vectors,
        "invalid": invalid,
    }
    return json.dumps(document, indent=2) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--check", action="store_true",
        help="compare with the committed file instead of rewriting it")
    args = parser.parse_args()
    check_openssl()
    text = generate()
    if args.check:
        if OUTPUT.read_text() != text:
            sys.exit(f"{OUTPUT.relative_to(ROOT)} differs from its generator")
        print(f"{OUTPUT.relative_to(ROOT)} matches")
        return
    OUTPUT.write_text(text)
    print(f"wrote {OUTPUT.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
