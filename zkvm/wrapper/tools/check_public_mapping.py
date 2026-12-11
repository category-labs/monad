"""Check the public ABI of one uncompressed VadcopFinal L2 leaf.

Supply the raw 209-byte statement, the 69 public Goldilocks words extracted
via the pinned SDK, and the independently pinned 4-word program key.
Both word files contain consecutive little-endian u64 values. The public
vector has no count prefix or proof data. This check does not verify a proof.
"""

import argparse
import json
from pathlib import Path
import struct


GOLDILOCKS = 0xFFFFFFFF00000001
STATEMENT_BYTES = 209
OUTPUT_WORDS = struct.Struct("<64I")
PROGRAM_KEY_WORDS = struct.Struct("<4Q")
PUBLIC_WORDS = struct.Struct("<69Q")


class MappingError(ValueError):
    """The supplied public ABI bytes do not match the expected mapping."""


def require_size(data, expected, label):
    if len(data) != expected:
        raise MappingError(f"{label} must contain exactly {expected} bytes")


def decode_words(data, layout, label):
    require_size(data, layout.size, label)
    words = layout.unpack(data)
    for index, word in enumerate(words):
        if word >= GOLDILOCKS:
            raise MappingError(f"{label} word {index} is outside Goldilocks")
    return words


def check_public_mapping(statement, publics, expected_program_key):
    """Compare the extracted public vector with independent public inputs."""
    require_size(statement, STATEMENT_BYTES, "L2 statement")
    public_words = decode_words(publics, PUBLIC_WORDS, "public vector")
    program_key = decode_words(
        expected_program_key, PROGRAM_KEY_WORDS, "expected program key"
    )
    if public_words[0] != 1:
        raise MappingError("public vector must declare a single-program leaf (flag 1)")
    if public_words[1:5] != program_key:
        raise MappingError("public vector differs from the expected program key")
    output_words = OUTPUT_WORDS.unpack(statement.ljust(OUTPUT_WORDS.size, b"\0"))
    for index, (actual, expected) in enumerate(zip(public_words[5:], output_words)):
        if actual != expected:
            raise MappingError(f"public output slot {index} differs from the L2 statement")

    return {
        "public_mapping_matches": True,
        "cryptographic_verification": False,
        "statement_bytes": STATEMENT_BYTES,
        "leaf_flag": 1,
        "program_key_words": 4,
        "output_words": 64,
        "public_words": 69,
    }


def read_input(path, size):
    with path.open("rb") as source:
        return source.read(size + 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("statement", type=Path, help="raw 209-byte L2 statement")
    parser.add_argument("publics", type=Path, help="extracted 69-word public vector")
    parser.add_argument("expected_program_key", type=Path, help="independent 4-word key")
    args = parser.parse_args()
    try:
        report = check_public_mapping(
            read_input(args.statement, STATEMENT_BYTES),
            read_input(args.publics, PUBLIC_WORDS.size),
            read_input(args.expected_program_key, PROGRAM_KEY_WORDS.size),
        )
    except (OSError, MappingError) as error:
        parser.exit(1, f"public mapping check: {error}\n")
    print(json.dumps(report, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
