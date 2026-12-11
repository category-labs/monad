"""Generate the private raw witness from a matched FinalCompressed export."""

import argparse
from array import array
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import sys
import tempfile

from ..r1cs_census import GOLDILOCKS, BoundedReader, read_header, read_sections


INPUT_COUNT_SYMBOL = "_Z24get_main_input_signal_nov"
INPUT_START_SYMBOL = "_Z27get_main_input_signal_startv"
INPUT_HASHMAP_SIZE_SYMBOL = "_Z25get_size_of_input_hashmapv"
PUBLIC_WORDS = 69
OUTPUT_WORDS = PUBLIC_WORDS - 1
WORD_BYTES = 8
INPUT_HASH_ENTRY_BYTES = 3 * WORD_BYTES
MUTEXES = 32
MAX_MANIFEST_BYTES = 64 * 1024


def read_metadata(path):
    with path.open("rb") as source:
        contents = source.read(MAX_MANIFEST_BYTES + 1)
    if len(contents) > MAX_MANIFEST_BYTES:
        raise ValueError("metadata file is too large")
    metadata = json.loads(contents)
    if not isinstance(metadata, dict):
        raise ValueError("expected a metadata object")
    return metadata


def expected_digest(metadata, key):
    value = metadata.get(key)
    if not isinstance(value, str) or not re.fullmatch("[0-9a-f]{64}", value):
        raise ValueError(f"missing or invalid {key}")
    return value


def check_artifacts(manifest_path, artifacts):
    manifest = read_metadata(manifest_path)
    for name, path in artifacts.items():
        expected = expected_digest(manifest, f"{name}_sha256")
        digest = hashlib.sha256()
        with path.open("rb") as source:
            while block := source.read(1024 * 1024):
                digest.update(block)
        if digest.hexdigest() != expected:
            raise ValueError(f"{name} SHA-256 differs from artifact manifest")


def read_r1cs_header(path):
    with path.open("rb") as source:
        sections = read_sections(source)
        if len(sections) != 5:
            raise ValueError("expected the five-section FinalCompressed R1CS export")
        start, size = sections[1]
        header = read_header(BoundedReader(source, start, size, "R1CS header"))
    if header["public_output_count"] != OUTPUT_WORDS or header["public_input_count"] != 0:
        raise ValueError("unexpected FinalCompressed public-wire layout")
    return header, sections[3]


def locate_leaf_flag(dat_path, r1cs_path, map_section, wire_count, hashmap_size, input_start):
    """Cross-check the compiler's witness map and find the first input signal."""
    dat_offset = hashmap_size * INPUT_HASH_ENTRY_BYTES
    r1cs_offset, map_bytes = map_section
    if map_bytes != wire_count * WORD_BYTES:
        raise ValueError("R1CS wire-to-label map length differs from the witness size")
    flag_wires = []
    with dat_path.open("rb") as dat, r1cs_path.open("rb") as r1cs:
        if dat_offset + map_bytes > os.fstat(dat.fileno()).st_size:
            raise ValueError("Circom witness-to-signal map extends beyond the data file")
        dat.seek(dat_offset)
        r1cs.seek(r1cs_offset)
        for wire_start in range(0, wire_count, 4096):
            chunk_bytes = min(wire_count - wire_start, 4096) * WORD_BYTES
            signals = dat.read(chunk_bytes)
            labels = r1cs.read(chunk_bytes)
            if len(signals) != chunk_bytes or signals != labels:
                raise ValueError("Circom witness-to-signal map differs from the R1CS wire-to-label map")
            for index, (signal,) in enumerate(struct.iter_unpack("<Q", signals)):
                if signal == input_start:
                    flag_wires.append(wire_start + index)
    return flag_wires


def read_generator_input(path, count, receipt_path):
    receipt = read_metadata(receipt_path)
    if (
        receipt.get("cryptographic_verification") is not True
        or receipt.get("stage") != "VadcopFinal"
        or receipt.get("hash") != "Poseidon2"
        or receipt.get("leaf_flag") != 1
        or receipt.get("public_words") != PUBLIC_WORDS
        or receipt.get("stark_words") != count - PUBLIC_WORDS
    ):
        raise ValueError("verification receipt has an unexpected proof profile or word count")
    expected = expected_digest(receipt, "private_generator_input_sha256")
    size = count * WORD_BYTES
    with path.open("rb") as source:
        if os.fstat(source.fileno()).st_size != size:
            raise ValueError(f"generator input must contain exactly {count} u64 words")
        data = source.read(size + 1)
    if len(data) != size:
        raise ValueError(f"generator input must contain exactly {count} u64 words")
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError("generator input SHA-256 differs from verification receipt")
    words = array("Q")
    words.frombytes(data)
    if any(word >= GOLDILOCKS for word in words):
        raise ValueError("generator input contains a noncanonical Goldilocks word")
    if words[0] != 1:
        raise ValueError("generator input must declare a single-program leaf")
    return words


def function(library, name, restype, *argtypes):
    try:
        entry = getattr(library, name)
    except AttributeError as error:
        raise ValueError(f"witness library is missing {name}") from error
    entry.restype = restype
    entry.argtypes = argtypes
    return entry


def write_witness(path, witness):
    # Write the complete private file before making it visible at its final path.
    with tempfile.NamedTemporaryFile(dir=path.parent) as output:
        output.write(memoryview(witness).cast("B"))
        output.flush()
        os.link(output.name, path)


def generate(library_path, dat_path, r1cs_path, manifest, receipt, input_path, output_path):
    if sys.platform != "linux" or sys.byteorder != "little" or array("Q").itemsize != WORD_BYTES:
        raise ValueError("the runner requires a little-endian Linux host")
    check_artifacts(manifest, {"library": library_path, "dat": dat_path, "r1cs": r1cs_path})
    header, map_section = read_r1cs_header(r1cs_path)
    library = ctypes.CDLL(str(library_path.resolve()))
    word = ctypes.c_uint64
    get_input_size = function(library, INPUT_COUNT_SYMBOL, ctypes.c_uint)
    get_input_start = function(library, INPUT_START_SYMBOL, ctypes.c_uint)
    get_input_hashmap_size = function(library, INPUT_HASHMAP_SIZE_SYMBOL, ctypes.c_uint)
    get_witness_size = function(library, "getSizeWitness", word)
    init_circuit = function(library, "initCircuit", ctypes.c_void_p, ctypes.c_char_p)
    get_witness = function(
        library, "getWitness", ctypes.c_int64,
        ctypes.POINTER(word), ctypes.c_void_p, ctypes.c_void_p, word,
    )
    free_circuit = function(library, "freeCircuit", None, ctypes.c_void_p)

    input_count = get_input_size()
    wire_count = get_witness_size()
    if input_count <= PUBLIC_WORDS:
        raise ValueError("witness library input omits the STARK proof words")
    if wire_count != header["wire_count"]:
        raise ValueError("witness library size differs from R1CS wire count")
    input_start = get_input_start()
    flag_wires = locate_leaf_flag(
        dat_path, r1cs_path, map_section, wire_count,
        get_input_hashmap_size(), input_start,
    )
    words = read_generator_input(input_path, input_count, receipt)
    input_buffer = (word * input_count).from_buffer(words)
    witness = (word * wire_count)()
    circuit = init_circuit(os.fsencode(dat_path))
    if not circuit:
        raise ValueError("failed to initialize the witness circuit")
    try:
        status = get_witness(input_buffer, circuit, witness, MUTEXES)
    finally:
        free_circuit(circuit)
    if status != 0:
        raise ValueError(f"witness generation failed with status {status}")
    if witness[0] != 1:
        raise ValueError("raw witness constant wire is not 1")
    if witness[1:PUBLIC_WORDS] != list(words[1:PUBLIC_WORDS]):
        raise ValueError("raw witness public outputs differ from the generator input")
    if any(witness[wire] != 1 for wire in flag_wires):
        raise ValueError("raw witness leaf flag wire is not 1")
    # The Goldilocks helpers may leave a private wire in a lazy representation
    # (Fr_neg(0) returns p). A u64 holds at most one extra copy of p.
    normalized_private_wires = 0
    for index in range(PUBLIC_WORDS, wire_count):
        value = witness[index]
        if value >= GOLDILOCKS:
            witness[index] = value - GOLDILOCKS
            normalized_private_wires += 1
    write_witness(output_path, witness)
    return {
        "wire_count": wire_count,
        "input_words": input_count,
        "public_output_count": OUTPUT_WORDS,
        "leaf_flag_signal_label": input_start,
        "leaf_flag_wires": flag_wires,
        "normalized_private_wires": normalized_private_wires,
        "semantic_validation": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path, help="trusted witness shared library")
    parser.add_argument("dat", type=Path, help="matching Circom .dat file")
    parser.add_argument("r1cs", type=Path, help="matching extended Goldilocks R1CS")
    parser.add_argument("manifest", type=Path, help="trusted circuit artifact hashes")
    parser.add_argument("receipt", type=Path, help="private receipt from verified extraction")
    parser.add_argument("generator_input", type=Path, help="private input from verified extraction")
    parser.add_argument("raw_witness", type=Path, help="new raw witness file in the private cache")
    args = parser.parse_args()
    try:
        report = generate(
            args.library, args.dat, args.r1cs, args.manifest, args.receipt,
            args.generator_input, args.raw_witness,
        )
    except (OSError, ValueError) as error:
        parser.exit(1, f"raw witness: {error}\n")
    print(json.dumps(report, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
