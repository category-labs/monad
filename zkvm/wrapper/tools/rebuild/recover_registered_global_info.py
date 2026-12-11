"""Recover the exact registered public globalInfo bytes from retained metadata.

This is not a new registration or a generated setup. Both input and output are
SHA-256 pinned. Two public fields differ; all AIR rows and compressor flags are
unchanged. No witness, proof, setup generation, or private content is involved.
"""
import argparse
from pathlib import Path
import hashlib
import json
import os
import sys

sys.dont_write_bytecode = True
from wrapper_receipts import copy_verified, json_new, outside_git, sha

SOURCE = "7a9d6a3fe780eacde92d90ef8fded8c252f5c378f709613f4389be28a6f5f4f3"
TARGET = "e10f950dcbc8c951e32fb365c1ad0d5b4849b37196560b5411d876242165c1d0"


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--public-metadata", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    source = args.public_metadata.resolve(strict=True)
    if source.stat().st_size > 1024 * 1024 or sha(source) != SOURCE:
        raise ValueError("retained public metadata differs from its recorded digest")
    original = source.read_bytes()
    candidate = original
    for before, after in [(b'"hash": "Poseidon1"', b'"hash": "Poseidon2"'),
                          (b'"hasCompressedFinal": true', b'"hasCompressedFinal": false')]:
        if candidate.count(before) != 1:
            raise ValueError("expected a unique original field")
        candidate = candidate.replace(before, after)
    if hashlib.sha256(candidate).hexdigest() != TARGET:
        raise ValueError("two-field reconstruction differs from original registered digest")
    value = json.loads(candidate)
    airs = [air for group in value["airs"] for air in group]
    base = len(airs)
    compressors = sum(bool(air.get("hasCompressor")) for air in airs)
    trees = 2 * base + compressors + len(value["air_groups"]) + 1
    if (base, compressors, trees, trees - base) != (54, 24, 134, 80):
        raise ValueError("recovered setup geometry differs from original acceptance counts")
    output = outside_git(args.output)
    output.mkdir(parents=True, mode=0o700)
    target = output / "pilout.globalInfo.json"
    with target.open("xb") as stream:
        stream.write(candidate)
        stream.flush()
        os.fsync(stream.fileno())
    if sha(target) != TARGET:
        raise ValueError("reconstructed file failed read-back digest")
    copy_verified(source, output / "source-public-globalInfo.json")
    copy_verified(Path(__file__).resolve(), output / Path(__file__).name)
    json_new(output / "receipt.json", {
        "format": "original-registered-globalinfo-recovery-v1", "source_sha256": SOURCE,
        "original_registered_sha256": TARGET, "candidate_read_back_sha256": sha(target),
        "exact_original_digest_match": True, "changes": {"hash": ["Poseidon1", "Poseidon2"],
        "hasCompressedFinal": [True, False]}, "setupVersion": value["setupVersion"],
        "air_count": base, "compressor_count": compressors, "cpu_tree_count": trees,
        "witness_library_count": trees - base, "other_bytes_unchanged": True,
        "source_recipe_sha256": sha(output / Path(__file__).name), "off_machine_backup": False,
    })
    print(json.dumps({"output": str(target), "sha256": TARGET, "trees": trees,
                      "witness_libraries": trees - base, "hasCompressedFinal": False}))


if __name__ == "__main__":
    main()
