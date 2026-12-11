"""Export FinalCompressed artifacts using the patched, pinned ProofMan CLI."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


PROOFMAN_REVISION = "8db05c95d94d40ddb08547afc6b96d36a541a869"
FINAL = "vadcop_final"
COMPRESSED = "vadcop_final_compressed"
METADATA = (
    f"{FINAL}.verkey.json",
    f"{FINAL}.starkinfo.json",
    f"{FINAL}.verifierinfo.json",
)


def digest(path):
    hasher = hashlib.sha256()
    with path.open("rb") as source:
        while block := source.read(1024 * 1024):
            hasher.update(block)
    return hasher.hexdigest()


def describe(path, root):
    if not path.is_file() or path.stat().st_size == 0:
        raise ValueError(f"missing or empty artifact {path}")
    return {"path": str(path.relative_to(root)), "sha256": digest(path)}


def export(proofman, source, proving_key, output):
    source_revision = subprocess.check_output(
        ["git", "-C", source, "rev-parse", "HEAD"], text=True
    ).strip()
    if source_revision != PROOFMAN_REVISION:
        raise ValueError("ProofMan checkout differs from the pinned frontend revision")
    patch = Path(__file__).resolve().with_name("proofman-frontend-only.patch")
    subprocess.run(["git", "-C", source, "apply", "--check", "--reverse", patch], check=True)
    applied_diff = subprocess.check_output(["git", "-C", source, "diff", "--binary", "HEAD"])

    global_info = proving_key / "pilout.globalInfo.json"
    with global_info.open("rb") as file:
        info = json.load(file)
    if not isinstance(info, dict) or info.get("hash") != "Poseidon2":
        raise ValueError("expected a Poseidon2 proving setup")
    name = info.get("name")
    if not isinstance(name, str) or not re.fullmatch("[a-zA-Z0-9_-]+", name):
        raise ValueError("missing or unexpected proving setup name")

    helpers = source / "setup/circom"
    circom = helpers / "circom"
    verifier = source / "setup/stark-recurser/stark2circom/circom_verifier"
    goldilocks = source / "pil2-stark/src/goldilocks/src"
    env = {
        **os.environ,
        "CIRCOM_HELPERS_DIR": str(helpers),
        "CIRCUITS_GL_PATH": str(verifier / "circuits.gl"),
        "RECURSER_CIRCUITS_COMPRESSED_FINAL_PATH": str(verifier / "helper_circuits"),
        "GOLDILOCKS_SRC_DIR": str(goldilocks),
    }
    circom_version = subprocess.check_output([circom, "--version"], text=True, env=env).strip()
    generator_hash = digest(proofman)
    circom_hash = digest(circom)

    output.mkdir(mode=0o700)
    copied_key = output / "provingKey"
    copied_final = copied_key / name / FINAL
    copied_final.mkdir(parents=True)
    shutil.copyfile(global_info, copied_key / global_info.name)
    for file in METADATA:
        shutil.copyfile(proving_key / name / FINAL / file, copied_final / file)

    subprocess.run(
        [proofman, "setup-compressed-final", "--build-dir", output, "--frontend-only"],
        env=env, check=True,
    )
    files = copied_key / name / COMPRESSED
    artifacts = {
        "generated_verifier": output / "circom" / f"{FINAL}_stark.verifier.circom",
        "generated_template": output / "circom" / f"{COMPRESSED}.circom",
        "generated_cpp": files / f"{COMPRESSED}.cpp",
        "library": files / f"{COMPRESSED}.so",
        "dat": files / f"{COMPRESSED}.dat",
        "r1cs": output / "build" / f"{COMPRESSED}.r1cs",
    }
    descriptions = {name: describe(path, output) for name, path in artifacts.items()}
    inputs = [copied_key / global_info.name, *(copied_final / file for file in METADATA)]
    (output / "proofman-source.diff").write_bytes(applied_diff)
    manifest = {
        "format": "monad-zisk-final-compressed-frontend-v1",
        "hash": "Poseidon2",
        "proofman_revision": source_revision,
        "proofman_frontend_patch_sha256": digest(patch),
        "proofman_source_diff_sha256": hashlib.sha256(applied_diff).hexdigest(),
        "proofman_executable_sha256": generator_hash,
        "circom_executable_sha256": circom_hash,
        "circom_version": circom_version,
        "setup_metadata": [describe(path, output) for path in inputs],
        "artifacts": descriptions,
        **{
            f"{name}_sha256": descriptions[name]["sha256"]
            for name in ("library", "dat", "r1cs")
        },
    }
    (output / "circuit-artifacts.json").write_text(
        json.dumps(manifest, sort_keys=True, indent=2) + "\n", encoding="utf-8"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proofman", type=Path, help="patched proofman-setup executable")
    parser.add_argument("source", type=Path, help="patched, pinned ProofMan checkout")
    parser.add_argument("proving_key", type=Path, help="matching Poseidon2 provingKey directory")
    parser.add_argument("output", type=Path, help="new export directory outside the proving setup")
    args = parser.parse_args()
    try:
        export(*(path.resolve() for path in vars(args).values()))
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"FinalCompressed export: {error}\n")


if __name__ == "__main__":
    main()
