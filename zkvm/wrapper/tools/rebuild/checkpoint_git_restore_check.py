"""Check an isolated Git restore against the preserved source bytes and gate."""
import argparse
import json
import os
from pathlib import Path
import sys

sys.dont_write_bytecode = True
os.environ["GIT_OPTIONAL_LOCKS"] = "0"
from monad_fixture import check_source
from wrapper_receipts import copy_verified, json_new, outside_git, sha


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, required=True)
    parser.add_argument("--source-manifest", type=Path, required=True)
    parser.add_argument("--git-verification", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    checkout = args.checkout.resolve(strict=True)
    expected = json.loads(args.source_manifest.read_text())
    seen = set()
    for directory, children, files in os.walk(checkout, followlinks=False):
        children[:] = [name for name in children if name != ".git"]
        for name in [*children, *files]:
            path = Path(directory) / name
            if name == ".git" or not (path.is_file() or path.is_symlink()):
                continue
            seen.add(path.relative_to(checkout).as_posix())
    if seen != {item["path"] for item in expected}:
        raise ValueError("restored source file inventory differs from archived initialized source")
    for item in expected:
        path = checkout / item["path"]
        if item["kind"] == "symlink":
            valid = path.is_symlink() and os.readlink(path) == item["target"]
        else:
            valid = not path.is_symlink() and path.stat().st_size == item["bytes"] and sha(path) == item["sha256"]
        if not valid or (path.lstat().st_mode & 0o111) != (item["mode"] & 0o111):
            raise ValueError(f"restored source content or executable mode differs: {item['path']}")
    check_source(checkout)
    output = outside_git(args.output)
    output.mkdir(parents=True, mode=0o700)
    for name in ["checkpoint_git_restore_check.py", "monad_fixture.py", "wrapper_receipts.py"]:
        copy_verified(Path(__file__).with_name(name), output / name)
    verified = json.loads((args.git_verification / "verification.json").read_text())
    if verified["checkout"] != str(checkout) or not verified["all_recursive_submodule_pins_match"]:
        raise ValueError("Git verification receipt refers to another checkout")
    log_records = []
    for path in sorted(args.git_verification.iterdir()):
        if path.is_file():
            log_records.append({"name": path.name, **copy_verified(path, output / "git-fsck-logs" / path.name)})
    json_new(output / "receipt.json", {
        "format": "offline-monad-source-gate-v1", "checkout": str(checkout),
        "source_manifest_sha256": sha(args.source_manifest), "source_files_and_links_checked": len(expected),
        "all_file_contents_and_executable_modes_match": True, "monad_fixture_check_source_passed": True,
        "check_source_implementation_sha256": sha(output / "monad_fixture.py"),
        "git_verification_sha256": sha(args.git_verification / "verification.json"),
        "git_logs": log_records, "network_access_used": False,
    })
    print(json.dumps({"source_files_checked": len(expected), "check_source_passed": True,
                      "receipt": str(output / "receipt.json"), "receipt_sha256": sha(output / "receipt.json")}))


if __name__ == "__main__":
    main()
