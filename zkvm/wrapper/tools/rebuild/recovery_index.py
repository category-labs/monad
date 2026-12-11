"""Index quiescent private recovery artifacts; do not copy or infer pipeline success.

The operator must stop all writers before invoking this tool. Every regular file
is streamed twice, and directory entries/symlink targets are compared on the
second walk. This detects ordinary changes; it is not an atomic filesystem
snapshot, a proof verification, or an off-machine backup.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import re
import stat
import sys
import time

sys.dont_write_bytecode = True
from wrapper_receipts import copy_verified, json_new, outside_git, sha


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def reject_constant(value):
    raise ValueError(f"non-finite JSON number: {value}")


def parse_json(data):
    return json.loads(data, object_pairs_hook=unique_object, parse_constant=reject_constant)


def small_json(path):
    if not stat.S_ISREG(path.lstat().st_mode):
        raise ValueError(f"receipt/config must be a regular file: {path}")
    with path.open("rb") as stream:
        data = stream.read(8 * 1024 * 1024 + 1)
    if len(data) > 8 * 1024 * 1024:
        raise ValueError(f"receipt/config exceeds 8 MiB: {path}")
    return parse_json(data), data


def fingerprint(info):
    return (info.st_dev, info.st_ino, info.st_mode, info.st_size,
            info.st_mtime_ns, info.st_ctime_ns)


def record(path, root, label):
    before = path.lstat()
    if (getattr(before, "st_file_attributes", 0) & getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 0)
            and not stat.S_ISLNK(before.st_mode)):
        raise ValueError(f"unsupported non-symlink reparse point: {path}")
    item = {"root": label, "path": str(path), "relative_path": path.relative_to(root).as_posix(),
            "bytes": before.st_size, "mode": stat.S_IMODE(before.st_mode),
            "mtime_ns": before.st_mtime_ns, "ctime_ns": before.st_ctime_ns,
            "device": before.st_dev, "inode": before.st_ino}
    if stat.S_ISLNK(before.st_mode):
        target = os.readlink(path)
        item.update(kind="symlink", target=target,
                    sha256=hashlib.sha256(os.fsencode(target)).hexdigest(),
                    hash_scope="symlink target text encoded using os.fsencode; referent not followed")
    elif stat.S_ISREG(before.st_mode):
        # Bind the opened descriptor to the lstat result before reading. The
        # O_NOFOLLOW guard is used where provided by the host OS.
        fd = os.open(path, os.O_RDONLY | getattr(os, "O_BINARY", 0) | getattr(os, "O_NOFOLLOW", 0))
        with os.fdopen(fd, "rb") as stream:
            if fingerprint(os.fstat(stream.fileno())) != fingerprint(before):
                raise ValueError(f"file replaced before hashing: {path}")
            content_hash = hashlib.file_digest(stream, "sha256").hexdigest()
            if fingerprint(os.fstat(stream.fileno())) != fingerprint(before):
                raise ValueError(f"file changed during hashing: {path}")
        item.update(kind="file", sha256=content_hash, hash_scope="regular file contents")
    elif stat.S_ISDIR(before.st_mode):
        item.update(kind="directory", sha256=None, hash_scope="directory metadata only")
    else:
        raise ValueError(f"unsupported special filesystem entry: {path}")
    if fingerprint(path.lstat()) != fingerprint(before):
        raise ValueError(f"entry changed during observation: {path}")
    return item


def walk(root, label, output):
    def visit(path):
        if path == output:
            return
        item = record(path, root, label)
        yield item
        if item["kind"] == "directory":
            # Retain sorted names along the current traversal path, not all
            # entries or file contents for the complete inventory.
            with os.scandir(path) as entries:
                children = sorted(entry.name for entry in entries)
            for name in children:
                yield from visit(path / name)
    yield from visit(root)


def pointer_value(value, pointer):
    if pointer == "":
        return value
    if not pointer.startswith("/"):
        raise ValueError("JSON pointer must be empty or start with '/'")
    for raw in pointer[1:].split("/"):
        if re.search(r"~(?![01])", raw):
            raise ValueError("invalid JSON pointer escape")
        key = raw.replace("~1", "/").replace("~0", "~")
        if isinstance(value, list):
            if not re.fullmatch(r"0|[1-9][0-9]*", key):
                raise KeyError(key)
            value = value[int(key)]
        elif isinstance(value, dict):
            value = value[key]
        else:
            raise KeyError(key)
    return value


def json_equal(left, right):
    # Python's True == 1 must not make a malformed success flag pass.
    return json.dumps(left, sort_keys=True, allow_nan=False) == json.dumps(right, sort_keys=True, allow_nan=False)


def receipt_results(config, roots, output, inventoried_receipts):
    result = []
    for declaration in config["receipts"]:
        path = Path(declaration["path"])
        entry = {"label": declaration["label"], "path": str(path),
                 "required_checks": declaration["checks"]}
        try:
            value, data = small_json(path)
            expected = inventoried_receipts.get(path)
            if expected is None:
                raise ValueError("receipt has no indexed entry")
            current = record(Path(expected["path"]), roots[declaration["root"]], declaration["root"])
            if current != expected:
                raise ValueError("receipt is not identical to its indexed entry")
            if current["kind"] != "file" or current["sha256"] != hashlib.sha256(data).hexdigest():
                raise ValueError("receipt changed between parsing and hashing")
            checks = []
            for check in declaration["checks"]:
                try:
                    actual = pointer_value(value, check["pointer"])
                    checks.append({**check, "actual": actual, "matched": json_equal(actual, check["equals"])})
                except (KeyError, IndexError):
                    checks.append({**check, "matched": False, "missing": True})
            entry.update(status="matched" if all(c["matched"] for c in checks) else "mismatched",
                         bytes=len(data), sha256=current["sha256"], checks=checks)
        except FileNotFoundError:
            entry.update(status="missing")
        except (OSError, ValueError) as error:
            entry.update(status="invalid", error=str(error))
        result.append(entry)
    json_new(output / "receipt-results.json", {"scope": "Only explicitly declared predicates; no pipeline inference",
             "receipts": result})
    return result


def load_declarations(path, roots, output):
    config, data = small_json(path)
    if not isinstance(config, dict) or config.get("format") != "recovery-index-receipts-v1":
        raise ValueError("expected recovery-index-receipts-v1 configuration")
    if not isinstance(config.get("receipts"), list) or not config["receipts"]:
        raise ValueError("at least one explicit final receipt is required")
    labels = set()
    for item in config["receipts"]:
        if not isinstance(item, dict) or not isinstance(item.get("label"), str) or not item["label"]:
            raise ValueError("each receipt requires a nonempty label")
        if item["label"] in labels:
            raise ValueError("duplicate receipt label")
        labels.add(item["label"])
        root = roots.get(item.get("root"))
        if root is None or not isinstance(item.get("path"), str):
            raise ValueError("receipt must name a declared root and an absolute path")
        candidate = Path(item["path"])
        if not candidate.is_absolute() or ".." in candidate.parts:
            raise ValueError("receipt path must be absolute without '..'")
        if not candidate.is_relative_to(root) or candidate == output or output in candidate.parents:
            raise ValueError("receipt must be inside its root and outside the new output")
        # A link escaping the root must not silently become success evidence.
        if not candidate.resolve().is_relative_to(root):
            raise ValueError("receipt resolves outside its declared root")
        # Preserve original bytes separately; use native Path spelling and
        # equality for lookups (including Windows separators/case semantics).
        item["path"] = str(candidate)
        checks = item.get("checks")
        if not isinstance(checks, list) or not checks:
            raise ValueError("each receipt requires at least one explicit check")
        for check in checks:
            if not isinstance(check, dict) or not isinstance(check.get("pointer"), str) or "equals" not in check:
                raise ValueError("check requires pointer and equals")
            if check["pointer"] and not check["pointer"].startswith("/"):
                raise ValueError("invalid JSON pointer")
            if re.search(r"~(?![01])", check["pointer"]):
                raise ValueError("invalid JSON pointer escape")
    with (output / "receipt-declarations.json").open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    if sha(output / "receipt-declarations.json") != hashlib.sha256(data).hexdigest():
        raise ValueError("receipt declarations readback mismatch")
    return config


def build_index(args, roots, output):
    started = time.monotonic()
    scripts = output / "scripts"
    scripts.mkdir(mode=0o700)
    for source in (Path(__file__).resolve(), Path(__file__).with_name("wrapper_receipts.py").resolve()):
        copy_verified(source, scripts / source.name)
    json_new(output / "run.json", {"format": "local-recovery-index-run-v1", "argv": [sys.executable, *sys.argv],
             "started_utc": utc(), "platform": platform.platform(), "roots": {k: str(v) for k, v in roots.items()},
             "excluded_output_subtree": str(output), "writers_finished_asserted_by_operator": True,
             "off_machine_backup": False})
    config = load_declarations(args.receipts, roots, output)
    counts = {"file": 0, "directory": 0, "symlink": 0}
    total_bytes = 0
    receipt_paths = {Path(item["path"]) for item in config["receipts"]}
    inventoried_receipts = {}
    inventory = output / "inventory.jsonl"
    with inventory.open("x", encoding="utf-8", newline="\n") as stream:
        for label, root in roots.items():
            for item in walk(root, label, output):
                stream.write(json.dumps(item, sort_keys=True) + "\n")
                counts[item["kind"]] += 1
                if Path(item["path"]) in receipt_paths:
                    inventoried_receipts[Path(item["path"])] = item
                if item["kind"] == "file":
                    total_bytes += item["bytes"]
        stream.flush()
        os.fsync(stream.fileno())
    print(json.dumps({"inventory_written": True, "entries": sum(counts.values()),
                      "regular_file_bytes": total_bytes, "next": "independent streaming readback"}), flush=True)
    second = itertools.chain.from_iterable(walk(root, label, output) for label, root in roots.items())
    sentinel = object()
    with inventory.open(encoding="utf-8") as stream:
        for line_number, pair in enumerate(itertools.zip_longest(stream, second, fillvalue=sentinel), 1):
            line, current = pair
            if line is sentinel or current is sentinel or parse_json(line) != current:
                raise ValueError(f"inventory/readback or path-set mismatch at entry {line_number}")
    receipts = receipt_results(config, roots, output, inventoried_receipts)
    matched = all(item["status"] == "matched" for item in receipts)
    json_new(output / "summary.json", {"format": "local-recovery-index-summary-v1",
             "inventory_status": "readback_verified", "counts": counts, "regular_file_bytes": total_bytes,
             "declared_receipt_status": "all_matched" if matched else "not_confirmed",
             "completion_scope": "Only the explicitly supplied final-receipt predicates; does not assert all pipeline stages were declared",
             "receipt_labels": [item["label"] for item in receipts], "completed_utc": utc(),
             "elapsed_seconds": time.monotonic() - started, "symlink_referents_followed": False,
             "limitations": "Two sequential observations, not an atomic snapshot. Stop writers before invoking. "
                            "An index does not copy artifacts, verify proofs, certify a complete restoration, "
                            "or preserve symlink referents outside the roots. Logical file bytes count hardlinks separately.",
             "off_machine_backup": False})
    own_files = {}
    for directory, _, names in os.walk(output):
        for name in sorted(names):
            path = Path(directory) / name
            own_files[path.relative_to(output).as_posix()] = {"bytes": path.stat().st_size, "sha256": sha(path)}
    for name, expected in own_files.items():
        path = output / name
        if path.stat().st_size != expected["bytes"] or sha(path) != expected["sha256"]:
            raise ValueError(f"index output readback failed: {path}")
    json_new(output / "manifest.json", {"format": "local-recovery-index-manifest-v1",
             "files": own_files, "index_output_readback_verified": True, "off_machine_backup": False})
    manifest_hash = sha(output / "manifest.json")
    if manifest_hash != sha(output / "manifest.json"):
        raise ValueError("manifest readback changed")
    print(json.dumps({"output": str(output), "inventory_status": "readback_verified",
                      "declared_receipt_status": "all_matched" if matched else "not_confirmed",
                      "manifest_sha256": manifest_hash}), flush=True)
    return 0 if matched else 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", action="append", required=True, help="LABEL=/absolute/private/directory")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--receipts", type=Path, required=True, help="explicit final receipt checks JSON")
    parser.add_argument("--writers-finished", action="store_true", required=True,
                        help="operator assertion that every indexed tree is quiescent")
    args = parser.parse_args()
    os.umask(0o077)
    roots = {}
    for raw in args.root:
        label, separator, value = raw.partition("=")
        if not separator or not re.fullmatch(r"[A-Za-z0-9_-]+", label) or label in roots:
            parser.error("--root requires a unique LABEL=PATH")
        path = outside_git(Path(value)).resolve(strict=True)
        if not path.is_dir():
            parser.error("root must be a directory")
        if any(path == prior or path in prior.parents or prior in path.parents for prior in roots.values()):
            parser.error("roots must not overlap")
        roots[label] = path
    output = outside_git(args.out)
    if any(root == output or output in root.parents for root in roots.values()):
        parser.error("output must not equal or contain an input root")
    output.mkdir(parents=True, exist_ok=False, mode=0o700)
    try:
        return build_index(args, roots, output)
    except (Exception, KeyboardInterrupt) as error:
        json_new(output / "FAILED.json", {"status": "interrupted" if isinstance(error, KeyboardInterrupt) else "failed",
                 "error": f"{type(error).__name__}: {error}", "utc": utc(),
                 "inventory_complete": False, "off_machine_backup": False})
        print(json.dumps({"output": str(output), "error": str(error)}), file=sys.stderr, flush=True)
        return 1


if __name__ == "__main__":
    sys.exit(main())
