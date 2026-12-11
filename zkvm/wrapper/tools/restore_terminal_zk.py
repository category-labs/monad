#!/usr/bin/env python3
"""Authenticate a terminal checkpoint and restore it into a new directory."""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import stat
import zipfile


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', required=True, type=Path)
    parser.add_argument('--sha256', required=True)
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()
    archive_path = args.archive.resolve()
    destination = args.out.resolve()
    if destination.exists():
        raise ValueError('Restore destination must be new')
    with archive_path.open('rb') as handle:
        archive_hash = hashlib.file_digest(handle, 'sha256').hexdigest()
    if archive_hash != args.sha256.lower():
        raise ValueError('Archive SHA-256 does not match the expected checkpoint')

    with zipfile.ZipFile(archive_path) as archive:
        entries = archive.infolist()
        names = [entry.filename for entry in entries]
        if len(names) != len(set(names)):
            raise ValueError('Duplicate archive member')
        manifest_bytes = archive.read('MANIFEST.json')
        manifest = json.loads(manifest_bytes)
        if set(names) != {*manifest, 'MANIFEST.json'}:
            raise ValueError('Archive contents do not match the manifest')
        for entry in entries:
            path = PurePosixPath(entry.filename)
            if (path.is_absolute() or not path.parts
                    or any(part in ('.', '..') or ':' in part or '\\' in part
                           for part in path.parts)
                    or stat.S_ISLNK(entry.external_attr >> 16)):
                raise ValueError(f'Invalid archive path: {entry.filename}')
            resolved = destination.joinpath(*path.parts).resolve()
            if not resolved.is_relative_to(destination):
                raise ValueError('Archive path escapes restore directory')
            if entry.filename != 'MANIFEST.json':
                data = archive.read(entry)
                record = manifest[entry.filename]
                if len(data) != record['bytes'] or sha256(data) != record['sha256']:
                    raise ValueError(f'Archive member checksum mismatch: {entry.filename}')

        destination.mkdir(parents=True)
        for entry in entries:
            path = destination.joinpath(*PurePosixPath(entry.filename).parts)
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open('xb') as handle:
                handle.write(archive.read(entry))
        for name, record in manifest.items():
            path = destination.joinpath(*PurePosixPath(name).parts)
            with path.open('rb') as handle:
                restored_hash = hashlib.file_digest(handle, 'sha256').hexdigest()
            if path.stat().st_size != record['bytes'] or restored_hash != record['sha256']:
                raise ValueError(f'Restored file checksum mismatch: {name}')

    receipt = dict(archive=str(archive_path), archive_sha256=archive_hash,
                   destination=str(destination), members_verified=len(manifest),
                   manifest_sha256=sha256(manifest_bytes), disk_readback_verified=True)
    encoded = json.dumps(receipt, indent=2) + '\n'
    (destination / 'RESTORE_RECEIPT.json').write_text(encoded, encoding='utf-8')
    print(encoded, end='')


if __name__ == '__main__':
    main()
