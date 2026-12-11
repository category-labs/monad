"""Compile the application boundary against an unchanged, authenticated backend."""
import argparse
from hashlib import sha256
import json
from pathlib import Path


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--backend', type=Path, required=True)
    ap.add_argument('--destination', type=Path, required=True)
    ap.add_argument('--vendor', type=Path, required=True)
    args = ap.parse_args()
    docs = Path(__file__).resolve().parent.parent
    manifest = json.loads((docs/'results/plonky2-foundation-v1-source.json').read_text())
    if args.destination.exists():
        raise RuntimeError('Use a new destination')
    for name, record in manifest['source_files'].items():
        data = (args.backend/name).read_bytes()
        if len(data) != record['bytes'] or sha256(data).hexdigest() != record['sha256']:
            raise RuntimeError('Backend source differs: '+name)
    for name in manifest['source_files']:
        target = args.destination/name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes((args.backend/name).read_bytes())
    additions = {
        'plonky2/tests/foundation_packet/packet.rs': docs/'foundation/packet.rs',
        'plonky2/tests/foundation_packet_integration.rs': docs/'tools/foundation_packet_integration.rs',
    }
    for name, source in additions.items():
        target = args.destination/name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(source.read_bytes())
    config = args.destination/'.cargo/config.toml'
    config.write_text(config.read_text()+'\n[source.crates-io]\nreplace-with = "packet-vendor"\n'
        '[source.packet-vendor]\ndirectory = '+json.dumps(args.vendor.resolve().as_posix())+'\n', newline='\n')
    receipt = {'pinned_backend_files_verified': len(manifest['source_files']),
        'backend_source_changes': False, 'only_build_config_changed': True,
        'added_application_and_test_files': {name: sha256(path.read_bytes()).hexdigest()
            for name, path in additions.items()}, 'frozen_registration_changed': False}
    (args.destination/'PACKET_BUILD.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
