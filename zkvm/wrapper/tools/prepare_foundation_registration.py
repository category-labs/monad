"""Create an authenticated diagnostic overlay; never change the pinned backend.

The false build branch retains the same IFFT coefficients as the true branch.
It omits only an index commitment discarded by the derived-fixed constructor.
The written dependency proof is required; the small equality test supplements it.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise RuntimeError('Expected one source anchor: ' + old[:100])
    return text.replace(old, new)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--backend', type=Path, required=True)
    ap.add_argument('--destination', type=Path, required=True)
    ap.add_argument('--vendor', type=Path, required=True)
    args = ap.parse_args()
    docs = Path(__file__).resolve().parent.parent
    manifest = json.loads((docs/'results/plonky2-foundation-v1-source.json').read_text())
    if args.destination.exists():
        raise RuntimeError('Destination already exists; preserve prior runs')
    verified = {}
    for name, item in manifest['source_files'].items():
        data = (args.backend/name).read_bytes()
        if len(data) != item['bytes'] or sha256(data).hexdigest() != item['sha256']:
            raise RuntimeError('Pinned source differs: ' + name)
        verified[name] = data
    for name, data in verified.items():
        path = args.destination/name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    builder = args.destination/'plonky2/src/plonk/circuit_builder.rs'
    text = builder.read_text()
    text = replace_once(text, '        self.blind_and_pad();\n        let degree =',
        '        #[cfg(test)]\n        let diagnostic_mask_start = self.gate_instances.len();\n'
        '        self.blind_and_pad();\n        let degree =')
    text = replace_once(text, '        // Precompute FFT roots.\n', '''        #[cfg(test)]
        if let Some(output) = std::env::var_os("FOUNDATION_BUILDER_DUMP") {
            let output = std::path::Path::new(&output);
            let bytes: Vec<u8> = constant_vecs.iter().chain(sigma_vecs.iter())
                .flat_map(|p| p.values.iter().flat_map(|v| v.to_canonical_u64().to_le_bytes())).collect();
            std::fs::write(output.join("fixed-row-values.bin"), bytes).unwrap();
            let rows: Vec<_> = self.gate_instances.iter().map(|r| serde_json::json!({
                "gate": gates.iter().position(|g| g.0.id() == r.gate_ref.0.id()).unwrap(),
                "constants": r.constants.iter().map(|v| v.to_canonical_u64()).collect::<Vec<_>>()
            })).collect();
            let edges: Vec<_> = self.copy_constraints.iter().map(|c|
                [c.pair.0.index(self.config.num_wires, degree), c.pair.1.index(self.config.num_wires, degree)]).collect();
            let dump = serde_json::json!({"mask_start": diagnostic_mask_start, "rows": rows, "copy_edges": edges});
            std::fs::write(output.join("builder.json"), serde_json::to_vec_pretty(&dump).unwrap()).unwrap();
        }

        // Precompute FFT roots.
''')
    text = replace_once(text, '''        } else {
            PolynomialBatch::<F, C, D>::default()
        };''', '''        } else {
            PolynomialBatch::<F, C, D> {
                polynomials: constant_vecs.into_iter().chain(sigma_vecs.clone())
                    .map(|v| v.ifft()).collect(),
                degree_log: degree_bits,
                rate_bits,
                blinding: PlonkOracle::CONSTANTS_SIGMAS.blinding,
                ..PolynomialBatch::<F, C, D>::default()
            }
        };''')
    builder.write_text(text, newline='\n')
    mod = args.destination/'plonky2/src/terminal_zk/mod.rs'
    mod.write_bytes(mod.read_bytes() + b'\n#[cfg(test)]\nmod foundation_registration_fixture;\n')
    fixture = docs/'tools/foundation_registration_fixture.rs'
    (mod.parent/fixture.name).write_bytes(fixture.read_bytes())
    config = args.destination/'.cargo/config.toml'
    config.write_text(config.read_text() + '\n[source.crates-io]\nreplace-with = "registration-vendor"\n'
        '[source.registration-vendor]\ndirectory = '+json.dumps(args.vendor.resolve().as_posix())+'\n', newline='\n')
    changed = {}
    for name, original in verified.items():
        current = (args.destination/name).read_bytes()
        if current != original:
            changed[name] = {'base_sha256': sha256(original).hexdigest(),
                             'overlay_sha256': sha256(current).hexdigest()}
    receipt = {'pinned_files_verified': len(verified), 'modified_overlay_files': changed,
               'added_fixture_sha256': sha256(fixture.read_bytes()).hexdigest(),
               'backend_modified': False, 'protocol_parameters_changed': False,
               'diagnostic_only': True}
    (args.destination/'OVERLAY.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
