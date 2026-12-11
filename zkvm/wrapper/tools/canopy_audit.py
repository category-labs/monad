"""Independently count accepted HCAP0001/HCAP0002/HZW2 bytes; not a verifier."""
import hashlib
import importlib.util
import json
import struct
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    "baseline_wire", ROOT / "results/aes-grinding-default/audit_wire.py")
baseline = importlib.util.module_from_spec(spec)
spec.loader.exec_module(baseline)


def audit(path):
    data = path.read_bytes()
    assert data[:8] in (b"HCAP0001", b"HCAP0002")
    if data[:8] == b"HCAP0001":
        height, scale, blowup = struct.unpack_from("<III", data, 8)
        trees, polynomials, framing, offset = 14, 70, 172, 500
        config = dict(height=height, scale=scale, blowup=blowup)
    else:
        names = ["height", "scale", "blowup", "arity", "packed", "aligned", "trees",
                 "mask_blowup", "final_n", "target", "fresh_width"]
        config = dict(zip(names, struct.unpack_from("<11I", data, 8)))
        height, scale, blowup = [config[k] for k in names[:3]]
        trees = config["trees"]
        polynomials = trees * (1 if config["packed"] else 5)
        framing = 8 + 44 + 32 + trees * 8 + 8
        offset = 8 + 44 + 32 + trees * 32
    bottoms = []
    for tree in range(trees):
        count, = struct.unpack_from("<I", data, offset)
        offset += 4 + 32 * count
        siblings, = struct.unpack_from("<I", data, offset)
        offset += 4 + 32 * siblings
        bottoms.append(dict(tree=tree, leaf_hash_bytes=32*count, path_bytes=32*siblings))
    pcs_len, = struct.unpack_from("<Q", data, offset)
    offset += 8
    pcs = data[offset:]
    assert len(pcs) == pcs_len and pcs[:4] == b"HZW2"
    r = baseline.Reader(pcs)
    r.take(32, "framing")
    for _ in range(r.count()):
        r.take(256, "roots")
        r.take(128, "sumcheck_targets")
        r.vector("sumcheck_wires")
        r.nonce()
    for i in range(r.count()):
        joint = r.integer(1)
        r.take(256 * (1 if joint else 2), "roots")
        r.vector("ood_answers")
        r.nonce()
        for j in range(r.count()):
            r.layer(f"switch_{i}/source_{j}", typed=True)
    r.take(256, "roots")
    r.take(256 * r.count(), "roots")
    r.take(128, "base_claim")
    r.vector("main_reveal")
    r.vector("main_randomness")
    for _ in range(r.count()):
        r.vector("mask_reveal")
        r.vector("mask_randomness")
    r.nonce()
    for j in range(r.count()):
        r.layer(f"base/source_{j}", typed=True)
    r.layer("base/fresh_main")
    for j in range(r.count()):
        r.layer(f"base/mask_{j}/carried")
        r.layer(f"base/mask_{j}/fresh")
    pad = len(pcs)*8 - r.pos
    assert 0 <= pad < 8 and r.integer(pad, "padding") == 0
    assert sum(r.bits.values()) == len(pcs)*8
    first = [x for x in r.layers if x["name"].startswith("switch_0/")]
    assert len(first) == polynomials
    paths = sum(x["path_bytes"] for x in bottoms)
    fixture = sum(x["leaf_hash_bytes"] for x in bottoms)
    assert len(data) == framing + trees*32 + paths + fixture + len(pcs)
    return dict(path=str(path), sha256=hashlib.sha256(data).hexdigest(),
                height=height, scale=scale, log_blowup=blowup, config=config,
                packet_bytes=len(data), pcs_bytes=len(pcs),
                bottom_path_bytes=paths, fixture_leaf_hash_bytes=fixture,
                first_stage_value_bytes=sum(x["value_bytes"] for x in first),
                first_stage_sibling_bytes=sum(x["sibling_bytes"] for x in first),
                pcs_categories_bytes={k:v/8 for k,v in r.bits.items()},
                exact_total_reconciled=True,
                projected_wrapper_bytes=127184 - 32*sum([435,229,150,116,102,99,99,86,99,86,90,88,98,89][:trees]) + paths + len(pcs) + framing if scale==0 else None)


if __name__ == "__main__":
    print(json.dumps([audit(Path(p)) for p in sys.argv[1:]], indent=2))
