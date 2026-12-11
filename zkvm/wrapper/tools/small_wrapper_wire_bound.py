"""Exact compact-wire accounting for the indexed v2 wrapper geometry.

This is a shape model, not a proof generation or security certification tool.
It includes the public submission envelope and keeps all physical codec slots.
"""
import json
from pathlib import Path
from compare_native_zk_masks import frontier, occupied

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results/small-wrapper-masks/wire-bound.json"


def maximum_frontier(height, queries):
    """Maximum binary authentication frontier for at most queries leaves."""
    if height < 0 or queries < 0 or queries > 1 << height:
        raise ValueError("invalid binary tree/query geometry")
    if queries == 0 or height == 0:
        return 0
    return 2 - queries + sum(min(queries, 1 << k) for k in range(1, height))


def actual_frontier(height, leaves):
    active = set(leaves)
    if any(i < 0 or i >= 1 << height for i in active):
        raise ValueError("leaf out of range")
    siblings = 0
    for _ in range(height):
        siblings += sum((i ^ 1) not in active for i in active)
        active = {i >> 1 for i in active}
    return siblings


def model():
    # Leaves contain one full WHIR row. The binary tree batch size64 is not
    # a branching factor. Fresh values reconstructed by the compact decoder
    # contribute zero bytes, while their sibling digests remain on the wire.
    shapes = [
        ("initial_source", 23, 27, 3 * 16 * 8),
        ("destination_source_1", 22, 13, 16 * 16),
        ("destination_source_2", 21, 9, 16 * 16),
        ("terminal_source", 20, 8, 16 * 16),
        ("terminal_fresh_main", 20, 8, 0),
        ("static_paired_masks", 16, 20, 4 * 16),
        ("dynamic_paired_mask_0", 16, 20, 16),
        ("dynamic_paired_mask_1", 16, 20, 16),
        ("dynamic_paired_mask_2", 16, 20, 16),
    ]
    trees = []
    for name, h, q, value_bytes in shapes:
        expected = 32 * frontier(1 << h, q) + value_bytes * occupied(1 << h, q)
        bound = 32 * maximum_frontier(h, q) + value_bytes * q
        trees.append(dict(role=name, height=h, queries=q,
                          serialized_value_bytes_per_leaf=value_bytes,
                          maximum_siblings=maximum_frontier(h, q),
                          expected_bytes=expected, maximum_bytes=bound))
    # The codec retains five roots/auxiliaries and all eight logical mask
    # vector slots, including empty aliases. No unimplemented deduplication.
    pcs_payload = dict(
        sumcheck_roots=5*32, sumcheck_auxiliaries=5*16,
        sumcheck_wires=16*3*16, prefix_nonces=21*8,
        switch_roots=3*2*32, ood_answers=3*2*16,
        switch_query_nonces=3*8, constraint_nonces=3*8,
        fresh_main_root=32, fresh_mask_roots=0, base_claim=16,
        main_reveal=256*16, main_seed_reveal=10*16,
        mask_reveals=(4*(181+22)+(31+22)+(17+22)+(13+22))*16,
        final_query_nonce=8, gamma_nonce=8)
    # write_opening: fixed 32-bit counts, 1-bit flags, and byte-aligned data.
    # Five sumchecks, three rounds, five total switch-source slots, one base
    # source slot, and eight mask slots. Prefix/gamma/constraint nonce slots
    # are parameter-derived and have no transmitted presence flag/count.
    pcs_framing_bits = 353 + 5*33 + 3*66 + 5*65 + 1*65 + 8*192
    pcs_framing_bytes = (pcs_framing_bits+7)//8
    mulperm_fields = 26*7 + 4 + 1 + 28*15 + 7 + 2
    outer = dict(magic=4, indexed_grouped_commitment=32+4+32,
                 tickets=28*8, mulperm_fields=mulperm_fields*16,
                 masked_witness_values=3*16, public_gate_values=0)
    envelope = dict(header=60, statement=209)
    fixed_pcs = sum(pcs_payload.values())+pcs_framing_bytes
    fixed_proof = fixed_pcs+sum(outer.values())
    fixed_submission = fixed_proof+sum(envelope.values())
    expected_auth = sum(t["expected_bytes"] for t in trees)
    max_auth = sum(t["maximum_bytes"] for t in trees)
    return dict(status="exact_shape_bound_requires_registered_codec_conformance",
                certification=False, tree_arity=2, input_batch=64,
                trees=trees, pcs_fixed_payload=pcs_payload,
                pcs_fixed_payload_bytes=sum(pcs_payload.values()),
                pcs_framing_bits=pcs_framing_bits, pcs_framing_bytes=pcs_framing_bytes,
                outer_prefix=outer, outer_prefix_bytes=sum(outer.values()),
                submission_envelope=envelope, submission_envelope_bytes=sum(envelope.values()),
                expected_authentication_bytes=expected_auth,
                maximum_authentication_bytes=max_auth,
                expected_compact_pcs_bytes=fixed_pcs+expected_auth,
                maximum_compact_pcs_bytes=fixed_pcs+max_auth,
                expected_compact_proof_bytes=fixed_proof+expected_auth,
                maximum_compact_proof_bytes=fixed_proof+max_auth,
                expected_complete_submission_bytes=fixed_submission+expected_auth,
                maximum_complete_submission_bytes=fixed_submission+max_auth,
                maximum_complete_submission_kib=(fixed_submission+max_auth)/1024,
                margin_below_128kib=128*1024-fixed_submission-max_auth,
                exact_padding_bits=8*pcs_framing_bytes-pcs_framing_bits)


if __name__ == "__main__":
    result = model()
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k not in ["trees","pcs_fixed_payload"]}, indent=2))
