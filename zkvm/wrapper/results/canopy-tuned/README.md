# Retuned standalone cap authentication

The generalized experiment substantially reduces the original prototype,
but no searched profile beats the existing wrapper. The best all-tree
profile projects to **187.07 KiB**;
the best searched subset projects to **150.22 KiB**.
The existing first accepted wrapper is **124.2031 KiB**. Keep that default.

These totals combine measured cap-proof and bottom-path bytes with the
unchanged portion of an accepted wrapper. They are **not integrated Zisk
proof measurements**. The executable fixture uses random prehashed leaves,
commits all selected caps, derives leaf queries, reconstructs cap coordinates,
and proves those coordinates with the existing Hypercat hiding PCS. It does
not implement the outer prover's interleaved commitment chronology.

## What is generalized

- Cap-PCS fold arity and source leaf width: 4, 8, or 16, tied together.
  The original outer Merkle trees retain their existing geometry. The pinned
  STIR geometry rejects arity 2; it is not offered by this executable.
- Digest layout: five polynomial columns per tree, or one polynomial with
  eight slots per digest (five injective limbs and three zero slots).
- Bottom cuts: a common height, or heights selected to align cap dimensions.
- Scope: the first 1, 4, 5, or 14 trees in the existing commitment order.
  This explores selected prefixes, not every subset.
- Source log blowup, mask log blowup, terminal dimension, and transparent
  soundness target. Each accepted profile must pass the 104-bit cap ledger.
- A new `HCAP0002` packet binds all eleven configuration fields, the hiding
  parameter ID, roots, bottom frontiers, and the canonical compact PCS proof.

The code lives in `adapter/src/canopy_tuned/` and the executable is
`adapter/src/bin/canopy_tuned.rs`. The original `canopy` executable and its
`HCAP0001` artifacts remain replayable. No Hypercat backend or production
wrapper/verifier changes were made for this experiment.

For maximum cap dimension log d = 23 - height - scale, the aligned cut for
tree i is max(1, leaf_log_i - d). The column layout has polynomial dimension
2^d; the packed layout has dimension 2^(d+3). The packed coordinate for digest
index k and limb j is 8k+j. Both prover and verifier derive these coordinates;
no unchecked claimed evaluation values are supplied by the packet.

## Search and selection

The final shape-only sweep attempted **786,924** geometrically
eligible profiles and retained the best of each of **48**
layout/arity/cut/scope families. The search ranges are:

| Parameter | Values |
|---|---|
| Fold arity / cap source leaf width | 4, 8, 16 |
| Bottom-height control | 1 through 22 |
| Source log blowup | 2 through 14 |
| Mask log blowup | 12, 14, 16 |
| Terminal dimension log | 1 through 10 |
| Transparent target | 105 through 116 bits |
| Required cap ledger | at least 104 bits |
| AES fold/query grinding | fixed at 24/26 bits |
| Fresh-main leaf width | fixed at 4 |

Invalid schedules and profiles that fail the cap ledger are discarded. A
48 GiB heuristic memory screen excludes large source encodings/trees and
dense point tables; it is not a peak-RSS bound. Thus this is a bounded search,
not a global optimality result. There is no search over a new WHIR protocol,
independent source/fold widths, heterogeneous polynomial dimensions, or
sharing cap recursion with the outer proof.

Selection uses the expected complete size:

    127857.51321024801 - expected replaced paths
      + expected bottom paths + expected compact cap PCS + packet framing

The Merkle expectation deduplicates repeated queries and shared paths. The
PCS model removes compact-codec omitted evaluations and includes wire
framing. Codewords are not generated during the sweep. `sweep.json` contains
family winners; `selected.json` identifies the configurations executed.

## Emitted proofs and complete-size projections

All rows use full-size original forest geometry (`scale = 0`). Bytes are
independently reconciled by `tools/canopy_audit.py` in `wire-audit.json`.
The cap column includes the new packet framing, but excludes replacement
root slots and fixture leaf digests already represented in the outer proof.

| Run | Trees | Layout | Arity | Bottom paths, B | Cap + framing, B | Projected wrapper, B | KiB |
|---|---:|---|---:|---:|---:|---:|---:|
| best | 1 | packed | 4 | 14,240 | 26,325 | 153,829 | 150.22 |
| all-trees | 14 | packed | 4 | 58,688 | 65,399 | 191,559 | 187.07 |
| columns | 1 | columns | 4 | 13,504 | 27,366 | 154,134 | 150.52 |
| columns-all-trees | 14 | columns | 4 | 52,320 | 77,566 | 197,358 | 192.73 |
| arity-8 | 1 | packed | 8 | 14,208 | 28,981 | 156,453 | 152.79 |
| arity-16 | 1 | packed | 16 | 13,120 | 32,773 | 159,157 | 155.43 |

The selected all-tree profile uses packed limbs, arity 4, source log blowup
12, mask log blowup 14, terminal dimension log 2, and aligned cuts controlled
by height 20. Each cap contains eight digests. Its complete-size accounting is:

    67,472 unchanged non-path bytes
    + 58,688 measured bottom-path bytes
    + 65,399 measured cap proof and framing
    = 191,559 projected bytes

Its cap proof's first source stage contains
3,136 value bytes and
38,080 sibling bytes. The original arity-16,
70-polynomial prototype needed 250,880 value bytes in that stage alone.
That original cost was layout-dependent, not an inherent lower bound.

However, the selected small caps retain almost all of the original paths.
The all-tree run removes only 1,024 bytes
relative to the first accepted baseline's 59,712 path bytes, while adding
65,399 bytes. Different transcripts change path
sharing, so this observed difference is not an expectation. The expected
model also shows a regression and was used to select the profiles.

For partial scope, the projection subtracts only the corresponding original
sibling counts from 127,184 bytes, then adds the measured replacement bottom
paths and cap protocol. It retains all other trees' baseline costs. A raw
standalone fixture packet is not a complete-wrapper size.

## Verification and security scope

Six emitted proofs passed canonical encode/decode, the existing grouped
hiding-PCS verifier, and a separate-process replay. Each also rejected eight
mutations: root, fixture leaf, bottom sibling, PCS payload, height, parameter
ID, truncation, and trailing data. Four unit tests cover exhaustive small
frontiers, digest encoding boundaries, packed coordinate mapping, and
configuration/cap geometry. Release tests, local `cargo check`, and rustfmt
checks passed. Existing backend warnings are recorded in the build logs.
All proof runs were serial under both shared benchmark locks.

All selected cap ledgers exceed 104 bits under the accepted conditional
full-rate assumption. The reports include the coefficient obtained by
unioning the cap ledger with the existing wrapper coefficient. This arithmetic
is conditional on a suitable composition/Fiat-Shamir analysis; it is not
that analysis. Likewise, reusing the hiding PCS for cap coordinates does not
establish ZK for the complete outer cap construction. Interleaved commitment
binding and the additional cap transcript still need a composition argument.

Timing fields measure this standalone fixture and cap proof only. They are
not end-to-end Zisk timings or a benchmark of an integrated wrapper.

## Reproduction and next step

`run-tune.sh` builds against the frozen accepted AES backend snapshot,
runs the tests, and produces the search results. `run-proofs.sh` generates
and verifies the selected profiles serially. `export-results.sh` collects
the artifacts. The source overlay, source/backend/binary hashes, artifact
hashes, host information, and logs are included here. The downloaded archive
hash is recorded in `archive.sha256`; the tested overlay matches local code.

The executable interface is:

```text
canopy_tuned tune sweep.json
canopy_tuned prove CONFIG_JSON OUTPUT_DIRECTORY
canopy_tuned verify OUTPUT_DIRECTORY/proof.bin
```

Next, specify a cap reduction that shares recursion with the outer WHIR
proof and count the complete transcript, including initial cap authentication.
Require a predicted win against the 124.2 KiB baseline before implementing
that integration. Further retuning of this separate-proof layout is not the
recommended next step.
