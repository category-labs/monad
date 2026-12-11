# Small-wrapper serialization accounting

The indexed v2 profile's actual compact codecs encode the maximum-sized
structural fixture in **118,760 bytes including the submission envelope**.
This matches the existing wire bound exactly. This fixture contains synthetic
zero fields and placeholder commitment digests. It is **not a cryptographic
proof**, and no cryptographic verifier accepts it as part of this test.

The test allocates proof payload vectors and parameter records only. It does
not allocate a prover workspace, Reed–Solomon codeword, full circuit index,
or Merkle tree for the 2^24-row relation. All changes are test-only; the
production codecs and registration remain unchanged.

## Full registered geometry

The fixture uses 24 row variables, three witness columns, arity and source
leaf width 16, fresh-main width one, four mask lanes in the static container,
and the registered 27/13/9/8 main and 20 mask query counts. Its parameter
domain and 30-bit ticket shape match `small-wrapper-v2`. Synthetic nonce
values are not searched for valid grinding tickets.

For a binary tree of height h and q distinct leaves, the maximum number of
authentication siblings is

    sum(d = 0 .. h-1, min(q, 2^d)) + 1 - q.

The structural fixture spreads queries by reversing the bits of 0 through
q-1 into h-bit positions. At every depth this occupies min(q, 2^d) nodes.
It obtains the sibling count from the actual
`MerkleTree::multiproof_digest_count` implementation and checks equality with
the formula. Source columns share one frontier; terminal source and fresh
main use matching positions; the four mask containers share their positions.

| Authenticated tree | Height | Queries | Value bytes | Siblings | Compact bytes |
|---|---:|---:|---:|---:|---:|
| Initial source, three columns | 23 | 27 | 10,368 | 491 | 26,080 |
| First destination source | 22 | 13 | 3,328 | 237 | 10,912 |
| Second destination source | 21 | 9 | 2,304 | 160 | 7,424 |
| Terminal source | 20 | 8 | 2,048 | 136 | 6,400 |
| Terminal fresh main | 20 | 8 | 0 | 136 | 4,352 |
| Paired static mask container | 16 | 20 | 1,280 | 232 | 8,704 |
| Each of three paired dynamic masks | 16 | 20 | 320 | 232 | 7,744 |
| **Total** | | | **20,288** | **2,088** | **87,104** |

The codec omits 2,368 bytes of reconstructible fresh values: 128 main bytes
and 2,240 mask bytes. It retains the fresh-main authentication frontier.
The paired mask commitments need one frontier per container.

| Component | Bytes |
|---|---:|
| Fixed PCS payload | 20,856 |
| PCS framing: 2,642 bits plus six padding bits | 331 |
| Maximum compact authentication payload | 87,104 |
| **Compact PCS** | **108,291** |
| Outer framing, indexed commitment, tickets, MulPerm and evaluations | 10,200 |
| **Compact proof** | **118,491** |
| Submission header and statement | 269 |
| **Complete compact submission** | **118,760** |

The fixed payload splits into 1,176 sumcheck bytes, 336 code-switch bytes,
and 19,344 terminal bytes. The outer prefix includes four magic bytes,
68 commitment bytes, 224 ticket bytes, 9,856 MulPerm bytes, and 48 witness
evaluation bytes. The actual adapter submission codec independently checks
the 60-byte header plus 209-byte statement.

Both actual PCS and outer codecs round-trip the canonical and compact
synthetic payloads. The PCS decoder rejects truncation, trailing bytes,
and nonzero final padding. The outer decoder also rejects truncation and
trailing bytes. These are serialization checks, not soundness or privacy
arguments.

## Actual AES proof reconciliation

The existing actual 65,536-row AES fixture was rerun with a component audit.
It still passes public verification, both codecs, fresh repeated proving,
nonce and ticket mutations, and invalid-witness checks. The audit derives
heights from the actual hiding parameters, counts the emitted leaf values
and siblings, checks each frontier against the same maximum formula, and
reconciles the encoded lengths.

This fixture has main heights 14/13/12/11, eight main queries at every stage,
20 mask queries, 18 MulPerm variables, 29 PCS tickets, 20 outer tickets,
and four-bit grinding. It is not the full 2^24-row parameter instance.

| Component | Ordinary selectors | Direct selectors |
|---|---:|---:|
| Private mask pool, field elements | 369 | 387 |
| Fixed PCS payload | 11,768 | 12,024 |
| PCS framing | 331 | 331 |
| Actual compact authentication | 49,920 | 50,144 |
| Maximum authentication for this geometry | 52,928 | 52,928 |
| **Actual compact PCS** | **62,019** | **62,499** |
| Outer prefix | 5,720 | 6,008 |
| **Actual compact proof** | **67,739** | **68,507** |
| Actual canonical proof | 70,107 | 70,875 |

The direct-selector proof's 768 extra bytes comprise 256 additional mask
reveal bytes, 288 additional first-sumcheck bytes, and 224 additional Merkle
sibling bytes for its sampled queries. The authentication difference is
sample dependent. The first two differences follow from the selector and
private-pool geometry. Neither fixture reveals an unaccounted codec overhead.

## Reproduction and limits

Run from the Hypercat workspace, serially:

```text
cargo test --release -p hypercat --features experimental-native-zk --lib synthetic_registered -- --nocapture
cargo test --release -p hypercat --features experimental-native-zk --lib indexed_aes_sixteen_arity_four_stages_round_trip -- --nocapture --test-threads=1
```

Then run from the adapter directory:

```text
cargo test --release --features small-wrapper-v2 --lib synthetic_maximum_wrapper_payload_has_exact_submission_framing -- --nocapture
```

The recorded outcome is two synthetic codec tests, one actual proof test
covering both selector modes, and one envelope test, all passing. No benchmark
was run. Logs, parsed component records, source hashes, and commands are in
`results/small-wrapper-serialization/`.

This closes the byte-accounting gap for the registered shape. It does not
replace a full 2^24-row proof run or complete the construction's security
proof. The next implementation comparison should reuse this ledger for
each candidate geometry before changing the wire format.
