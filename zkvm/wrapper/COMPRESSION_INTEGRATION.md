# Compression profile integration

The subsequent [compact encoding](COMPACT_VALUES.md) removes another 6,816
bytes per measured proof without changing this profile. Its verified complete
submissions are 178.60 and 179.26 KiB. The results below record the full format.

Two complete wrapper submissions measured **189,736 and 188,520 bytes**
(185.29 and 184.10 KiB). Both passed separate-process verification using only
the registered public files. Both are below the **192-KiB comparison ceiling**;
the **128-KiB comparison objective remains unmet**.

The average submission is 34.71% smaller than the preceding accepted run.
Average proving time changed from 157.42 to 158.33 seconds, an increase of
0.58% across these two sequential calls. These are single-core, internally
profiled runs, not benchmark medians. They exclude generating the source
ZisK proof and witness.

## Change and security scope

The profile keeps Goldilocks with quadratic-extension challenges and BLAKE3
authentication. It uses fold arity 16, terminal log dimension 8, initial log
blowup 3, mask log blowup 11, fresh-main leaf width 4, and fold/query grinding
16/20. Intermediate query counts are `[28,15,13]`, with 18 final queries and
8 mask queries. The final main-polynomial disclosure falls from 65,536 to
4,096 bytes.

The three witness columns share one first-source Merkle tree, and all five
fixed columns share a second tree. Each column retains its independent
randomized RS encoding; all queried field values remain transmitted. Sharing
the fixed tree removes one authentication frontier. The backend supports
group widths one through five using constant-sized dispatch and stack arrays.
The verifier uses the declared commitment counts to locate group boundaries,
including when adjacent groups have equal roots; it does not infer grouping
from empty sibling arrays supplied in the proof.

The new registration uses package format `monad-zisk-public-package-v2` and
profile `monad-zisk-conditional-full-rate-compression-v1`. The adapter requires
exactly one width-five fixed commitment and one width-three witness commitment.
The public circuit and application statement are unchanged. Old registrations
require their pinned profile/verifier; both cross-profile checks rejected.

The complete ledger, recomputed by the prover and public-only verifier against
the actual circuit, gives **100.581203 bits of conditional interactive
soundness** and approximately **127 bits of honest-verifier privacy** under
the existing ideal-primitive model. The full-rate agreement assumption,
aggregate BLAKE3 binding assumption of at most `2^-128`, and Fiat-Shamir
qualification remain unchanged. This is the 100-bit comparison profile,
not the planned 128-bit profile.

## Full-run results

| Measurement | Proof 0 | Proof 1 |
|---|---:|---:|
| Complete submission | 189,736 B | 188,520 B |
| Headroom below 192 KiB | 6,872 B | 8,088 B |
| Gap above 128 KiB | 58,664 B | 57,448 B |
| Prove | 158.170 s | 158.491 s |
| Verify, after public material is loaded | 3.553 s | 3.534 s |

The cold first submission took 216.274 seconds, including preprocessing.
The full two-proof process took 376.85 seconds and peaked at 44,535,608 KiB
(42.47 GiB) RSS, versus 42.65 GiB in the preceding run. Public verifier loading
and compilation of the registered relation remain separate costs; the second
verification process took 19.38 seconds including its cold load and teardown.

The observed first submission reconciles byte-for-byte:

| Component | Previous first proof | Compression first proof |
|---|---:|---:|
| Merkle siblings | 116,416 B | 89,952 B |
| Opened values | 68,608 B | 54,656 B |
| Terminal disclosures | 83,472 B | 22,656 B |
| Other PCS fields, framing and padding | 11,759 B | 12,179 B |
| Outer proof, statement and header | 10,293 B | 10,293 B |
| **Total** | **290,548 B** | **189,736 B** |

The predicted total was 189,558.84 bytes before PCS framing. Actual framing
and padding contribute 371 bytes; query collisions account for the remaining
difference. These two accepted sizes establish the measured milestone, not a
worst-case upper bound on every transcript.

## Validation and next work

- Linux: 37 WHIR tests and 23 adapter tests passed; formatting, the release
  build and a default-feature build check passed. Windows: all 23 adapter
  tests passed.
- The grouped-opening regression covers `[3,5]`, canonical round trips,
  changed values, changed siblings, and an invalid same-root group split.
- Both complete proofs passed public-only verification and canonical
  re-encoding. The rejection suite covers changed statements and program
  keys, altered proof bytes, truncation, trailing bytes and wrong registration,
  followed by a successful replay. Old/new profile cross-checks reject.
- Input receipts, source overlays, binary hashes and exported report hashes
  were checked. Nothing was committed or pushed.

Next, implement the contextual codec that omits reconstructible fresh values.
The first accepted compression proof carries 6,528 fresh-mask bytes and 288
queried fresh-main bytes that the earlier algebraic audit identifies as
reconstructible. That is a candidate saving of **6,816 bytes**, before any
framing change, requiring transcript-aware reconstruction and authentication
tests. The remaining fresh-main leaf values are collateral and cannot all be
omitted. Even that saving leaves a substantial gap to 128 KiB; it must not be
presented as a route that already meets the objective.

[Complete records and replay scripts](results/communication-full/README.md)
pin the measured source and public acceptance receipts. The earlier
[communication search](COMMUNICATION.md) records why this profile was selected.
