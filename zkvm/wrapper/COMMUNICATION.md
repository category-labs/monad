# Communication target investigation

Implemented result: [the compression integration](COMPRESSION_INTEGRATION.md)
produced two verified submissions of 185.29 and 184.10 KiB, meeting the
192-KiB comparison ceiling. The investigation below records the preceding
search and its projections.

Status: 1 December 2026. The accepted prover remains the 157.42-second
baseline. This investigation adds a byte auditor and a shape-only parameter
sweep; it changes neither the production profile nor its verifier. No new
proof was generated.

The next integration should target the **192-KiB comparison ceiling** with
five-column fixed commitments and a smaller terminal polynomial. The size
model predicts about **185.1 KiB** for the fold-16 candidate, or **183.4 KiB**
for fold 8, before PCS codec framing. Neither prediction is a measured proof
or a worst-case bound. The **128-KiB comparison objective remains open**.

## Targets and measured bytes

These candidates retain the existing conditional **100-bit** comparison
security profile. The separate 128-bit profile has a 192-KiB objective and a
256-KiB ceiling; this search does not implement that profile. See
[the design targets](../ZK_WRAPPER_DESIGN.md).

The auditor parses both submissions from the last accepted full run. Their
sizes and package IDs match the public-only verification receipts. It emits
counts and hashes, not field values, and is not a cryptographic verifier.

| Component | First accepted submission, bytes |
|---|---:|
| Merkle siblings | 116,416 |
| Opened field values | 68,608 |
| Terminal polynomial and mask disclosures | 83,472 |
| Other PCS fields, framing and padding | 11,759 |
| Outer proof, application statement and header | 10,293 |
| **Complete submission** | **290,548** |

The second submission is 288,756 bytes; only its sibling count differs in
this breakdown. The main terminal polynomial contributes 65,536 bytes.
Removing every sibling from the first submission would still leave 174,132
bytes, so authentication compression alone cannot reach 128 KiB with the
other fields unchanged.

## Parameter search

The sweep considers fold arities 4, 8 and 16, several terminal dimensions,
initial inverse rates 2 through 32, four mask blowups, three fresh-main leaf
widths, four grinding budgets, and the existing joint-final-commitment flag.
It accepts 855 of 4,320 schedules. The RS backend used by the sweep exposes
only geometry; it allocates no codewords, twiddles or prover workspaces.

The model includes the outer proof and submission overhead, all PCS field
payloads, roots, nonces, and expected Merkle multiproofs. It excludes PCS
count/flag framing and byte padding. Those were 303 bytes in the first
accepted proof and must be recounted for each new shape. Query collisions
also change actual lengths. No projection is an upper bound.

As a calibration check, the baseline predicts 290,335.02 bytes before that
framing, versus 290,548 emitted bytes including framing. Its fixed PCS
payload is exactly 94,928 bytes, matching the audit. Its complete conditional
soundness bound also reproduces the accepted ledger, 100.00485386787956 bits.

Simply adding folds at the original parameters fails the soundness
calculator. In this STIR schedule, a switch reduces degree by the fold arity
but halves the domain size. Later rates therefore become much smaller. The
full-rate agreement error contains a term proportional to inverse rate
squared; eventually the agreement bound becomes unusable. More grinding
allows the smaller terminal stages below without lowering the requested
security. This is a parameter tradeoff, not a new security argument.

## Integration candidates

Both candidates keep initial log blowup 3, mask log blowup 11, fresh-main leaf
width 4, fold/query grinding 16/20, and joint-final commitments disabled.
Both use source groups `[3,5]`: three witness columns and five fixed columns.
The fixed-column group requires the implementation extension below.

| Property | Fold 16: first integration | Fold 8: comparison |
|---|---:|---:|
| Terminal log dimension | 8 | 9 |
| Main terminal disclosure | 4,096 B | 8,192 B |
| Intermediate query counts | 28, 15, 13 | 28, 17, 13, 12 |
| Final / mask queries | 18 / 8 | 13 / 8 |
| Expected submission with existing `[3,3,2]` groups | 205,085.19 B | 204,234.36 B |
| Expected submission with `[3,5]` | **189,558.84 B** | **187,812.01 B** |
| Expected headroom below 192 KiB, before framing | 7,049.16 B | 8,795.99 B |
| Complete conditional interactive soundness | 100.58120 bits | 100.41417 bits |

The outer union bound uses the pinned relation's unchanged sumcheck,
permutation, batching and masking terms, plus the candidate PCS bound and
the existing aggregate BLAKE3 binding assumption of at most `2^-128`.
The honest-verifier privacy bound remains about 127 bits under the existing
ideal-primitive model. These are shape-level ledger calculations, not a new
formal proof or verifier calibration. The existing full-rate assumption and
Fiat-Shamir qualification remain in force.

Start with fold 16 because it retains the existing first-source geometry and
uses one fewer code switch than fold 8. Fold 8 saves another 1,746.83 expected
bytes but doubles first-source leaf count at the same initial codeword size.
Both retain the baseline's 1-GiB initial codeword per source polynomial;
this is not a claim that peak memory stays constant. Their retained mask
projections are approximately 192 and 204 MiB respectively. Raising fold
grinding from 12 to 16 and query grinding from 16 to 20 multiplies expected
nonce trials by 16 at each affected event. Runtime must be measured.

## Required changes and acceptance

Goldilocks/BLAKE3's aligned leaf compressor already accepts five columns.
WHIR caps grouped commitments at three in its PCS interface, commitment
state, opening dispatch, verifier grouping and grouped-commitment codec.
Extend these paths to width five while retaining independent randomized RS
columns, ordered leaves, and all queried values. This eliminates one fixed
tree's authentication frontier. The projection uses the existing row-batched
size calculator with two source groups; it does not assume a compression of
the field values themselves.

The concrete implementation sequence is:

1. Add width-five grouped commitment/opening support and focused round-trip,
   altered-value, altered-sibling and invalid-grouping checks.
2. Add a separately identified comparison profile for the fold-16 schedule.
   Update the adapter's package/group validation, regenerate registration,
   and run the complete public-verifier security calibration.
3. Generate two full proofs sequentially. Verify both in a separate process,
   exercise the rejection suite, audit exact complete bytes, and measure
   latency and peak memory. The old pinned profile remains a regression
   control; its verifier cannot accept a new parameter identity unchanged.
4. Compare fold 8 only after that run. Count framing and actual query
   collisions before declaring the ceiling met. Keep pursuing the 128-KiB
   objective separately.

## Smaller or more invasive alternatives

- **Contextual omission of reconstructible fresh values:** about 6,512 bytes
  in the accepted baseline, comprising 5,888 fresh-mask bytes and 624 queried
  fresh-main bytes. Collateral leaf values generally cannot be omitted.
  This needs a versioned decoder that replays transcript/query derivation and
  reconstructs values before authenticating the original leaves. The saving
  must be recomputed for a new schedule; it is not added to the table.
- **Direct fixed-column evaluation:** removes the five fixed PCS sources,
  but the existing dense reference adds about 83.9 million quadratic-field
  fold steps to verification. The current parameter ID binds fixed roots,
  not raw fixed values, so the new policy must explicitly bind the registered
  circuit data before challenges. Defer until an efficient public evaluator
  exists. Public fixed columns do not by themselves make the current blinded
  RS codewords reconstructible; the registration lacks their encoding coins.
- **Joint final commitment:** already implemented, but requires the final
  main and switch-mask row counts to agree. The pinned profile fails that
  alignment. Globally increasing mask blowup has costs and does not improve
  the minima selected here. Five of six baseline mask groups already share
  carried/fresh authentication frontiers.

[Records and replay instructions](results/communication/README.md) include
the exact byte audit, full search output and selected candidates. Nothing
has been committed or pushed.
