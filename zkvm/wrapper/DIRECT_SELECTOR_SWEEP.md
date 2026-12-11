# Communication sweep after direct selectors

Follow-up: the [latency-size experiment](LATENCY_SIZE_EXPERIMENT.md) verified
134.94/135.25-KiB proofs in a mean 158.20 seconds. The measurements below remain
the original search projections. Grinding averaged only 0.161 seconds in that
experiment, motivating further grinding-only tuning before source-domain growth.
That [follow-up](GRINDING_MARGIN.md) verified 124.33/124.83-KiB submissions.

The three-source, five-claim wrapper has configurations projecting below
**128 KiB for the complete compact submission**. The cheapest nonce-work
configuration below that threshold in this search projects **127.08 KiB**, but
doubles the initial source codeword storage and requires **9.41 times** the
baseline's expected nonce trials. For the low-latency objective, first test the
**134.65-KiB** candidate, which preserves initial source storage and requires
2.82 times the expected nonce trials.

These are shape-only projections, recorded on 2 December 2026. No candidate
proof or timing was generated, and the accepted wrapper parameters remain
unchanged. [Replay records](results/direct-selector-sweep/README.md) include the
complete search output, selected records and calibration checks.

## Complete size and work comparison

Every size includes the outer proof, PCS encoding, header and application
statement. All rows below use fold and source-leaf arity 16, terminal dimension
256, fresh-main leaf width 4, and separate final-round commitments.

| Configuration | Expected KiB | Fold/query grinding bits | Initial/mask log blowup | Expected nonce trials relative to baseline | Initial source codewords | Retained mask state |
|---|---:|---:|---:|---:|---:|---:|
| Accepted baseline model | 146.043 | 16/20 | 3/11 | 1.00 | 3 GiB | 192.04 MiB |
| Mild experiment | 138.749 | 17/21 | 3/12 | 2.00 | 3 GiB | 384.04 MiB |
| Recommended latency experiment | **134.651** | **20/21** | **3/12** | **2.82** | **3 GiB** | **384.04 MiB** |
| Size-target experiment | **127.075** | **21/23** | **4/12** | **9.41** | **6 GiB** | **372.04 MiB** |
| Smallest expectation in search | 123.895 | 23/24 | 4/12 | 22.59 | 6 GiB | 372.04 MiB |

The accepted baseline's two actual submissions were **145.266 and 145.297
KiB**. Query positions determine shared Merkle paths, so an expectation need
not equal an individual proof size. The size-target experiment has only
947 expected bytes of headroom. Its projection does not establish a maximum
size or guarantee that every proof fits 128 KiB.

The initial source tree occupies approximately 512 MiB at log blowup 3 and
1 GiB at log blowup 4. Codeword and retained-mask counts are storage components,
not peak RSS or complete workspace estimates. The accepted prover's measured
peak was about 36.98 GiB. Increasing the source blowup also increases encoding
and hashing work.

For these schedules there are four fold nonce searches and four query nonce
searches. Under the ideal random-oracle work model, expected trials are
`4 * 2^fold_bits + 4 * 2^query_bits`; the baseline is 4,456,448 trials. The
opening reduction has no grinding nonce. The final query nonce is shared by
main and mask challenge derivation, so there is no extra nonce search per mask
group. The sweep checks this event count against the codec's fixed nonce
payload for every candidate. Trial ratios exclude arithmetic and tree work,
and do not predict elapsed-time ratios.

## What the search establishes

The coarse grid attempted 38,400 shapes and accepted 6,090 under the implemented
geometry and conditional security checks. It varies arity 4/8/16/32, terminal
dimension, initial and mask blowup, fresh-main leaf grouping, joint final
commitments, claim capacity, and six grinding budgets. The refinement attempted
360 shapes and accepted 315, fixing arity 16 and terminal dimension 256 while
varying fold grinding from 16 through 24 bits, query grinding from 20 through
24 bits, initial log blowup 3/4, and mask log blowup 10 through 13. Exact grids
are in the pinned sweep source. These finite grids do not establish a global
optimum or runtime feasibility of every admitted shape.

Reducing the baseline's claim capacity from ten to the actual five does not
change its byte projection or query schedule. Fresh-main leaf widths two and
four tie in expected bytes for that schedule; width four uses the smaller tree.
At baseline grinding, the refined search's best expectation is about 145.517
KiB, obtained by quadrupling mask storage. That saves only about 538 expected
bytes. Parameter tuning at the current grinding budget does not close the
remaining size gap in this search.

The recommended experiment changes round query counts from `[28,15,13]` to
`[28,14,11]`, final queries from 18 to 12, and mask queries from eight to seven.
The size-target experiment uses `[20,12,10]`, twelve final queries and seven
mask queries. Higher grinding and lower code rate permit fewer queries under
the conditional bound; larger mask codewords likewise reduce mask-query cost.

## Calibration and security scope

The baseline model reproduces the accepted proof's **34,464 fixed PCS payload
bytes**, **2,642 framing bits**, and **331 framing-plus-padding bytes**, as well
as its **10,213 non-PCS bytes**. Its expected total is 149,547.866 bytes, compared
with actual totals 148,752 and 148,784. Exact fixed-byte agreement is checked
against both independent wire audits. Two samples do not validate a size
distribution or justify subtracting the observed discrepancy from candidates.

The baseline's complete conditional interactive knowledge bound matches the
accepted ledger at **100.581203 bits**. The recommended experiment gives
**100.133784 bits**, the size-target experiment **100.306144 bits**, and the
smallest searched expectation **100.756330 bits**. All selected candidates
preserve the requested 100-bit comparison threshold, with approximately
127 bits of statistical honest-verifier privacy under ideal primitives.

These bounds retain the full-rate agreement conjecture, the aggregate
128-bit BLAKE3 binding assumption (including selector-table binding), and the
interactive-model limitation of the Fiat–Shamir ledger. A parameter search is
not a new security proof. **128 KiB is a communication target; these results
do not implement the planned 128-bit security profile.**

## Next implementation experiment

Give the recommended schedule a distinct registered parameter identity, run
small full/compact round-trip and rejection checks, then generate a complete
proof on the pinned host and verify it with the parameterized public verifier.
Keep the accepted profile available for replay. Measure grinding, encoding,
hashing, total proving time and memory separately, with one benchmark running
at a time. Use the measured cost to decide whether to test the 127.08-KiB
schedule next; do not adopt a projected candidate as the default yet.
