# Phase 1 feasibility accounting

Status: historical Phase 1 census and preliminary accounting, 2026-12-01.
The first conservative layout projected above the comparison size ceiling.
[Phase 3](PHASE3_STATUS.md) has since measured two verified complete
submissions at 290,516 and 289,812 bytes, with 390–395 seconds per prover call.
Use that report for observed size, latency and memory. The models below
retain their original scope and assumptions.

The subject is the Goldilocks verifier of an uncompressed Poseidon2
`VadcopFinal` leaf. The [final artifact reports](results/phase1/README.md)
describe the generated verifier consumed by this analysis.

Phase 2 has now compiled and validated the real relation:
**8,983,395 active rows**, still on a **2^24 domain**, with the modeled
three witness columns, five fixed columns and degree three. The existing
283.5-KiB comparison projection therefore remains applicable under its
stated assumptions. See the [Phase 2 report](PHASE2_STATUS.md) for actual
copy counts, index memory and full-witness validation. The conservative
construction below is retained as the Phase 1 baseline, not the compiled count.

## Actual export

| Quantity | Observed value |
|---|---:|
| Extended R1CS file | 12,149,019 bytes |
| Raw wires | 336,368 |
| Ordinary constraints | 167,454 |
| Nonconstant, nonzero stored LC terms | 381,449 |
| Custom definitions / applications | 23 / 18,202 |
| Generator input words | 46,240: 69 publics and 46,171 STARK words |
| Public output wires | 1 through 68 |
| Raw witness storage | 2,690,944 bytes |

The custom census contains 8,524 `CMul`, 2,430 conditional Poseidon2,
1,446 ordinary Poseidon2, 756 `EvPol4`, 1,536 `FFT4`, 2,052 value-selector,
and 1,458 tree-selector applications. The FFT split is 1,420 type 4 and
116 type 2. All template names are recognized; their semantics still need
the independent phase 2 implementation and validation.

The construction below budgets **9,467,473 rows**, including 70 reserved
binding rows. It therefore selects a **2^24-row domain**. The Poseidon2
applications contribute 7,998,252 rows, about 84.5% of that budget. This
identifies the first lowering task to examine; these are construction
budgets, not a compiled-row measurement or a lower bound.

At that domain, the bounded 100-bit comparison search projects **290,335
expected submission bytes (283.5 KiB)**. This exceeds the comparison
profile's 192-KiB ceiling. It does not demonstrate the 128-bit target, and
it is not evidence that every layout or parameter schedule fails.
Reducing this construction to at most 2^23 rows requires removing at least
1,078,865 budgeted rows. The corresponding tested 2^23 scenario still
projects 244.2 KiB, so crossing that domain boundary alone does not reach
the comparison ceiling.

Three unencoded witness columns occupy 384 MiB at 2^24 rows. In the selected
projection, the first scalar codeword domain has 2^27 entries per polynomial.
The eight logical source polynomials would occupy 8 GiB of encoded field
values, split between three witness and five fixed columns. This excludes
mask oracles, Merkle trees, indexes, padding/storage-policy overhead, and
workspaces. It suggests a tractable research memory footprint on the current
host, while leaving peak memory and the two-second latency target unmeasured.

The leaf flag's original signal label 69 is absent from the raw-wire map.
A separately recorded compiler diagnostic recovers the identity substitution
`69 -> 149629`, and the primary R1CS maps label 149629 to **raw wire 85**.
Phase 2 can constrain that wire to 1 for this hash-pinned artifact. A new
export needs a new checked mapping. Public outputs 1 through 68 carry the
program key and application words; they do not expose the leaf flag.

## A conservative three-column construction

Use three witness cells per row. A row enforces
`qM*a*b + qL*a + qR*b + qO*c + qC = 0`, with fixed coefficients.
Copy constraints connect equal wires across rows. The following construction
counts each multiplication or two-input affine operation as one row. It
deliberately leaves constant folding, shared expressions, and gate fusion
to the phase 2 compiler. A variable selector can raise the compiled degree
above the degree-two arithmetic relation.

For ordinary R1CS, let Q be the number of constraints and T the total
nonconstant, nonzero stored terms in their A, B, and C linear combinations.
An accumulator computes each linear combination in at most its term count
plus one row, including initialization. One further row checks A*B=C.
Thus T+4Q rows suffice for this unoptimized ordinary-constraint translation.
This counts duplicate terms independently; it is not a lower bound.

For custom gates, use these provisional per-application row budgets:

| Template | Rows at most | Construction |
|---|---:|---|
| `Poseidon2_16` | 1,972 | 600 multiplications, 150 round-constant additions, nine external linear layers of 60 rows, and 22 internal layers of 31 rows. |
| `CustPoseidon2_16` | 2,118 | The permutation plus 16 four-way scalar selections of nine rows each and two bit constraints. |
| `CMul` | 19 | Six input sums, six products, one shared difference, and six output-combination rows. |
| `EvPol4` | 110 | Five cubic multiply-add operations, each budgeted as `CMul` plus three coordinate additions. |
| `FFT4`, type 4 | 36 | Twelve affine outputs, each combining four inputs in three rows. |
| `FFT4`, type 2 | 12 | Twelve affine outputs, each combining two inputs in one row. |
| `TreeSelector4` | 29 | Nine scalar two-way selections of three rows each, plus two bit constraints. |
| `SelectValueArity4` | 38 | Twelve scalar two-way selections of three rows each, plus two bit constraints. |

A scalar two-way selection computes `delta=y-x`, `product=bit*delta`,
and `out=x+product`. A four-way selection uses three such selections.
The conditional Poseidon gate selects each output of its input permutation
from the four candidate inputs determined by the two key bits.

The width-16 permutation has eight full rounds and 22 partial rounds.
Each seventh power uses `x2=x*x`, `x3=x2*x`, `x6=x3*x3`, `x7=x6*x`.
There are 150 such powers. Each external layer uses four eight-operation
M4 blocks, four sums of four elements, and 16 final additions: 60 rows.
Each internal layer uses a 16-element sum and 16 scaled additions: 31 rows.

`EvPol4` exposes both its final output and the cubic intermediates `s` and
`acc`. The budget binds all three vectors using the emitted Estrin chain.
Replacing that gate with an output-only polynomial evaluation would omit
part of its wire interface.

These budgets are derived from pinned ProofMan
`8db05c95d94d40ddb08547afc6b96d36a541a869`, under
`setup/stark-recurser/stark2circom/circom_verifier/circuits.gl/`:
`hash/poseidon2/poseidon2.circom`, `cmul.circom`, `evalpol.circom`,
`fft.circom`, `tree/treeselector4.circom`, and `selectval.circom`.
Phase 2 must check signal order and exact equations against the generated
artifact and independent evaluators. This table is not a semantic validator.

The emitted `FFT4` parameter vector is **not in declaration order**.
The pinned Poseidon2 aggregation setup interprets it as
`[firstW, incW, scale, type]`; see
`setup/stark-recurser/plonk2pil/setups/poseidon2/aggregation.rs:270`.
Use this serialized order when classifying the census. The separate
`cg_fft4.circom` three-parameter template is not this four-parameter gate.

## Domain and memory accounting

Add the ordinary and custom budgets, then explicitly add application/public
binding rows and any compiler-required rows. Call the resulting row budget R.
The arithmetic domain is the next supported power of two N at least R;
padding does not disappear from memory or proof accounting.

For the first numerical scenario, reserve 70 rows: one per exposed output
(68), one for leaf flag 1, and one for the constant wire. The compiler alias
report supplies the flag's raw-wire identity. The numerical reservation is
not a claim that an unimplemented compiler has no other overhead.

A sparse, verifier-computed instance column can supply expected public values
in the arithmetic relation, with zero entries elsewhere. This gives a
five-fixed-column scenario (`qM`, `qL`, `qR`, `qO`, `qC`). A layout that instead
uses an additional fixed public-row selector requires a separate six-column
scenario. Count the public terminal claims and commitment groups accordingly.

Three Goldilocks witness columns alone require 24N bytes. Retaining W raw
Circom wires requires another 8W bytes. Each additional dense base-field
index or scratch column requires 8N bytes; each quadratic or cubic extension
column requires 16N or 24N bytes, respectively. These are components, not
peak-memory estimates. Copy indexes, fixed columns, masking, encoded sources,
Merkle trees, and concurrent workspaces must be counted separately.

Check every encoding and masking domain against Goldilocks two-adicity,
not only N. Phase 2 supplies actual compiled counts and allocation shapes.

## Preliminary complete-proof scenarios

The [projection utility](tools/size_projection/README.md) now evaluates
three-column Goldilocks/quadratic scenarios using Hypercat's native parameter
and opening-size APIs. It includes the outer payload and application framing.
The following are selected outputs from its bounded search, rounded to KiB:

| Arithmetic domain | Expected modeled submission | Three unencoded witness columns |
|---|---:|---:|
| 2^18 rows | 124.5 KiB | 6 MiB |
| 2^20 rows | 154.1 KiB | 24 MiB |
| 2^22 rows | 196.4 KiB | 96 MiB |
| 2^23 rows | 244.2 KiB | 192 MiB |
| 2^24 rows | 283.5 KiB | 384 MiB |

These scenarios use five fixed gate columns, active copy width three,
compiled degree three, and a 100-bit comparison filter. They are conditional
on full-rate agreement and a declared global authentication bound. Privacy
is evaluated separately in the interactive ideal-primitive model. They do
not establish Fiat–Shamir security or the 128-bit target profile.

The [recorded results](tools/size_projection/results.txt) include all tested
dimensions, selected queries and rates, mask counts, and expanded domains.
At dimensions 25 and 26, the tested schedules have especially large final
query counts. Those results are not a lower bound or an optimized frontier.
Unencoded witness-column storage is only one memory component.

The actual census selects the 2^24 scenario under this row construction.
The construction is conservative, and the byte search is limited. Neither
an over-budget scenario nor an under-budget scenario establishes the eventual
compiler and codec outcome.

## Remaining accounting

Use the design's source-derived outer-payload formula with the actual row
dimension, active copy width, compiled degree, and fixed-gate terminal count.
That formula alone omits the PCS and cannot establish a complete-byte target.
The projection includes a modeled ZK-WHIR opening and framing; the actual
codec must account for every transmitted field, commitment, and byte.

The design's 192-KiB objective and 128-KiB stretch target remain engineering
targets. A larger circuit does not justify weakening the soundness or privacy
profile. Parameter calibration and complete serialization measurements remain
phase 3 and phase 4 work.
