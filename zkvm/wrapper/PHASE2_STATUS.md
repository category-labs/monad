# Phase 2 acceptance report

Completed 2026-12-01 using Sol workers. The [adapter](adapter/README.md)
compiles the captured ZisK verifier into a complete three-column Hypercat
relation. The real Phase 1 raw witness satisfies every compiled gate and
copy constraint. All Phase 2 exit criteria in [PHASES.md](PHASES.md) are met.
No outer proof was generated; that integration belongs to Phase 3.

## What the implementation enforces

The importer reads all five extended-R1CS sections. It preserves every
ordinary equation and lowers all seven custom families, including all
23 definitions and their parameter sets. Unknown templates, invalid
parameters, noncanonical fields, malformed ranges and oversized inputs
are rejected. The [gate specification](adapter/GATES.md) records the exact
serialized signal order verified against the pinned compiler symbols.

Each row independently enforces
`qM*A*B + qL*A + qR*B + qO*C + qC - I = 0`.
Five fixed columns hold the coefficients; three witness columns hold
values; one verifier-known instance column supplies expected public values.
Including coefficient factors, the compiled gate degree is three.
Copy cycles connect repeated logical wires. The row definition and witness
placement depend only on the circuit and registered profile.

The profile fixes the SHA-256 identity of the generated R1CS, which embeds
the setup root. It separately pins the authorized guest program key. The
relation enforces constant wire 0 = 1, leaf-flag wire 85 = 1, and all 68
exposed outputs. Their expected values come from the registered key and
all 209 statement bytes, followed by the specified 47 zero bytes. The
verifier-side constructor covers every one of the 64 output words.

The library produces an immutable `MlPlonkCircuit` and deterministic
`Relation.rows` placement map. The canonical row digest is
`15f548b97be1711506a514c1feea4bf1b3714b4497e9935ea80f3f815b7e5da9`.
These objects are currently generated in memory. Owned persisted verifier
material and complete-proof serialization remain Phase 3 work.

## Validation evidence

The accepted run used the exact R1CS and raw witness from Phase 1. Before
launch, the driver checked the source manifests, executable, circuit,
native fixture and private receipt chain. The root audit independently
confirmed the raw witness and expected statement hashes against the
accepted private receipt, matched the public report, and checked that the
local adapter sources match the remote build manifest.

The executable checked all 167,454 ordinary source equations and all 18,202
custom applications before lowering. The custom evaluator uses independent
canonical integer arithmetic; cubic multiplication uses polynomial
convolution rather than the compiler's six-product formula. The generated
assignment then passed the actual Hypercat gate program and compiled copy
permutation over the full padded domain.

All 19 tests passed both locally and in the locked Linux release build.
They cover:

- Exact native Poseidon2 vectors, all four conditional permutations, both
  FFT kinds, cubic multiplication, and all EvPol4 outputs and intermediates.
- Every custom output coordinate, consistently corrupted lowering wires,
  and non-Boolean selector keys with equal candidates.
- Ordinary multiplication, constants, empty combinations, repeated terms
  and cancellation; malformed parser inputs and resource limits.
- Separate gate, fixed-coefficient, public-value and copy-only mutations;
  deterministic placement and builder rejection without state corruption.

On the real fixture, each of the 68 expected public values was changed
individually and rejected. The executable also rejected altered constant
and flag cells, one output cell per custom family, and a coordinated
two-cell mutation that preserved its arithmetic equation but violated the
compiled copy permutation. Output-cell mutations are integration checks;
the isolated differential tests supply the gate-specific evidence.

This is implementation validation against pinned source semantics and
artifacts. It is not a formal compiler-correctness proof or a security
analysis of ZK-HyperPlonk, ZK-WHIR, or the inner ZisK chain.

## Actual shape and feasibility

| Quantity | Accepted result |
|---|---:|
| Ordinary lowering rows | 461,089 |
| Custom lowering rows | 8,522,236 |
| Constant, flag and public binding rows | 70 |
| Total active rows | 8,983,395 |
| Padded domain | 16,777,216 = 2^24 |
| Raw / total logical wires | 336,368 / 9,014,953 |
| Selected witness / fixed / instance columns | 3 / 5 / 1 |
| Compiled degree / active copy width | 3 / 3 |
| Copy classes / participating cells | 8,963,873 / 25,765,731 |
| Participating cells / copy-domain cells | 51.19% |
| Dense index arrays | 1,476,395,008 bytes = 1.375 GiB |
| Three dense witness columns | 402,653,184 bytes = 384 MiB |
| Optional dense instance column | 134,217,728 bytes = 128 MiB |
| Row IR / logical assignment | 503,070,120 / 72,119,624 bytes |

The [machine-readable report](results/phase2/relation.json) splits all
custom rows by family. Poseidon2 and conditional Poseidon2 together use
8,060,268 rows, approximately 89.7% of the active relation.

The implementation uses 484,078 fewer rows than the conservative Phase 1
budget, but remains above 2^23. Its domain, column counts and degree match
the tested 2^24 size scenario. The preliminary 100-bit comparison projection
therefore remains 290,335 expected submission bytes (283.5 KiB), exceeding
the 192-KiB comparison ceiling. This is still a model, not a serialized
outer proof. It does not establish the 128-bit target profile.

One diagnostic run on Peach's Ryzen 9 7950X completed in 5.50 seconds with
3,243,096 KiB peak RSS (about 3.09 GiB). That run includes source checks,
relation/index construction, witness placement, full validation and
rejection checks. It contains no outer proving and is not a benchmark or
a measurement of warm batch latency. The checker uses a sparse public
instance; the dense instance size above describes materializing it for
the existing proving API.

## Reproduction and next phase

Public counts and exact source/tool identities are under
[results/phase2](results/phase2/README.md). Hypercat remains at commit
`75cf1cdbf640fc51c8947acfe895887140b14b47` with the recorded preexisting
changes. Anne's source remains pinned at
`3e01251d5df91144c1a8cd282bc3a53a44ed394a`. Neither repository was committed
or pushed, and guest semantics were unchanged.

The private Peach cache is
`/home/prindal/.cache/zisk-wrapper-phase2`. It contains the complete source
snapshot, isolated Cargo build/cache, locked build and test logs, accepted
binary, and `run-validation.sh`. The accepted run is
`runs/validation.lK37oCVX`; its witness-dependent `private-receipt.json`
remains mode 0600. No benchmark ran.

Next: Phase 3. Attach this validated relation and witness placement to the
existing Goldilocks/quadratic ZK-HyperPlonk and ZK-WHIR implementation,
provide the canonical complete-proof codec and public verifier package,
then produce and independently verify the first complete wrapper proof.
Keep the size miss explicit while getting the full path working. Anne's
application-authorization dependencies remain unchanged.
