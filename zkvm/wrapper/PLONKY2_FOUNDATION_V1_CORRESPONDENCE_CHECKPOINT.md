# Full-source and algorithm correspondence checkpoint — 2026-12-08

This checkpoint follows the [first-layer proof checkpoint](PLONKY2_FOUNDATION_V1_FIRST_LAYER_CHECKPOINT.md).
It discharges additional source-level implications while retaining the
architecture, frozen numerical example and all 221 backend source files.

The [compiler theorem](PLONKY2_FOUNDATION_V1_COMPILER.md) proves both
directions between the complete registered extended R1CS and its compiled
gate relation. It covers 167,454 ordinary constraints, 386,632 stored linear
terms, and all 18,202 applications of the seven custom-gate families. The
proof derives each gadget identity, establishes all five backend gate
semantics/degrees, and accounts for target allocation, constants, copy
connections and caller assignments. It is not a claim about only a toy
source or about honest witness tests.

The [verifier/prover proof](PLONKY2_FOUNDATION_V1_VERIFIER.md) establishes:

* Structured acceptance implies the F3–F5 mathematical predicate.
* Compact-byte acceptance produces a structured proof satisfying that same
  predicate; omitted values and shared authentication paths cannot bypass it.
* The honest prover's polynomial, mask, salt, fold, transcript and bounded
  failure process matches the F6 algorithm under its stated entropy,
  registration, caller and observation premises.

These are manual source-level mathematical proofs, supported by the pinned
code and existing exact algebraic checks. They assume correct primitive
arithmetic, compiler/runtime execution and the expressly stated hash/entropy
model. They are not formal verification or an independent external audit.

The [artifact inventory](results/plonky2-foundation-v1-compiler-certificate.json)
authenticates 47 compiler/adapter/configuration source files against the
preserved 1,414-file inventory, verifies all 221 foundation backend files,
and parses the entire exact public R1CS. It confirms gate parameters,
signal arities, wire/coefficient ranges, the flag alias and registered
program identity. This supports the theorem's provenance, not its logical
proof by experimentation. No witness or proof packet was read.

## Concrete integration is still open

The preserved leaf uses 80 routed wires and stock blinding. The foundation
constructor requires 37 routed wires and its separate terminal mask path.
The old leaf's 524,288-row measurement is consequently not a foundation
instance. The source-lowering proof transfers across those packing layouts,
but actual foundation registration does not yet exist for this source.
Changing the wire count after slot allocation would be incorrect; the
correct configuration must be selected before lowering.

The native prover also returns detailed errors. F6 assumes one public
failure symbol and no exposure of private intermediate traffic. That
application boundary must be integrated before making its ZK claim.
Finally, the exact Poseidon binding assumption remains without a justified
useful numerical bound at the full extraction-resource allowance.

Thus the first-layer mathematical and source implications have advanced,
but concrete F7 instantiation and application integration are not closed.
No existing 37 KB recursive packet is newly certified by this checkpoint.

## Durable local evidence

Archive:
`C:/Users/peter/Documents/zisk-wrapper-private/baselines/zisk-foundation-correspondence-20261208-01.zip`.

Assembly code, member checksums, clean-restore replay logs and archive digest:
`C:/Users/peter/Documents/zisk-wrapper-private/foundation-correspondence-20261208-01/`.
The final receipt is `validation.json`.

The package retains the foundation notes, pinned backend and dependency
papers, and adds the exact compiler-source subset, complete source inventory,
public R1CS, registration profile and historical compilation report. It
contains no witness or proof packet. Replays use only extracted files.
Older archives remain unchanged. No native proof job, benchmark, parameter
search or optimization was run.

Next: construct/authenticate an actual foundation registration and its public
packet/common-failure interface, applying these proofs. A small registration
may instantiate the frozen 8,192-row calculation; it cannot certify the
complete ZisK source. Its larger instance must separately satisfy the
general theorem's finite hypotheses and explicit budgets.
