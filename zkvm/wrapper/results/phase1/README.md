# Phase 1 FinalCompressed circuit reports

These reports describe the generated Goldilocks verifier for the
uncompressed Poseidon2 `VadcopFinal` setup.

The actual L2 proof and matching raw witness passed the
[Phase 1 acceptance checks](../../PHASE1_STATUS.md). These JSON reports
describe public circuit structure; proof-dependent receipts remain in the
private artifact cache. In particular, the wire-ABI report itself does not
claim to have checked raw witness values.

- [Fixture profile](profile.json) pins the ELF, independently obtained setup
  and program keys, and the complete public-word encoding. It contains no
  input, inner proof, raw witness, or witness-dependent receipt.

- [Circuit artifact manifest](circuit-artifacts.json) records the setup metadata,
  generated files, and frontend tools by SHA-256.
- [Witness library build provenance](frontend-build-provenance.json)
  identifies the native C++ compiler, Makefile, helper sources, and
  Goldilocks sources used to build the shared library.
- [Census](census.json) records 336,368 wires, 167,454 ordinary constraints,
  and 18,202 custom-gate applications across 23 definitions.
- [Row estimate](row-estimate.json) applies the unoptimized three-column
  model with a 70-row reserve. See the [feasibility report](../../FEASIBILITY.md).
- [Wire ABI](wire-abi.json) records the generated library's 46,240-word
  input length, raw witness size, and public output wire range. The full
  Circom witness-to-signal map matches the R1CS wire-to-label map.
- [Generator input map](generator-input-map.json) confirms that the
  first 69 words populate `publics`, starting at signal label 69. The first
  STARK input, `root1`, follows at label 138.
- [Leaf flag map](leaf-flag-map.json) records the compiler's identity
  substitution from label 69 to label 149629. The primary R1CS maps
  label 149629 to raw witness wire 85. The report binds that conclusion
  to the primary wire map, generated inputs, diagnostic compiler
  invocation, and symbol and substitution outputs.

The leaf flag is eliminated as a direct wire under Circom `--O2`. The
identity substitution was observed in a separate diagnostic compilation
using the same optimizer and compiler, with symbol and substitution
outputs enabled. The primary export retains the stock compiler flags.
Phase 2 can enforce the leaf flag on wire 85 when it imports this
hash-pinned R1CS. Regenerated circuits need their own checked mapping.
