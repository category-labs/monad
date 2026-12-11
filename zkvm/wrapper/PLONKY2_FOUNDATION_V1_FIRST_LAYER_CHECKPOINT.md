# First-layer proof progress — 2026-12-08

The user clarified the deliverable: prove the first wrapper as a general
construction, eventually instantiated on the direct ZisK verifier. A small
worked instance is acceptable. Repeated experiments and parameter iteration
do not replace discharged proof obligations.

This checkpoint adds the following mathematical arguments:

* [General decoder and composition](PLONKY2_FOUNDATION_V1_GENERAL.md): an
  explicit interpolation multiplicity for every positive Johnson gap,
  complete root/tuple enumeration and its cutoff error. The 8,192-row
  example keeps its original extractor multiplicity and protocol parameters.
* [Public-input correspondence](PLONKY2_FOUNDATION_V1_PI_BINDING.md): induction
  through the actual Poseidon gate, equality of the native and circuit hash
  computations, and the exact-input collision reduction. An exact 144-entry
  linear-identity check supports the optimized native MDS correspondence.
* [Builder correspondence](PLONKY2_FOUNDATION_V1_REGISTRATION.md): selector
  activation and degree, copy-class cycles and distinct labels, and mask
  isolation/sampling, under explicitly stated gate and caller premises.

These are source-level mathematical proofs, not formal verification. The
general composition relies on the recorded F1–F6 lemmas. Their concrete
application premises have not all been discharged. The governing status
now states that concrete F7 implementation instantiation is open.

No actual registration matching the complete frozen F7 profile has been
certified. The preserved direct ZisK verifier has 524,288 rows; its old outer
recursive verifier is not the first-layer application. No source, protocol
parameter, or optimization change was made, and no native proving job ran.

The quantitative Poseidon assumption is separate from the missing code
proofs. Its exact fixed-arity game and preprocessing convention must cover
the full reduction resources. The currently recorded reduction allowance
does not give a justified useful numerical Poseidon bound. The exact-input
reduction itself is proved; a numerical hash-security claim is not.

## Preservation and replay

The local package is
`C:/Users/peter/Documents/zisk-wrapper-private/baselines/zisk-foundation-first-layer-20261208-01.zip`.
It includes the corrected and added notes, the full pinned backend, checkers,
certificates, retained dependency papers and reproduction commands. It contains
no private witness or generated proof. The older F7 package remains immutable.

The assembly script, archive checksum, member verification and clean-restore
replay receipt are preserved under
`C:/Users/peter/Documents/zisk-wrapper-private/foundation-first-layer-20261208-01/`.
The receipt is `validation.json`. Replay uses the extracted backend and
documentation, without a server or the original source checkout.

The PI checker establishes exact coefficient identities and range bounds on
manually transcribed expressions, not sampled inputs. Its all-source hash
check binds that manual audit to the pinned backend. Replaying F2–F7 checks
arithmetic and provenance; it does not discharge registration/application
premises or prove collision hardness.

## Next obligation

Discharge the builder lemmas' gate-specific and caller premises for the
first-layer registration. Then finish both verifier APIs and the public
failure interface, and prove the direct ZisK statement/witness projection.
Check that actual registration's finite inequalities and budgets under the
general theorem. Keep optimization paused, and do not call the complete
implemented security theorem closed before these obligations are proved.
