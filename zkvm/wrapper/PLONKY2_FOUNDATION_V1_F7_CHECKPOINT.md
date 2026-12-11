# F7 checkpoint — 2026-12-08

This is the historical worked-profile checkpoint. The subsequent
[general statement](PLONKY2_FOUNDATION_V1_GENERAL.md) and
[PI correspondence proof](PLONKY2_FOUNDATION_V1_PI_BINDING.md) clarify that
concrete implementation instantiation remains open. No actual registration
matching the full F7 profile is certified. The immutable archive below
retains the original notes and arithmetic evidence; it is not an application
security certificate.

The [standalone theorem](PLONKY2_FOUNDATION_V1_THEOREM.md) assembles F1–F6
for the fixed saved domain/degree/query profile. Architecture, parameters,
and all 221 pinned backend source files are unchanged. This is an internally
reviewed conditional mathematical theorem, supported by arithmetic checks;
it is not machine-checked verification or an external audit.

For the existing illustrative gate-slot cap of 123 and a total external-RO
call budget of 2^64, the ROM/algebra extraction-failure bound is about
2^-37.13213. Exact public inputs add the concrete Poseidon binding advantage
at the full extractor/reduction budget. That numerical advantage has not
been established. The digest-relation theorem needs no PI term. Neither
claim certifies a 128-bit instance or an actual ZisK registration.

The F6 privacy bound, for at most 2^64 observer queries in each phase,
is about 2^-109.79055. Honest completeness failure has the same dominant
denominator-abort term. Sampling and grinding failures are accounted for
under their respective experiments, without adding them twice to ZK.

F7 specifies a full-list decoder, a finite cutoff with failure below 2^-218,
and explicit log-processing, extraction, simulation, and memory budgets.
The decoder has a deliberately conservative field-operation cap below
2^102; this is a proof resource allowance, not an implementation measurement.
Public gate/hash costs and input/oracle-table storage are stated separately.
No prover, decoder, extractor, or simulator was implemented. No native proof
job, benchmark, parameter search, or optimization was run.

## Durable local package

Archive:
`C:/Users/peter/Documents/zisk-wrapper-private/baselines/zisk-foundation-v1-theorem-f7-20261208-02.zip`

SHA-256:
`730edebfd84b5fa8490cadae1b1ec52474e684082e84bd03ff5ae9587fc16687`

The package contains 252 members and 2,320,094 bytes: F1–F7 notes, all pinned
backend source, six checkers and certificates, retained F2/F6/F7 dependency
papers, reproduction instructions, and member hashes. It contains no private
witness or generated proof. No server or original checkout is required for
the arithmetic replay. Native build dependencies and a ZisK witness bundle
are not included in this mathematical-analysis package.

Every member checksum was verified after archive creation. A clean extraction
reproduced all six F2–F7 certificates exactly as parsed JSON. Logs, replay
outputs, paper metadata, preservation code, and validation results are under:
`C:/Users/peter/Documents/zisk-wrapper-private/foundation-theorem-f7-20261208-02/`.
The preceding `-01` package is retained; `-02` explicitly limits the theorem
and decoder constants to the frozen saved profile.

The [F7 certificate](results/plonky2-foundation-v1-theorem-certificate.json)
records exact fractions, interpolation dimensions, decoder cutoff and cost,
the call-budget table, completeness/privacy accounting, encoder verification
cost, and source pins. Finite arithmetic checks support the written theorem;
they do not prove its general logical steps by testing examples.

## Next obligation

Proceed with F8: map both verifier APIs, registration semantics, gate and
public-input implementations, and failure handling to the theorem's premises.
F9 must establish the actual ZisK statement/witness projection and profile.
Concrete numerical Poseidon security remains separate. Do not infer recursive
security or a 37 KB standalone ZisK proof from this foundation checkpoint.
