# Source and geometry audit for terminal-only masking

The terminal-only repair adds 512 rows to the frozen terminal circuit
before padding. Retaining the concrete high-rate child verifier and the
registered public-input wiring bounds the repaired circuit at 8,192
rows. The corresponding compact packet ceiling is 39,915 bytes with
the revised codec and the specified two-fold schedule.

## Paired mask rows require permutation edges

The restored `circuit_builder.rs` has SHA-256
`626662c8d7e6274b2eba38dd388e54ec79b5387c0b7765eb4c41a02d131115df`.
In `blind()` at lines 927–974, each routed wire of the first row in a
mask pair gets a random witness value. The builder calls
`generate_copy` to repeat it in the second row. At lines 514–516,
`generate_copy` installs a `CopyGenerator`. The generator reads one
witness value and writes the other. The method `connect` at lines
522–533 instead registers a `CopyConstraint`. During preprocessing,
`sigma_vecs` merges only the registered `copy_constraints` into the
permutation forest at lines 999–1031.

The frozen pairs have no registered permutation edge. At a paired
position in routed column `j`, both the identity label and the sigma
label are therefore `k_j x`. On a successful denominator branch the
two factors agree, so their ratio is one. The grand product and partial
products gain no randomness from those mask pairs. Conditioning on
denominator success can still affect the mask distribution. This
invalidates the prior application of the paired-row mixing argument
to the frozen leaf. It does not establish leakage from the frozen
packet.

The proposed terminal builder explicitly calls `connect` for each
routed column in each fresh adjacent pair and generates a shared honest
witness value. With the two targets isolated from other copy constraints,
the permutation forest gives a two-cycle for that column. Thus the
first ratio has distinct identity and sigma labels, and the second
ratio is its inverse. The terminal privacy analysis requires these
cycles. Registering the copy constraint appends an edge and consumes
no circuit row. [Terminal transcript analysis](PLONKY2_FULL_TRANSCRIPT_ZK.md)

## Frozen terminal registration

The saved report is pinned by SHA-256
`c907d5f0238add43fc407047349ac50ff9c02756b7e5ac2fcae798edc0785090`.
It records 3,270 terminal gates before entering the build and 4,096
rows after padding. The saved terminal verifier is pinned by SHA-256
`3ec9ff731a7d95681ffef50edee8a3062afb8759409135c0d85e6d8f5e037716`.
Its serialized common data confirms the following geometry.

| Quantity | Frozen terminal |
| --- | ---: |
| Row degree in bits | 12 |
| Wire columns | 135 |
| Routed wire and sigma columns | 37 |
| Public inputs | 68 |
| Gate entries | 13 |
| First gate tag in the default serializer | 9 (`NoopGate`) |
| Selector groups | 4 |
| Constant columns including selectors | 6 |
| Constants and sigmas opening width | 43 |
| Lookup tables | 0 |

The pinned source writes verifier-only data before the common data in
`util/serialization/mod.rs:1927–1958`. Common data serialization
at lines 1765–1811 writes the configurations, selectors and column
counts, followed by the gate list. The pinned `DefaultGateSerializer`
enumerates tags from zero in declaration order and puts `NoopGate`
at tag 9 in `util/serialization/gate_serialization.rs:31–96,126–148`.
The reader checks the first serialized tag and its gate count. No
Rust build is required to check those fields.

## Row and byte bounds for the port

The terminal builder constructs the frozen high-rate child verifier
and registers its 68 public targets. Keep that circuit, the embedded
child key, and the terminal circuit's Poseidon public-input hasher.
The changed extension permutation, quotient chunks, FRI batching,
and external challenge and commitment hashes belong to the terminal
proof backend. Those operations are not evaluated in the child
verifier circuit. [Recursive builder](plonky2_bridge/src/recursion.rs)

In `try_build_with_options` at lines 1087–1146, the builder adds
the public-input hash and gate, places lookup gates, allocates the
constant gates, assigns constants, and then invokes `blind_and_pad`.
The frozen pre-padding count at this point is at most 4,096. Replace
`blind()` for the terminal profile with 32 ordinary Noop rows
and 240 adjacent pairs, a total of 512 Noop rows. Register the
pair constraints in the same step. At most 4,608 rows then reach
padding, which rounds up to at most 8,192. This argument gives a
ceiling without assuming that the added rows fit at 4,096.

The frozen gate list already contains `NoopGate`. Neither the mask
generators nor the copy edges introduce a gate family. The builder
sorts the distinct gate families by degree and ID at lines 1152–1157.
The selector algorithm groups those families using the unchanged
quotient degree limit. Row instances determine evaluations within
the resulting columns. The number of selectors depends on the
groups, and the number of ordinary constant columns depends on the
maximum constants per gate family. These counts remain four and
two, respectively. Together with the same 37 routed wires this
preserves the 43-element constants-and-sigmas leaf width.
[`selector_polynomials` in the pinned source](https://github.com/0xPolygonZero/plonky2/blob/5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f/plonky2/src/gates/selectors.rs#L100)

In the repaired protocol, the four queried leaf widths are
`[43,139,14,24]`. The 139 wire elements include four salts. The
14 permutation elements include two coordinates for each of five
accumulators and four salts. The quotient leaf contains 18 chunks,
two FRI-mask coordinates, and four salts. The native verifier and
compact codec must reconstruct the omitted first-fold evaluation
from `U(x)=R(x)+S_alpha(x)` and the repaired raw and DEEP initial batch. The later
folds still use the preceding fold's evaluation. The byte ledger
includes the new nonce, opening payloads and statement envelope.

| Padded rows | FRI fold arity bits | Complete compact ceiling |
| ---: | --- | ---: |
| 4,096 | `[3,3]` | 38,319 B |
| 8,192 | `[4,3]` | 39,915 B |

These folds are for the terminal proof's native verifier. The
recursive FRI gate widths in the terminal circuit come from the
unchanged child schedule. A change to the child verifier, including
canonicalizing its index decomposition in this circuit, requires
its own row accounting. Register the repaired circuit and its chosen
fold schedule under a new profile. The byte ceilings are projections
for that port.

## Reproduce from public artifacts

From the repository root, pass the frozen verifier and six-stage
report from the preserved evidence directory. The script checks
both file hashes before reading structured data. The output contains
the hashes, decoded counts and geometric ceilings.

```powershell
python -B zkvm/wrapper/tools/inspect_terminal_geometry.py <verifier-path> <report-path> --output zkvm/wrapper/results/plonky2-terminal-geometry.json
```

[Inspector](tools/inspect_terminal_geometry.py) ·
[Saved output](results/plonky2-terminal-geometry.json) ·
[Size ledger](results/plonky2-terminal-zk-cost.json)

For the next turn, verify the terminal port's actual sigma swaps
and assert the decoded row, selector and packet bounds before
running the complete proof. This audit inspected source and public
artifacts without building a circuit or generating a proof.
