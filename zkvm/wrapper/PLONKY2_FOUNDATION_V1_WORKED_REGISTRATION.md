# A concrete registration for the frozen first-layer profile

2026-12-08. The frozen F7 calculation now has a concrete, reproducible
registration. Its relation is deliberately small; its trace and proof
parameters are the complete frozen profile. This does not register the
direct ZisK verifier or certify the preserved 37 KB recursive proof.

## 1. Registered object and relation

Let F be Goldilocks and let s be an ordered vector in F^68. The source
relation is

    R_worked(s; x,y) iff s[0]=xy, s[1]=x+y, and s[i]=0 for 2<=i<68.

The [fixture](tools/foundation_registration_fixture.rs) creates two private
virtual targets x,y, computes their product and sum, and registers these
outputs followed by 66 copies of the zero target. It pads with Noop rows
before the ordinary builder adds public-input hashing, constants and masks.
It calls no custom generator and assigns no future physical target.

The actual registration digest is

    a138408195a79ac575243667767e63ac0bbd85667a76289c96995303aae226be

The registration has 8,192 rows, 135 wires, 37 routed wires and 68 public
inputs. Its parameters remain affine batching, derived fixed columns,
rate bits 11, 13 queries, 32 work bits, and fold bits (4,3). The strict
degrees remain (8256,520,68). Its 689-byte common-data encoding describes
the following gate families and rows:

| Gate | Rows | Unfiltered degree | Residual slots |
| --- | ---: | ---: | ---: |
| Noop | 8,179 | 0 | 0 |
| Constant, two slots | 1 | 1 | 2 |
| PublicInput | 1 | 1 | 4 |
| Arithmetic, nine slots | 2 | 3 | 9 |
| Poseidon, width twelve | 9 | 7 | 123 |

The selector groups are {Noop,Constant,PublicInput,Arithmetic} and
{Poseidon}. The maximum filtered degree is eight, within F3's bound nine.
There are four constant/selector columns and 37 sigma columns. Their
coefficient encoding contains 2,686,976 bytes. Ordinary masks occupy rows
4107 through 4138; paired masks occupy rows 4139 through 4618, inclusive.
All remaining padding rows are Noop rows.

The [certificate](results/plonky2-foundation-v1-registration-certificate.json)
identifies every registration artifact by SHA-256. It also records the
public projection, exact copy graph and gate census. The packet's public
inputs remain the caller's s. A digest in this document does not replace
authentication of the verifier object and its registered coefficients.

## 2. Why the diagnostic construction gives the same registration

The unmodified `Prover::build` constructs a stock index tree, then the
derived-fixed constructor discards that tree. Constructing the tree for
this profile would unnecessarily materialize 41 columns on 2^24 points.
The diagnostic overlay retains the exact coefficients without constructing
that discarded object. It is not a new proof protocol or a production
backend change.

**Dependency lemma.** For this builder and its derived-fixed parameters,
the diagnostic construction produces the same terminal common data,
fixed coefficients, registration digest, public targets, copy classes
and witness generators as an ordinarily completed `Prover::build`.

**Proof.** Both paths first enable the terminal mask flag. The builder's
`commit_to_sigma` Boolean is read only when constructing
`constants_sigmas_commitment`. Before that branch, both executions perform
the same public-input hash construction, constant placement, masking,
padding, gate ordering, selector generation, sigma generation and root-table
construction. These operations do not depend on the discarded tree.

In the true branch, `PolynomialBatch::from_values` applies IFFT to every
constant and sigma column, in that order. It passes those coefficients
unchanged to `from_coeffs`. The latter computes an LDE and a Merkle tree,
but stores the original coefficient vectors without modifying them.
The overlay's false branch applies the same IFFT to the same ordered
vectors and stores them directly. Sequential and parallel collection
preserve this indexed order. Therefore the coefficient vectors agree.

After the branch, gate generators, watch indices and common data are
computed without reading the commitment. The stock verifier cap and stock
`circuit_digest` may differ. Neither is read when constructing the terminal
registration: `from_masked_data` takes the coefficients, serializes common
data, encodes terminal parameters, discards the stock tree, and appends
the exact coefficient encoding. It hashes the same bytes in both paths.
Its derived-fixed root is zero in both paths. Its constants namespace is
also the hash of identical parameter/common bytes.

The terminal prover uses the preserved generators, representative map,
subgroup, common data and coefficients. It does not read the stock cap or
stock circuit digest. Its quotient evaluation uses a newly constructed
root table in `terminal_zk/algebra.rs`. Thus none of the discarded data
affects the terminal prover or either verifier interface. The asserted
equivalence concerns mathematical outputs under successful execution;
memory exhaustion and timing are outside it.

The overlay also exports builder state. Those statements read data and
write diagnostic files; they do not add targets, generators or constraints.
They are compiled only in tests. All 221 original backend files remain
unchanged. The overlay script verifies their pinned hashes before copying.

A native comparison supplements this dependency proof: at n=1024 and
rate bits three, the ordinary and diagnostic paths give exactly equal
common data, coefficients and terminal registration digest. That comparison
does not stand in for the universal dependency argument or the frozen
profile's finite inequalities.

## 3. Registration premises and exact relation projection

**Registration lemma.** The concrete object above satisfies the selector,
copy-label, mask-isolation, gate-degree and honest-caller premises of F3,
F6 and the source-correspondence lemmas.

**Proof.** The fixture uses only the five families whose semantics are
proved in the [compiler note](PLONKY2_FOUNDATION_V1_COMPILER.md) and
[PI note](PLONKY2_FOUNDATION_V1_PI_BINDING.md). Its arithmetic slots have
constants (1,0) for multiplication and (1,1) for addition, whose second
multiplicand is the constant-one target. The constant
gate fixes zero and one. The padding adds no equations. Public-input
hashing is the ordinary builder path analyzed in the PI note.

The fixture uses only newly allocated virtual targets and returns of
builder arithmetic/constant methods. It constructs no arbitrary wire
index, installs no custom generator, and introduces no target after the
terminal builder starts. The well-formed target and honest-caller premises
of the [builder proof](PLONKY2_FOUNDATION_V1_REGISTRATION.md) therefore hold.
The later honest caller sets only the two returned private targets.

That proof establishes selector and sigma semantics, including equality
through virtual vertices, and independent mask sampling by the pinned
generators. The artifact check additionally reconstructs every copy
component with an independent union-by-rank implementation. It verifies
each sigma successor, all singleton ordinary mask cells, all two-cell
paired components and the public projection's disjointness from masks.
It evaluates each exported fixed polynomial at every trace point with an
independent integer NTT and compares all values with the builder's rows.
The checked coefficients are exactly those in the registration preimage.
These exhaustive finite checks establish identities of this finite
object; independence and gadget semantics come from the written proofs.

**Projection lemma.** Under exact public-target equality, every satisfying
assignment of this circuit projects to a witness for R_worked. Every
witness for R_worked extends to a satisfying circuit assignment.

**Proof.** Let x,y be the values of the two private copy components.
The active arithmetic slots require their output components to be xy
and x+y. The registered public targets are these two components followed
by 66 copies of the constant-zero component. Exact public-target equality
therefore implies precisely the displayed source relation.

Conversely, given x,y satisfying that relation, evaluate the two arithmetic
operations and set constant components to their prescribed values. Compute
the native hash state through its nine permutations and assign the gate's
internal cells as in the PI lemma. Set unused arithmetic slots to satisfy
their zero-output residuals. Copy-connected cells receive equal values.
Every mask component is free except for its specified copy equality, so
any choices for its independent values extend the assignment. Padding has
no constraints. This constructs a satisfying assignment with public vector s.

Without exact public-target equality the circuit enforces equality of
the two Poseidon digests, not equality of s itself. The PI collision term
therefore remains part of this instantiation. The simple source relation
does not remove that term from the general extraction argument.

## 4. Complete relation-check cost in the PI reduction

The reduction needs a cost for checking candidates; gate degree alone did
not supply one. It may use a direct mathematical evaluator rather than
run witness generators or a proof verifier.

For each candidate trace, read its 135n cells, evaluate the selected gate
equations, compare copy neighbors, and compare the 68 projected values.
Compute H_68 on the claimed and projected vectors when needed. There
are nine permutation calls per hash.

A conservative bound of 2^20 elementary field/RAM operations per row
covers the selected gate, copies, input reads and bookkeeping. To verify
this bound, evaluate the Poseidon residuals as in its pinned scalar
`eval_unfiltered` algorithm. Even charging every linear layer as a dense
twelve-by-twelve map, it uses at most 31*288 field operations for such
maps, 118*4 multiplications for seventh powers, 31*12 constant additions,
and fewer than 512 operations for residuals, swaps and wiring. This is
below 2^14 field operations. The other four gates use fewer than 128
field operations per row. A factor of 32 covers scalar loads, stores,
index operations and residual comparisons, and leaves room for the
37 neighbor comparisons and 135 input reads. Using prime-field formulas
on a base-field trace avoids unnecessary extension-field computation.

Charge another 2^20 operations for both public-input hashes and the source
projection. Thus an explicit allowable cost for this registration is

    C_relation = 2^20*(8192+1) < 2^34,
    Lambda*C_relation < 2^42.

The registration and one trace require less than 2^26 bytes for this
evaluator. This is an operation-count argument for a concrete algorithm,
not a timing measurement or a general cost claim for arbitrary Gate code.

In F7's example with R<=2^64 and B_log<=2^80, all reduction overhead,
now including relation checking, is consequently below 2^112 operations
and 2^102 bytes. These upper bounds include registration storage and the
previous log/decoder bounds. Add the producer's T_A and S_A respectively.
This discharges the previously symbolic C_relation term for this object.
It gives no new hardness evidence for Poseidon at those resources.

## 5. The remaining theorem boundary

The fixed F2–F7 finite inequalities apply: n, N, all degrees, queries,
grinding and folds agree, c=4<=55 and G_gate=123. The registration and
projection premises are now established for R_worked. The source-level
prover/verifier implications apply under the stated arithmetic, entropy
and observation model. No proof generation is required to justify these
universal implications; no full-profile proof was generated in this work.

The mathematical conclusion is F7's digest-relation extraction bound and
its single-attempt ZK bound for an atomic packet/common-failure interface.
Exact-input extraction adds the concrete H_68 collision advantage at
(T_A+2^112,S_A+2^102), with preprocessing and hash-dependent advice charged
as specified in the PI note. That advantage still lacks a justified
useful numerical bound. The [public failure adapter and its pathwise proof](PLONKY2_FOUNDATION_V1_PACKET_INTERFACE.md)
now implement the required standalone interface. The worked theorem is
instantiated with its explicit PI term; a useful numeric exact-input claim
and the full ZisK application are not closed.

The direct ZisK application has its separate proved compiler projection,
but still needs its actual 37-routed-wire registration and its own finite
budgets. This small relation is not a substitute for that work.

## 6. Reproduction and preservation

The preparation script, Rust fixture and independent checker are linked
above. The private run directory is
`C:/Users/peter/Documents/zisk-wrapper-private/foundation-registration-20261208-01/`.
Its `registration-02/` directory contains only public registration data,
and `native-export-02.log` records the successful native export. The
discarded first attempt failed the reduced comparison profile's stock
security check before constructing a registration. The corrected test
uses a test-only one-bit stock target at rate three; the frozen rate-eleven
registration retains the standard metadata target of 100, which is not
a security theorem for this protocol.

The preservation receipt records the durable archive and its checksums.
Reproduction verifies the original source, recreates the diagnostic overlay,
builds offline from preserved dependencies, exports a new registration and
runs the independent checker. Neither witness data nor a proof packet is
needed. Protocol and backend pins remain unchanged.
