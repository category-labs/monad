# Public-input hash: correspondence proof and exact binding assumption

2026-12-08. A first-layer wrapper must bind the extracted circuit assignment
to the verifier's public input. The implementation checks a Poseidon digest
inside the circuit. This note proves what its hash constraints enforce and
states the separate collision assumption needed to recover exact inputs.
It does not replace a missing code lemma with a hash assumption.

The source is the 221-file backend pinned by
[the source manifest](results/plonky2-foundation-v1-source.json), at commit
`5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f` plus the manifest's preserved changes.
Paths below are relative to its `plonky2/src`. The correspondence argument
covers the non-NEON implementation used on x86-64. Correct finite-field
arithmetic, Rust execution and compilation are part of its ordinary
implementation trust base; this is not machine-code verification.

## 1. The function being assumed

Write F for Goldilocks and m for the fixed registered public-input arity.
Define P:F^12 -> F^12 by the pinned `Poseidon::poseidon` computation:
four full rounds, 22 optimized partial rounds, and four full rounds, with
S-box u -> u^7 and the exact pinned round/matrix constants. The optimized
partial-round definition is the specification here; no equivalence to a
different paper's parameter generation is needed for this correspondence.

Define H_m:F^m -> F^4 as follows. Initialize a twelve-element state to zero.
Read inputs in chunks of at most eight elements. For each chunk of length
l, overwrite lanes 0 through l-1, retain every other lane, then apply P.
Return lanes 0 through 3 after the last chunk. There is no length padding.
For m=0 this definition returns four zeros. The registration fixes m before
proofs are produced, so the binding game never compares different arities.
For m=68 there are nine permutations; the final chunk overwrites four lanes
and retains lanes 4 through 11. It does not zero-pad the final chunk.

This definition follows `hash/hashing.rs::hash_n_to_m_no_pad`,
`hash/poseidon.rs::PoseidonPermutation`, and `PoseidonHash::hash_no_pad`.
`KeccakGoldilocksConfig::InnerHasher` in `plonk/config.rs` is PoseidonHash.
The external tagged Keccak oracle is a different function.

## 2. Gate correspondence, for every input and satisfying assignment

**Permutation lemma.** Suppose a selected PoseidonGate row satisfies its
unfiltered constraints and its swap wire is constrained to zero. Its twelve
output cells equal P applied to its twelve input cells. Conversely, every
input has a satisfying assignment of its internal cells with these outputs.

**Proof.** The delta constraints are

    delta_i = swap*(input_{i+4}-input_i),  i=0,...,3.

Thus delta_i=0 when swap=0, and the state constructed by `eval_unfiltered`
starts with precisely the twelve input cells. The separate Boolean
constraint is swap*(swap-1)=0; the zero connection, rather than that Boolean
equation alone, selects the unswapped permutation.

Follow the ordered round computation. In the first full round the S-box
inputs are computed directly from the input cells and round constants.
For each subsequent full-round S-box input there is an equality constraint
`state[i]-sbox_in`. When it vanishes, replacing the computed expression by
the internal cell preserves its value. Applying the seventh power and the
linear MDS map therefore gives precisely the next native state. Induction
handles the first four full rounds.

The partial-round initialization is the same constant addition and matrix
in both functions. Each of the 22 partial rounds constrains its S-box input
to the computed lane zero, then applies the same seventh power and sparse
matrix. The gate omits the last partial round's constant addition; the
pinned `FAST_PARTIAL_ROUND_CONSTANTS[21]` is exactly zero. Induction therefore
also handles this last round. The round counter becomes 26. The final four
full rounds use indices 26 through 29 in both functions and the same
internal-cell equality constraints. Finally all twelve output constraints
are `state[i]-output_i`, which establishes the conclusion. Assigning each
internal cell its computed value proves the converse.

The remaining native-versus-gate arithmetic difference is the optimized
Goldilocks MDS implementation. The gate uses the matrix

    M[r,c] = circ[(c-r) mod 12] + (r==c)*diag[r],
    circ = (17,15,41,16,2,28,13,13,39,18,34,20),
    diag = (8,0,0,0,0,0,0,0,0,0,0,0).

The non-NEON native function splits each u64 representative into two u32
limbs, applies `poseidon12_mds::mds_multiply_freq` to each limb vector,
recombines, reduces, and adds the diagonal contribution. Expanding the
frequency function as twelve integer linear forms gives exactly
`circ[(c-r) mod 12]` in each of its 144 coefficients. All its signed
intermediates fit i64 for limb values in [0,2^32-1]; its cast results are
nonnegative. The recombined and diagonal values fit the u96 reduction
interface. Thus splitting and recombining computes the same integer matrix
map modulo q, including noncanonical u64 representatives.

The [exact linear check](tools/check_foundation_pi_linear.py) records these
coefficient equalities and range bounds in
[its certificate](results/plonky2-foundation-v1-pi-linear-certificate.json).
Its expressions are manually transcribed from the pinned Rust function.
Linearity, coefficient equality and the range argument prove the identity
for all inputs; random permutation test vectors would not prove it. The
script does not mechanically translate or verify Rust. The partial MDS
functions use the same explicit scalar products in native and extension
arithmetic; their twelve u64 products fit the native u160 accumulator.

There are 1+4+36+22+48+12=123 constraints. With the internal cells left as
indeterminates, each residual has degree at most seven: each nonlinear
state update is a seventh power of an input cell or a constrained internal
cell, and the intervening maps are affine. Substituting the internal cells
away is unnecessary and would give the wrong degree for the gate argument.
This count does not establish selector degrees or the maximum slot count
of other gates in an actual registration.

**Hash-wiring lemma.** Suppose the constant assignments and copy equalities
created by the ordinary builder hold, and its selected Poseidon and
PublicInput gate constraints hold. For its ordered public targets x', and
external public vector x of the registered arity, H_m(x')=H_m(x).

**Proof.** `plonk/circuit_builder.rs::try_build_with_options` calls
`hash_n_to_hash_no_pad` on its ordered public targets. The helper in
`hash/hashing.rs` starts at the zero target, overwrites the same chunk lanes
as the native helper, and invokes `permute`. `gadgets/hash.rs::permute`
connects the swap target to the constant false target. `PoseidonHash` connects
all twelve input cells and returns its twelve output cells. These cells and
swap are among the first 25 wires, within the 37 routed columns. The
permutation lemma and induction over chunks show that the resulting four
targets equal H_m(x').

The builder connects these four targets to cells 0 through 3 of its
PublicInputGate. That gate has precisely the four residuals
`cell_j-public_inputs_hash_j`. The verifier's `verify_prepared` first
requires the packet public inputs to equal the expected vector and to have
the registered arity. It computes their hash with the same `InnerHasher`
and passes it to constraint evaluation. Hence the four gate equations give
H_m(x')=H_m(x). The argument is independent of the surrounding circuit's
size or purpose and independent of witness-generator behavior.

The copy, selector and constant conditions used here still require their
registration correspondence proof. This lemma discharges the hash gadget's
semantic implication under those conditions, not those conditions themselves.

## 3. Exact-input extraction and the security assumption

Given the digest extractor E, define B to run exactly that extraction and
check its candidates. If any candidate satisfies R_exact, E returns it.
If none does but a candidate satisfies R_digest, B outputs x and that
candidate's x'. By the hash-wiring lemma their H_m digests agree, while
failure of the exact projection gives x!=x'. No guessing among Lambda
candidates or rewinding is used.

Consequently, for this B,

    Pr[accept and exact extraction fails]
      <= epsilon_alg + epsilon_dec + Pr[B outputs an H_m collision].

This reduction is a mathematical statement. To replace its last term by a
number requires a separate concrete-hash assumption. The precise game is:
B knows the pinned function, registered arity and public registration,
uses private randomness and an independent simulated external oracle, and
outputs two distinct vectors in F^m with equal H_m digest. If x is fixed
independently before the adversary's computation, a target second-preimage
game can replace the two-output collision game. Adversarially chosen x
requires the collision version.

Any quantitative assumption must bound B at the full extraction resources,
not just the producer's resources. For the frozen worked case these are
F7, equations (8)–(11), including log handling, decoding, candidate evaluation
and relation checks. At its example R<=2^64 and B_log<=2^80, the current
allowance before relation checks is below 2^111 field/RAM operations and
2^101 bytes, in addition to the producer and registration. These are loose
reduction upper bounds, not the resources of a practical attacker. No
numeric collision advantage at that allowance has been established.

Since H_m is a fixed unkeyed function, an assumed concrete work bound must
also state how preprocessing and hash-dependent advice are charged. Free
advice containing a collision would make a maximum-over-algorithms advantage
one. The reduction above remains valid without any such convention because
it refers to B's actual success. A claimed concrete security level must
specify an adversary class and charge its preprocessing; this note makes
no numerical hardness assertion by silently excluding that work.

The pinned backend README's Security section explicitly says this Poseidon
configuration may have around 95 bits of security, citing BBLP22. That is
not a proved bound for this exact fixed-arity game, and we have not derived
one from it. It does rule out treating a four-field-element output as
sufficient justification for a 128-bit claim. In particular, it supplies
no useful bound at the larger extraction allowance above. No attack
implementation or collision search is needed to state this limitation.

## 4. Claim boundary

The permutation and hash-wiring lemmas prove universal implications of the
pinned constraints under explicit arithmetic, constant and copy premises.
The exact-input reduction is proved. The hash's collision hardness remains
a cryptographic assumption; a useful numerical instantiation of that
assumption at the reduction cost is not established. The standalone
[public failure interface](PLONKY2_FOUNDATION_V1_PACKET_INTERFACE.md) is
implemented with a pathwise correspondence proof. Full application
registration/integration remains unfinished. The full-source compiler
projection is proved separately.

The [worked registration](PLONKY2_FOUNDATION_V1_WORKED_REGISTRATION.md)
now instantiates the 8,192-row profile and supplies its relation-check cost.
Its full collision-reduction allowance is T_A+2^112 operations and
S_A+2^102 bytes under F7's example budgets; no useful quantitative
Poseidon advantage has been justified at those resources.
The preserved 37 KB recursive packet and 524,288-row direct ZisK circuit
must not be described as covered by it. Architecture, parameters and all
221 pinned backend files are unchanged.
