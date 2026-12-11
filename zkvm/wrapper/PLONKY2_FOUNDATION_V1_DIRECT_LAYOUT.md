# Transferring the direct compiler to the foundation layout

2026-12-08. The direct source compiler has a proved relation projection,
but its preserved invocation uses 80 routed wires and stock blinding.
This note proves what changing its construction to the foundation's
37-routed-wire configuration preserves. It does not construct or authenticate
the resulting full registration. The frozen 8,192-row worked registration
and all saved F2–F7 certificates remain unchanged.

## 1. The two constructions

Use the exact public R1CS, program identity and compiler sources pinned by
the [compiler certificate](results/plonky2-foundation-v1-compiler-certificate.json).
Let B_80 be the preserved construction up to the return of its lowered
builder, before public hashing, constant placement or blinding.

Define B_37 by selecting the supported foundation configuration **before**
allocating any source target: 135 wires, 37 routed wires, two constant
slots, base arithmetic enabled, two challenges, quotient factor eight and
stock blinding disabled. Keep the source, program, gadget code and operation
order identical. At final construction use the terminal mask path. The
direct compiler's stock `predict_leaf_rows` must be replaced or bypassed:
it explicitly rejects this configuration and models different masking.

The preserved report records 423,585 arithmetic rows before build, 1,904
distinct constants and 68 public targets for B_80. These are authenticated
historical compilation measurements, not a fresh execution of B_37.
The compiler/projection proof establishes that all seven source custom-gate
families lower to base arithmetic; none introduces another gate family
during source lowering.

## 2. Operation correspondence despite different packing

For a pair a=(c_0,c_1) of row constants, let u_a be the number of arithmetic
operations with that pair that survive special-case elimination and cache
lookup. Only finitely many u_a are nonzero.

**Lemma.** B_80 and B_37 have the same u_a and the same distinct constants.
Their source-target relations are isomorphic under renaming of physical
arithmetic cells.

**Proof.** Induct over the compiler's ordered sequence of builder calls.
Associate each newly allocated virtual target and each distinct constant
target with its counterpart. Associate each newly emitted arithmetic
operation's four physical cells with the corresponding operation's four
cells in the other layout. These maps are injective on allocated cells:
slots never overlap, and virtual and physical targets have distinct types.

The compiler and its gadget helpers branch on source data, gate parameters,
field constants and fixed source-wire identities. They do not sort or branch
on physical target indices. Their iteration order is the same. `connect`
records an edge; it does not merge target identities or change arithmetic
caches during construction.

`arithmetic_special_cases` tests field coefficients, target equality with
the zero target, and membership in the constant-target map. The induction
preserves all three. It therefore takes the same branch and creates the
same constant value, if any. On a remaining operation, the cache key is
the ordered triple of operand targets and the two field constants.
Injectivity preserves equality and inequality of every pair of cache keys.
Thus cache hits agree; a miss emits exactly one new operation in both
constructions and extends the cell association. Hash-table iteration order
does not enter this decision.

The two physical packings change only which row/slot holds each emitted
operation. The four-cell arithmetic equation remains
`output=c_0*left*right+c_1*addend`. Corresponding copy edges join corresponding
components. This completes the induction and proves both claims.

The relevant arithmetic, arithmetic-gate and target source files are
byte-identical between the preserved backend and the foundation backend.
The builder's `find_slot` and constant-allocation method bodies are also
identical. The accompanying check records these comparisons against their
source inventories. This is needed because a layout argument alone would
not justify transferring counts across changed arithmetic simplification.

## 3. A finite full-source row and domain bound

The base arithmetic gate has floor(routed_wires/4) slots: twenty in B_80
and nine in B_37. `find_slot` maintains one partially filled row for each
constant pair. It creates a new row only when that pair has no free slot.
Induction over insertions gives exactly ceil(u_a/k) rows at slot count k.
Therefore, writing r_80=423585 and r_37 for the source-lowering row counts,

    r_80 = sum_a ceil(u_a/20),
    r_37 = sum_a ceil(u_a/9),
    r_80 <= r_37 <= 3*r_80 = 1270755.

For the upper bound, put v=ceil(u_a/20). Then u_a<=20v<=27v,
so ceil(u_a/9)<=3v. The lower bound follows because 9<=20.
This proves the inequalities for every possible distribution among constant
pairs; no average row occupancy is assumed.

Both constructions have 1,904 distinct constants and two constant slots.
There are 952 constant rows. Ordinary public hashing adds nine Poseidon
rows and one PublicInput row. These operations introduce no new distinct
constant: the source construction already has zero, one and its constants.
The terminal mask path adds 512 rows, independently of the trace size.
Consequently the full number of rows before power-of-two padding lies in

    [423585+952+9+1+512, 1270755+952+9+1+512]
      = [425059, 1272229].

The padded trace size must therefore belong to

    n in {2^19, 2^20, 2^21}.

This is a rigorous transfer bound using the preserved construction record.
It is not an exact measurement of B_37. In particular, neither the old
524,288-row measurement nor the ratio 20/9 determines the new padded n.

Keep rate bits eleven, thirteen queries, thirty-two work bits and fold
bits (4,3). For each possible n, the existing affine degree algorithm gives

    N=2048n,
    (d_0,d_1,d_2)=(n+64,n/16+8,n/128+4),
    (N_0,N_1,N_2)=(2048n,128n,16n).

These are source-size consequences of fixed rules, not a parameter search.
In particular, log2(N)<=32, so this transfer cannot exceed the native
Goldilocks two-adic domain limit. Each strict degree is below its domain;
all fold divisibilities hold; 8(t+2)<=n; and the copy-label cosets remain
distinct. The five gate families, selector groups, c=4 and maximum 123
residual slots remain the same as in the worked registration. These
observations discharge domain, degree-completeness and layout premises.

They do not discharge the larger instance's finite F2 agreement inequalities
or its soundness and extraction-resource budgets. Those must be calculated
after authenticating its actual n and fixed columns. In particular the
8,192-row privacy and soundness numbers must not be reused for this source.

## 4. Connection to the packet boundary

Once B_37 has been constructed and authenticated, its original source-target
map supplies witness assignments to the
[atomic packet boundary](PLONKY2_FOUNDATION_V1_PACKET_INTERFACE.md). The
existing source loader derives the public vector from the registered program
and 209-byte statement, checks canonical witness values and validates the
source equations. It must retain these checks. It must assign only those
original source targets, preserving the mask-isolation premise.

The packet boundary invokes the foundation prover and compact encoder once,
then returns a complete packet or the common failure. Verification uses the
same authenticated registration and independently derived public vector.
No stock recursive proof or old submission envelope is implicitly substituted.

The work still required is concrete: adapt that configuration entry point
and row predictor, construct/authenticate B_37, attach its target/statement
mapping to the boundary, and instantiate the general finite bounds. This
note proves the transfer and domain bounds; it does not claim those
application steps have already run.
