# Direct source projection and the remaining registration integration

2026-12-08. This note proves the relation implemented by the preserved
direct ZisK compiler. It also discharges the gate-semantic and target-usage
premises of the [builder lemmas](PLONKY2_FOUNDATION_V1_REGISTRATION.md) for
that lowering algorithm. It does not claim that the preserved stock leaf
is already an instance of the foundation protocol.

## 1. Actual source and the configuration boundary

The source registration is
`monad-zisk-l2-rebuild-20261208-r1cs6f0e13ff0c7e`, with R1CS SHA-256
`6f0e13ff0c7e7d655bf8681fa03ed8a366be99a6688d80cc168835314f541312`.
The compiler source is the post-overlay tree preserved with the genuine
run, rather than the current workspace's older profile. Its source and
artifact identities are checked by
[the correspondence inventory](tools/check_foundation_compiler.py).

That compiler calls `CircuitConfig::standard_recursion_zk_config`: 135
wires, 80 routed wires, two local constant slots and stock blinding. The
saved direct leaf has 524,288 rows. The foundation backend requires 135
wires, **37** routed wires, stock blinding disabled and the separate terminal
mask path. Its constructor rejects the stock leaf configuration.

Thus neither the old 524,288-row count nor the old leaf data constitutes a
foundation registration. The relation-lowering argument below is independent
of the number of packed arithmetic slots and applies to either layout. A
37-routed-wire integration still has to construct and authenticate its own
fixed columns and public projection. This note makes no such code change
and chooses no larger parameter profile.

## 2. Relation and projection

Let F be Goldilocks. For s in {0,1}^{1672}, viewed as 209 bytes, define
P(s) in F^68 to be the four registered program limbs followed by the 64
little-endian u32 words obtained from s followed by 47 zero bytes. Each
word is below q, so embedding is injective. Recovering the 256 padded bytes
recovers s. The actual program limbs are

    (8194579440936376595, 16253681800075274608,
     3966714102746242643, 12563738594351712436).

For the parsed registered source S, define R_S(s,w) by its ordinary R1CS
and custom-gate equations, with w in F^336368, w_0=w_85=1 and
(w_1,...,w_68)=P(s). The definition is algebraic; running the honest
witness checker is not its soundness justification. The flag-wire alias
is part of this fixed registration. This theorem does not prove general
Circom correctness or independently re-establish ZisK execution soundness.

Let C_S be the circuit produced by the compiler's lowering operations,
followed by ordinary builder preprocessing and public-input hashing. For
an assignment a to its physical cells satisfying the gate and copy
equations, assign every compiler target the value of a routed cell in its
copy component. For components with no physical cell choose zero. Constants
have their registered values. Denote the resulting raw-target vector by
pi_S(a); every target used by an equation or public hash has a physical
representative unless the expression was eliminated by a valid identity.
Such eliminated zero terms impose no condition on the free component.

**Projection theorem.** Under the builder correspondence lemmas and the
backend gate equations proved below:

* Every satisfying exact-public-input assignment a for C_S on P(s) gives
  R_S(s,pi_S(a)).
* Every w satisfying R_S(s,w) extends to a satisfying assignment for C_S
  on P(s), by evaluating its arithmetic and hash gates and choosing the
  permitted masking values.

The first implication concerns arbitrary satisfying assignments, including
ones produced without the supplied witness generator. The second is
algebraic satisfiability; the prover's denominator and transcript failures
remain the separately accounted completeness events in F6–F7.

## 3. Backend gates and arithmetic construction

The lowering uses only the builder's base-field arithmetic helpers, constant
and virtual targets, `connect`, `assert_bool`, and public-input registration.
Its Poseidon2 implementation explicitly composes multiplications and additions;
it does not invoke extension, lookup, exponentiation or recursive-verifier
gates. Preprocessing adds ConstantGate, PoseidonGate, PublicInputGate and
NoopGate. Together with ArithmeticGate these are five gate families.

An ArithmeticGate slot has residual

    o - (c_0*a*b + c_1*d).

Its four distinct cells are routed. The native extension evaluation, packed
base evaluation and recursive evaluation express this same polynomial.
Its total degree in local constants and wires is three, not two. The
constant-only coefficients in a particular row do not justify lowering
the general filtered-polynomial degree bound. With 37 routed wires there
are floor(37/4)=9 slots; with 80 there are 20. Slot packing changes layout,
not the equation for any operation.

`add_base_arithmetic_operation` connects each input target to its slot input
and returns its output target. `find_slot` is keyed by the gate family and
both coefficients. A new row starts at slot zero; each use increments the
slot, and filling the last slot removes that row from the available-slot
map. Induction shows that no two different allocated operations occupy the
same slot and that all operations sharing a row have the row's coefficients.
The arithmetic result cache reuses only an identical operation tuple.

The constant-folding branches return the value c_0*a*b+c_1*d: they either
evaluate two known constant terms, return d when the first term is zero
and c_1=1, or return the other multiplicand when the second term is zero
and the constant multiplicative factor equals one. These conclusions use
enforced constant targets. No branch recognizes a value merely from the
honest witness. Each public arithmetic helper substitutes its documented
coefficients into this equation. In particular, `assert_bool(b)` connects
b*b-b to zero; over F this is equivalent to b in {0,1}.

ConstantGate enforces `local_constant_i-cell_i=0`, of degree one, and
advertises precisely these same cells as extra constant wires. Its native,
packed and circuit evaluators agree. NoopGate has no constraints, constant
slots or generators. PublicInputGate has the four degree-one digest
equalities. The [PI lemma](PLONKY2_FOUNDATION_V1_PI_BINDING.md) establishes
PoseidonGate's 123 residuals, degree seven, and hash semantics.

With two local constant slots, the five families have degrees 0,1,1,3,7
and maximum constraint count 123. The selector algorithm puts the first
four into one group and Poseidon into the second. Their filtered degrees
are at most seven and eight respectively. There are two selector columns
and two local-constant columns, hence c=4. These calculations discharge the
degree and slot premises for this gate set. They do not assert an actual
foundation registration was built or that its FRI inequalities hold.

## 4. Source equations, for all assignments

The compiler allocates exactly one target per source wire. It replaces
wires 0 and 85 by the one target, and wires 1 through 4 by the registered
program constants. Every occurrence of a source wire reuses its target.
It registers targets 1 through 68 in their source order.

**Ordinary constraints.** For every stored linear form, `linear_combination`
maintains a constant part and a target for the accumulated nonconstant
part. Induction on terms shows their sum is the original linear form.
Skipping a zero coefficient, substituting a fixed-wire value, starting
with a unit-coefficient target and adding the final constant all preserve
that invariant. Empty forms give zero. Connecting the product of the A
and B forms to the C form therefore enforces exactly A(w)B(w)=C(w).

**Custom constraints.** Parsing fixes each definition's name, parameters
and signal arity. The compiler resolves every application through the same
raw-target array and connects every specified output coordinate. The
following identities prove each lowering, including degenerate inputs.

For CMul use the commutative ring F[u]/(u^3-u-1). If d_j are the ordinary
product coefficients of two triples x,y, the output is
(d_0+d_3,d_1+d_3+d_4,d_2+d_4). The compiler sets

    a=(x_0+x_1)(y_0+y_1), c=(x_0+x_2)(y_0+y_2),
    d=(x_1+x_2)(y_1+y_2), e=x_0*y_0, f=x_1*y_1, g=x_2*y_2

and returns (d+e-f-g, a+d-2f-e, c-e+f). Expansion gives the stated three
coordinates. No division or irreducibility premise is used.

For EvPol4 the compiler enforces all three triples

    q_x=x^2,  h=c_4*q_x+c_3*x+c_2,  y=h*q_x+c_1*x+c_0.

Substitution gives y=sum_{j=0}^4 c_j*x^j, equal to the reference Horner
evaluation; q_x and h are also connected to the declared intermediate
triples. Associativity and distributivity in the same quotient ring prove
both implications of these equalities.

For a two-choice selector, the result is l+b*(h-l), which is l for b=0
and h for b=1. Two levels with enforced bits b_0,b_1 select precisely
index b_0+2b_1. Returning the same target when l=h preserves the identity.
This proves TreeSelector4 and SelectValueArity4 in widths three and four.
CustPoseidon2_16 uses the same selector with the four block orders
(0,1,2,3), (1,0,2,3), (1,2,0,3), (1,2,3,0). Thus block zero is inserted
at the key position and the remaining blocks retain their order.

For FFT4, write a,b,c,d for one coordinate of the four input triples and
w,i,t for firstW, incW and scale. Type two computes

    t*(a+w*b, a-w*b, c+w*i*d, c-w*i*d).

For type four let e=a+w^2*b, o=a-w^2*b, p=w*c+w^3*d and m=i*(w*c-w^3*d).
The output is t*(e+p,o+m,e-p,o-m). The compiler distributes t into the
input coefficients. Distributivity proves equality for every coefficient,
including zero; no invertibility or primitive-root condition is required.
All twelve output coordinates are connected in the source order.

For Poseidon2_16, expanding the compiler's four-lane straight-line schedule
gives the matrix rows

    (5,7,1,3), (4,6,1,1), (1,3,5,7), (1,1,4,6).

The external layer applies this matrix to each block and adds each lane's
four-block sum to that lane in every block. The compiler and reference
therefore compute the same linear map. `power7` computes (x+c)^7 by powers
2,3,6,7. Both permutations start with the external layer, use four full
rounds, 22 partial rounds and four full rounds, and share the pinned
150 round constants and 16 diagonal constants. In a partial round they
first update lane zero, then compute the updated-state sum, then replace
each lane by that sum plus its diagonal multiple. Round induction proves
equality of every state. All sixteen outputs are connected. This proves
both the plain and keyed Poseidon2 constraints.

These source permutations are algebraic parts of the relation, distinct
from the width-12 Poseidon public-input hash. Their collision hardness is
not needed to prove the compiler projection to these registered equations.
Deriving execution validity from the ZisK verifier relation has its own
upstream cryptographic premises.

**Completion of the projection proof.** The arithmetic and builder lemmas
make every derived target equal its specified expression. The ordinary
and custom identities imply every source equation for pi_S(a). Constants
and exact public projection imply its fixed and public-wire requirements.
Conversely, evaluate each straight-line gadget on a satisfying source
assignment and populate its connected cells. Every resulting residual is
zero. Unused arithmetic slots may be assigned all zeros; their residuals
also vanish. Public hashing extends by the PI lemma, and isolated mask
rows extend freely under their prescribed equalities. This proves both
directions, rather than relying on successful honest proof generation.

## 5. Target, generator and parsing premises

The compiler never constructs a physical future-row Target and never
registers a custom witness generator. Raw targets come from `constant`
and `add_virtual_target`; gadget results come from the builder helpers
proved above. All connections use these allocated targets. Its source
wire-index and application-range checks reject an out-of-range lookup;
source-dependent numbers never become arbitrary physical target indices.

The application's witness assignment loop zips only `raw_targets` with
the source assignment, before build-added masks. Arithmetic generators
write their allocated output slots, constant generators their constant
targets, and the hash generators their own gate rows. Thus an integration
using exactly this lowering and assignment loop, followed by the terminal
builder, satisfies the mask-caller premise. This is a proved property of
the specified composition, not a claim that the preserved executable
already makes that terminal-builder call.

The parser consumes exactly five disjoint bounded sections and checks the
field, wire ranges, canonical coefficients, gate definitions, arities and
section exhaustion. Its linear-combination slices preserve term order;
its application slices preserve signal order. The public inventory reruns
the structural checks on the fixed R1CS and verifies its digest and flag
label. Authenticating the fixed registration is a trust/input-selection
premise, not knowledge extracted from a producer-supplied digest.

## 6. Closed implication and open integration

The source projection theorem, five backend gate semantics, compiler
target provenance and applicability of mask isolation to the specified
composition are proved above, under the recorded field/compiler trust base.
The proof applies to the complete registered R1CS; it is not restricted to
a reduced source example.

An actual foundation registration for that source has not been constructed
or authenticated. The saved executable selects an incompatible stock leaf
configuration, and its source row predictor explicitly requires that
configuration. A permitted integration must select the foundation builder
before allocating arithmetic slots, remove that stock-only predictor from
the registration path, and use the separate terminal prover. Changing
`num_routed_wires` after allocation would not preserve the layout proof.

These are necessary integration changes, not speed optimizations. They
are not silently performed here while the worked profile is frozen. The
general theorem's inequalities and budgets must eventually be checked on
the resulting larger registration. The two verifier APIs and the public
failure interface still require their complete correspondence proof.
No claim is made that a 37 KB recursive packet is covered by this result.
