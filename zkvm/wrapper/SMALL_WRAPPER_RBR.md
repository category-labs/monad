# Round-by-round extraction with packed mask projections

The separate logical sumcheck masks do not need separate encoded oracles for
knowledge soundness. Lemma 6.5 of the February version of ePrint 2026/391 uses
their candidate count and the degree of their round polynomials. Both survive
when the masks are fixed linear projections of one committed message.

This note specifies that transfer and the shared-row invariant for the dynamic
roots. It concerns the interactive ideal-oracle protocol. The main capacity
MCA/list assumptions, computational commitment compiler, and implementation
conformance remain explicit premises.

## 1. Candidate witnesses and the invariant

At a phase boundary, let f be the committed main row word. Let U be the
concatenation of all live carried mask words on one domain D_mask. The static
word is present from the start and includes the outer private pool, every
fresh sumcheck mask, and unused padding. Subsequent code switches append one
dynamic mask word each. A mask word has the declared actual message and seed
degree; different lanes may have different degrees.

Define the mask list Lambda_mask(U) to contain encoded messages z, including
their encoding seeds, whose full row vectors agree with U on at least
a_mask*|D_mask| rows. One common agreement set is required across all lanes.
The Johnson argument in SMALL_WRAPPER_SOUNDNESS.md bounds this list by M.
Each prefix's list is fixed by its committed words before its next challenge.

Let Lambda_main(f) be the main list at the phase's agreement threshold, with
bound L. A state witness consists of a main candidate c and mask candidate z.
The main and mask agreement sets need not coincide: their domains differ.

The knowledge state requires these memberships, all retained public auxiliary
linear constraints, and one joint equation

    E(c,z) := <l_main,c_message> + <l_mask,z_message> = mu.

The covectors and mu are public transcript functions. They include the private
common-point entry and all previous sumcheck and switch contributions. Seeds
can be included in the message vector whenever a public linear form uses them.

For each logical fresh mask j, fix a public linear map Phi_j from z to its
coefficient vector. Interpret Phi_j(z) as a univariate polynomial of degree at
most three. A physical packed codeword can have degree 202 without changing
this logical polynomial degree. The maps are part of the fixed layout, not
chosen in response to a challenge.

## 2. Epsilon and scalar sumcheck transitions

Before epsilon, the fresh mask coordinates already belong to the bound static
word. The prover has also sent their claimed Boolean-sum target A. For every
fixed candidate pair (c,z), the new equation has the form

    epsilon E(c,z) + BooleanSum(Phi(z)) = epsilon mu + A.

If the extracted predecessor equation is false, this is a nonzero affine
polynomial in epsilon. There are at most L*M candidate pairs fixed at this
prefix. A union bound gives L*M/|F|. Moving the fresh masks into the static
word therefore introduces no new list factor.

At scalar round j, fix the transcript through the prover's univariate wire.
Apply affine MCA to the main parent words. Except on its bad event, any child
candidate agreeing on a set S_main lifts by erasure correction to parent
codewords on that same set. These are the predecessor candidates used by the
extractor. The mask candidate z is retained unchanged.

For any fixed lifted main candidate and z, compare the received round
polynomial with the prescribed round polynomial. The latter is the quadratic
main contribution plus the degree-three polynomial Phi_j(z), prior evaluated
mask terms, and the scaled private auxiliary constant. Both polynomials have
degree at most three. If the predecessor joint equation is false but the
post-challenge equation is true, their difference is a nonzero polynomial that
vanishes at the new challenge. It has at most three roots.

Consequently, with parent width v and scalar main MCA error beta,

    delta_j <= (v/2) beta + 3 L_main(v) M / |F|.

This follows the extractor and state-function proof of February Lemma 6.5:
replace its tuple of decoded mask messages by z and each logical mask by
Phi_j(z). Independence between the logical mask coordinates is not used in
this soundness argument. Fresh independence is still necessary for privacy.
The physical encoding degree affects M and mask MCA, not the degree-three
polynomial identity bound.

## 3. Appending a dynamic switch mask

At a code switch, the prover commits a destination main word g and a new mask
word s. Its logical message includes the previous source's folded seed vector
and independent OOD padding. It is not sampled or committed before those
source-fold challenges exist.

Append s to U, producing U_plus. A candidate z_plus for the new joint vector
projects to a candidate z for the old vector on the same row set. Therefore
its projection is in Lambda_mask(U). Adding the new root cannot manufacture
an old-state witness merely by changing a mask agreement set. Its message
projection s(z_plus) is a fixed linear coordinate map.

The code-switch proof uses the pair (g_message,s_message) to reconstruct a
candidate for the old main source. Derive all OOD points together after the
new roots and before any answers. Distinct pairs have colliding OOD tuples
with the tuple zero-evader probability epsilon_ood. There are at most
L_destination*M candidate full tuples, hence at most that many distinct pairs.
The collision contribution is

    (L_destination*M)^2 * epsilon_ood / 2.

Non-injectivity of z_plus -> s_message does not hurt this bound: multiple full
tuples with the same (g_message,s_message) require no collision event. What
must be unique for the source-query argument is that pair, not every carried
mask coordinate.

Condition on absence of an OOD collision. The pair satisfying the OOD answers
is fixed before source query sampling. If its reconstructed old main codeword
does not agree with the old main oracle at the required threshold, source
spot checks pass with probability at most a_source^t. If it does agree, project
z_plus to z and use the retained joint equation to reconstruct the predecessor
state witness. This is the extraction logic of February Construction 9.7.

Finally, a challenge batches the previous joint equation, OOD equations, and
authenticated source-query equations. Their errors are fixed once the queried
values and OOD answers are fixed. For k equations the power-batch error is at
most (k-1)L_destination*M/|F|. The model charges the conservative factor
source_queries+2. This challenge needs its own bound prefix/ticket because the
preceding OOD answers permit transcript branches.

## 4. Terminal paired masks and common queries

At the base case, include every carried/fresh mask pair in the vector oracle.
All fresh pads were sampled independently and kept unused until this point.
Their commitments may have been sent earlier, but they are fixed before the
terminal fresh claim and gamma. The verifier checks one joint fresh linear
claim, then the blinded message b+gamma*v and its seeds.

For each mask lane, apply affine MCA to its carried/fresh pair over that lane's
actual code. Outside the union of these events, a codeword matching their
linear combination on a set S_mask lifts both components on the same set.
Intersecting is unnecessary: the common-vector matching set supplied by the
terminal check already works for every lane. Thus the lifted carried/fresh
tuple lies in one joint Johnson list, bounded by M_pair independently of width.

Do the corresponding main-word MCA lift on its separate main agreement set.
For any fixed main pair and mask pair, the terminal linear-claim check is
affine in gamma. If the prior joint equation is false, it has at most one
root. This gives

    beta_main + sum_lanes beta_mask,lane + L_main_pair*M_pair/|F|.

After the blinded messages are fixed, derive one shared tuple of mask rows.
If the combined vector differs from the revealed encoded vector on more than
the allowed fraction, all checks pass with probability at most a_mask^q.
The main queries have their own a_main^t contribution. Both sets may share
one ticket if both are derived from that same fixed prefix; their errors add.

Early transmission of the independent fresh roots does not hurt this local
soundness argument: it restricts the prover before gamma. The corresponding
honest-verifier privacy reordering requires a separate simulation argument.

## 5. Initial source recovery and field restriction

The initial four-coin batch is described in SMALL_WRAPPER_SOUNDNESS.md. Two
conditional affine MCA lifts recover all three source words on their common
source agreement set. Their joint code has padded width 64 for the capacity
list packing argument. The joint pool list is already bound by the static root.
The affine claim-error test yields L_source*M/|F|.

Although extraction is described over the quadratic challenge field, the
initial source openings are canonically Goldilocks values at Goldilocks row
points. A recovered degree-<d polynomial agreeing at at least d such points
has Goldilocks coefficients: interpolation in the base field is unique.
The selected initial agreement exceeds d/n. Thus extracting extension-field
code candidates does not silently enlarge the initial witness alphabet.

## 6. Scope of the transfer

The local extraction transitions above establish why packed projections and
shared rows avoid the product of independent mask lists. They require actual
common row checks, actual degree subcodes, fixed projection maps, and all
proposed transcript changes. They do not certify legacy modes with separate
queries or different ticket order. The indexed v2 implementation is audited
separately in `SMALL_WRAPPER_TRANSCRIPT_AUDIT.md` and its executable shape tests.

The remaining complete-system work is to instantiate these transitions in one
formal state machine with the outer relation and verify every byte-level
interface. The capacity MCA/list bounds remain assumptions. The indexed-hash
commitment compiler must supply the oracle abstraction and joint simulator;
the online outer simulation is documented in SMALL_WRAPPER_OUTER_AUDIT.md.
No theorem here upgrades a fixed-coin rank test into computational ZK by itself.

## 7. Exact subcodes and one outer witness

The terminal verifier evaluates only the declared message and seed slices.
For the pinned profile, the main polynomial has strict degree 266, and the
four physical mask containers have strict degrees 203, 53, 39, and 35.
The remaining dyadic capacity contributes zero coefficients. Consequently,
the affine-MCA transition lifts arbitrary committed parent words into these
actual subcodes outside the charged bad event. It does not assume that every
intermediate root came with a separate low-degree certificate.

The static alignment coordinate at physical index 659 is different from high
polynomial padding. Every relation covector ignores that coordinate, so its
value need not be forced to zero for soundness. The Johnson list count already
allows the entire 724-coordinate message space. The private outer pool uses
indices 0 through 658, and fresh PCS stage masks use 660 through 723.

To compose with the outer proof, retain the one terminal-decoded static mask
candidate z while projecting away dynamically appended mask groups. The PCS
backward extraction recovers one source tuple (f0,f1,f2) for that same z.
Both outer roots were fixed before every outer challenge, so this pair belongs
to the corresponding prechallenge source and static-mask lists throughout.

Define each outer bad event universally over all pairs in those fixed lists.
Outside their union, a true successor equation for this pair implies its true
predecessor equation. Backward induction therefore retains the same pair;
it does not select a different witness at each round. The four-coin claim
transition authenticates the two mask-only anchors and three masked source
claims simultaneously for this pair. This justifies summing the per-round
L_source*M losses rather than multiplying candidate counts across rounds.

The implementation evidence and the remaining full-size execution gate are
recorded in [SMALL_WRAPPER_CONFORMANCE.md](SMALL_WRAPPER_CONFORMANCE.md).
