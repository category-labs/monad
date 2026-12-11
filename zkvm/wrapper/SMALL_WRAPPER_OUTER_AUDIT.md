# Online simulation of the masked outer protocol

The outer field transcript admits an online simulation argument that is
stronger than the existing fixed-coin rank regression. This argument treats
the early source/private-pool commitments as ideal hiding handles. Compiling
those handles into the indexed hash construction remains a separate obligation.

## 1. A bijection for the actual sumcheck messages

Consider one invocation of `iop/sumcheck/masked.rs` with m rounds, main degree
D, and D+1 independent mask coefficients per round. These are the shapes used
by `MaskedProverSumchecks::prove_first` and `prove_second` in `mulperm.rs`.
The field has odd characteristic. Fix the private main polynomial p, whose
Boolean sum is the public initial claim sigma.

Let z_j be the independent degree-at-most-D masks. Their additive polynomial
is U(X)=sum_j z_j(X_j). Write it uniquely as

    U(X) = kappa + sum_j sum_{h=1}^D b_j,h X_j^h.

The tuple (kappa,{b_j,h}) is uniform in F^(mD+1): kappa is the sum of independent
constant coefficients and the other coefficients are unchanged. The unused
constant directions have equal-size fibers of cardinality |F|^(m-1).

The prover sends A=sum_{x in {0,1}^m} U(x), samples epsilon, and runs sumcheck
on epsilon*p+U. Each round transmits D coefficients, omitting the linear
coefficient. The running claim determines that coefficient from the endpoint
identity. This is precisely the `assemble_wire` and `evaluate_coefficients`
convention in the inspected implementation.

For any fixed round-challenge vector, the map from U to A and all the compressed
round wires of U is bijective. Indeed, reconstruct each omitted linear
coefficient from the running claim. The coefficient of X^h, h>=1, in round j
is 2^(m-1-j)b_j,h. Thus recover every b_j,h, then recover kappa from

    A = 2^m kappa + 2^(m-1) sum_j sum_{h=1}^D b_j,h.

All powers of two are invertible. No restriction on the round challenges is
needed. Adding epsilon*p translates the round messages by the ordinary
sumcheck messages of p, with initial claim A+epsilon*sigma. The translation
does not change uniformity.

This also proves the online statement. Given a fixed history, past challenges
are fixed. Every possible next compressed wire extends to a full wire vector;
the bijection above gives equal-size fibers for all such extensions. Therefore
A is uniform and every next D-field wire is uniform conditional on the prior
view and current challenge history. The simulator samples these fields in
protocol order. It does not guess future challenges or know p.

The same reasoning applies when p is itself a nonlinear function of earlier
private randomness. Condition on that randomness first; the fresh sumcheck
mask distribution gives the same public distribution for every p with the
same public Boolean sum.

## 2. Apply the lemma to the first MulPerm sumcheck

The first main Boolean sum is zero for a satisfying witness. The witness
oracle masks are c_i X_l(1-X_l). They vanish on the Boolean cube, so this
initial claim remains zero for every c_i. The first sumcheck masks are sampled
independently of all c_i and the witness. The lemma therefore makes the entire
first sumcheck transcript independent of both the witness and c_i, including
the resulting point r.

At the terminal point the three witness values are

    y_i = f_i(r) + r_l(1-r_l)c_i.

Condition on a first-sumcheck transcript with r_l not in {0,1}. The c_i remain
independently uniform, and multiplication by r_l(1-r_l) is invertible. Hence
the three y_i are independent uniform field elements in that conditional view.
The simulator samples them directly. It computes the flattened witness value
using the public slot-selector weights, exactly as the verifier does.

The group evaluations sent after this sumcheck are evaluations of public
permutation-index tables at the public alpha and r. `prepare_first_tables`
constructs those products from the index, not witness values. The simulator
computes them from the public index. Its running time is polynomial in that
index's explicit representation; this claim is about simulation, not efficiency
relative to the optimized prover.

If r_l is Boolean, the implementation rejects the masked-oracle execution.
The simulator performs the same public check. In the interactive experiment
this event has probability 2/|F|; aborting does not reveal a witness-dependent
predicate. Fiat-Shamir branch/query accounting for this event belongs to the
compiler argument.

## 3. The second sumcheck and the deferred private relations

After the flattened witness value and public group evaluations, the transcript
derives the group-combination point. The second initial claim is the public
linear combination of those group evaluations. Its main polynomial depends
only on the public permutation index and transcript points. Its masks are
independent of all earlier randomness. Apply the same online simulation lemma,
then compute the terminal public index evaluations.

The verifier computes the two expected main terminal values. The first uses
the sampled y_i, the public gate polynomial and index evaluations. The second
uses public index evaluations. For each sumcheck, its mask-only anchor is

    mu_mask = public_masked_residual - epsilon*expected_main_terminal.

The simulator computes these anchors. They are not independently sampled or
unmasked witness values. Together with the three y_i, they define precisely
the five private-linear claims passed to the PCS. The nonlinear dependence of
the first expected terminal on y_i is harmless: it is a deterministic public
function of values whose joint distribution has already been simulated.

## 4. Boundary with the committed private pool

This proves simulation of the outer **field messages and challenges** in the
ideal hiding-handle model. It does not authorize revealing the 659 private
coefficients, or treating them as fresh masks in a later sumcheck. They retain
the conditional distribution induced by the simulated transcript.

The continuation therefore needs an auxiliary-witness ZK interface that hides
arbitrary private input distributions satisfying the five public relations.
It cannot assume that the outer mask pool is still uniformly independent of
the outer transcript. Only its newly sampled encoding seeds and later fresh
sumcheck masks have that independence.

For each actual satisfying witness, the bijection argument supplies a coupling
to the simulated outer view, including a corresponding private mask pool.
The coupling may depend on that witness; the simulator does not compute it.
An enclosing commit-and-prove simulator must issue the early hiding handles
and simulate their later openings jointly. Calling a standalone opening
simulator on arbitrarily chosen real hash roots does not establish this.

The next proof obligation is consequently precise: combine this online outer
simulator with the common-row randomized-code simulator under the indexed-hash
compiler. Preserve the early root order, delayed private relations, conditional
private-pool distribution, source query budget, and unused terminal pads.
The existing fixed-coin coupling tests are useful regressions for that boundary;
they are not the online proof given here.
