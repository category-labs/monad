# First-layer theorem: general scope and remaining instantiation obligations

2026-12-08. The target is one wrapper of the direct ZisK verifier. A smaller
circuit may establish a worked instance; it cannot establish the ZisK
application claim. The 8,192-row calculation in [F7](PLONKY2_FOUNDATION_V1_THEOREM.md)
is a worked parameter profile, not a restriction on the intended theorem.
This note makes the general extraction argument explicit. It changes neither
the protocol nor any saved parameter profile.

## 1. Quantified statement

Fix a registration C for the protocol in [Foundation v1](PLONKY2_FOUNDATION_V1.md).
Its data include the trace size n, evaluation domain size N, fold schedule,
query and work counts, ordered public-input arity, fixed columns, gate
equations, copy classes, and public-target projection. The following are
requirements on C, not additional cryptographic assumptions:

1. The fixed columns, selected gates, copy labels, and public-target circuit
   satisfy the well-formedness conditions in F3, Section 1.
2. The degrees and agreement thresholds satisfy every finite inequality in
   F1–F4. In particular, with recovered inclusive degree e=d_0-11 and raw
   agreement A, require e>=1, e<A<=N and A^2>Ne. A^2>Ne alone does not imply
   the stronger affine-combiner hypotheses of F2.
3. The honest prover uses F6's isolated masking rows, fresh randomness and
   atomic packet/common-failure interface, with t<=15 and 8(t+2)<=n.
4. The verifier, transcript and encoding implement the algorithms to which
   F5 and F6 apply. A gate's declared degree is not a proof of its semantics.

Define R_digest(C,x,w) to be the selected gate and copy equations with
public-input digest H_m(x), where m is the registered arity. Let x'(w) be the
ordered public-target projection. Define R_exact by additionally requiring
x'(w)=x. The public-input circuit must enforce H_m(x'(w))=H_m(x); the
[source-level hash lemma](PLONKY2_FOUNDATION_V1_PI_BINDING.md) treats that step.

For each such C, consider any classical adaptive producer A and one final
verification in the external programmable-RO model of F5–F6. Let s be the
number of folds. Fix prior deterministic budgets M for positioned Merkle
calls and U_r for activated challenge groups of types
perm, comb, deep, batch, fold 0 through s-1, and trial. Write G=sum_r U_r.
The budgets include abandoned work and final verification, without
conditioning on its result. Let delta_batch and delta_i be the finite
per-group coefficients obtained by applying F2 to C, and let tau be F4's
path-agreement threshold. Put

    Lambda = floor(N(A-e)/(A^2-Ne)),   J = G_gate+12,
    delta_perm = Lambda*74n/Q,
    delta_comb = Lambda*min(1,(J-1)/q)^2,
    delta_deep = Lambda*min(1,max(9e,8n+e)/(Q-n-N)),
    delta_trial = 2^-w * tau^t,
    epsilon_alg = [M(M-1)/2 + M(2M+(3+s)G)]/2^200
                  + sum_r U_r*delta_r.

Here q is the Goldilocks order, Q=q^2, and w in the exponent is the registered
work count, rather than the witness variable in R. The domain conditions
include Q>n+N.

**Composition theorem.** Under requirements 1–4 and the lemmas proved in
F1–F6, there is a straight-line, expected-polynomial-time extractor E with

    Pr[accept and E returns no witness for R_digest] <= min(1,epsilon_alg).

With the finite root-splitting cutoff below, add epsilon_dec. If an algorithm
of E's full resources has H_m collision advantage at most epsilon_PI, then

    Pr[accept and E returns no witness for R_exact]
        <= min(1,epsilon_alg+epsilon_dec+epsilon_PI).

The joint event is the security conclusion; it is not conditioned on
acceptance. For one honest attempt the F6 simulator gives

    Adv_ZK <= 37n/Q + epsilon_eval(C) + Q_pre/2^256 + Q_post/q^4,

where epsilon_eval(C) is F6's joint evaluation bound, below 2^-139 for the
stated masking interface and t<=15. This claim concerns the registered
relation. It implies a ZisK claim only after proving the compiler projection
for the actual direct-verifier registration. It implies no recursive-chain
claim.

**Proof.** Outside F5's positioned collision/late-preimage event, extract
each word at its first referenced commitment prefix. F5 applies the F2–F3
bad-event bounds to these words at first group activation. It never
conditions their challenge law on later acceptance. Outside those events,
F4 turns acceptance into a compatible raw polynomial tuple with common
agreement at least A, except for its charged work/query event. F3 then
makes this tuple a satisfying gate/copy assignment. Section 2 gives a
uniform algorithm for finding every such tuple; it does not use the
8,192-row specialization. Union over the charged events gives epsilon_alg.
The exact-input reduction is proved in the hash note. The ZK conclusion
is F6's single-attempt simulation applied to this C, with n retained as a
variable. No extractor, decoder, or collision-finding routine is invoked by
the ZK simulator. Thus their resource or cutoff terms are not privacy terms.

This is a composition of the recorded mathematical lemmas. Requirements
about actual code and registration remain obligations to discharge, rather
than facts established by this composition.

## 2. A decoder for every admissible raw agreement

This section discharges the dependence of the extraction algorithm on the
particular interpolation dimensions in the F7 worked example. It uses the
same multiplicity interpolation and coefficient-expansion algorithm as F7.

Let a be the number of private raw columns (a=163 here). A received column
is a vector in F^N evaluated at N distinct registered points. Its desired
list contains all f in F[X] of degree at most e agreeing in at least A
positions. Define the positive integer gap Delta=A^2-Ne. Choose

    mu = floor(Ne/Delta)+1,
    D = mu*A-1,    ell = floor(D/e),
    C_int = N*mu*(mu+1)/2,
    V_int = sum_{j=0}^ell (mu*A-e*j).

Any larger mu also suffices. This is an extractor choice, not a protocol
parameter. In particular the saved example keeps its existing mu=8.

**Interpolation lemma.** V_int>C_int, so the homogeneous multiplicity
interpolation system has a nonzero solution Z(X,Y) supported on i+ej<=D.
Every desired f satisfies Z(X,f(X))=0.

**Proof.** Put L=mu*A. The function max(L-ex,0) is nonnegative and
decreasing on x>=0. Its left endpoint sum at nonnegative integers is
V_int, and is at least its integral L^2/(2e). The definition of mu gives
mu*Delta>Ne. Multiplying this inequality by mu and rearranging gives

    mu^2*A^2 > Ne*mu*(mu+1),

and hence V_int>=mu^2*A^2/(2e)>C_int. Hasse-derivative constraints of total
order below mu give at most C_int homogeneous linear equations; their
independence is unnecessary. Rank-nullity supplies a nonzero Z. At each
agreement point, substitution Y=f(X) preserves zero multiplicity at least
mu. Therefore Z(X,f(X)) has at least mu*A roots counted with multiplicity
and degree at most D=mu*A-1. It is the zero polynomial. This argument
uses Hasse derivatives and remains valid in positive characteristic.

**Enumeration lemma.** All desired roots and all desired common-support
tuples can be enumerated in expected polynomial time. With k independent
split attempts per root-splitting node, failure is at most

    epsilon_dec <= a * [1+(e+1)*ell] * ell * 2^-k.

**Proof.** Use F7's normalized coefficient-expansion tree to depth e+1,
including branches whose shorter prefix is already a root. At a node,
normalize away the common X power. Its specialization at X=0 is nonzero.
For a root r of multiplicity m_r, replacing Y by r+XY leaves a nonzero
X^m_r Y^m_r coefficient. Its X-valuation is at most m_r; after normalization
the specialized degree is at most m_r. The sum of these degrees over
children is bounded by the parent's specialized degree. Thus each level
has at most ell nodes, and there are at most 1+(e+1)ell root invocations.
An actual polynomial root follows its successive coefficients through
this tree. Exact substitution and agreement checks remove spurious leaves.

At each node gcd(p,Y^q-Y) retains precisely the distinct F roots. Uniform
polynomials modulo this squarefree factor have independent uniform values
at those roots. For d>=2 roots, the chance that the zero and two quadratic
character classes fail to split them is

    q^-d + 2*((q-1)/(2q))^d < 1/2.

There are fewer than ell splitting nodes per invocation. Independent private
coins and a union bound give the displayed cutoff bound, including adaptive
root invocations. With no cutoff, each split has expected fewer than two
trials. The algorithm only returns roots that pass the deterministic checks.

For tuples, extend one decoded column at a time and retain exact common
supports of size at least A. Distinct degree-e tuples can coincide at no
more than e positions. If l such tuples survive, Cauchy–Schwarz applied to
their A-element agreement sets gives l<=Lambda. At most Lambda^2 pairs
are examined per extension. No exponential product of column lists occurs.
Finally Delta>=1 implies mu<=Ne+1, and D, ell, the interpolation matrix and
expansion tree all have size polynomial in N and e. This proves the claimed
uniform expected polynomial bound, without a capacity assumption.

The finite operation formulas in F7, Section 5, remain usable with these
symbolic dimensions and a chosen cutoff k; its numeric bounds 2^102
operations and 2^65 bytes apply only to its saved dimensions. They must
not be transferred to a 524,288-row registration. The same restriction
applies to its log-processing and PI-reduction budgets.

## 3. What this establishes

The decoder existence and enumeration proofs above are parameter-uniform.
Together with F1–F6 they supply the stated general composition theorem.
The public-input note supplies a source-level hash correspondence lemma
and an exact collision game. The [builder proof](PLONKY2_FOUNDATION_V1_REGISTRATION.md)
establishes selector construction, copy-class encoding and mask isolation
under explicit gate and caller premises. These are mathematical results, not conclusions
from generated proof sizes or successful tests.

The [worked registration](PLONKY2_FOUNDATION_V1_WORKED_REGISTRATION.md)
establishes the registration/projection premises and relation-check cost
for the frozen 8,192-row example. It is not the direct ZisK application.
The [packet-interface proof](PLONKY2_FOUNDATION_V1_PACKET_INTERFACE.md)
implements the atomic interface without additional loss. The
[direct-layout proof](PLONKY2_FOUNDATION_V1_DIRECT_LAYOUT.md) transfers the
source lowering across the required wire packing and bounds its trace size;
it does not construct its full registration.
The following work remains for the requested implemented first-layer result:

* Construct/authenticate the actual foundation registration and establish
  the application public failure interface. The
  [verifier/prover implications](PLONKY2_FOUNDATION_V1_VERIFIER.md) now supply
  the algorithm correspondence under their explicit premises.
* Integrate the [proved full-source compiler projection](PLONKY2_FOUNDATION_V1_COMPILER.md)
  with that registration. The preserved 524,288-row leaf uses 80 routed
  wires and stock blinding; it is not the foundation's 37-routed-wire
  instance. Neither it nor an outer recursive circuit is a substitute.
* Check the general theorem's finite hypotheses and resource budgets for
  that registration. The frozen 8,192-row example is not that instantiation.
* State and justify the chosen quantitative H_m assumption at the reduction's
  full resources if a numeric exact-input security claim is required.

None of these obligations is discharged merely by constructing a small
registration. Next work is concrete registration and public-interface
integration using the established source proofs. Optimization stays paused.
