# The atomic packet and common-failure interface

2026-12-08. F6 analyzes one completed packet or one public failure symbol.
The native backend returns detailed errors. This note proves that the
[application boundary](foundation/packet.rs) implements the analyzed
interface without changing the backend, registration or protocol parameters.
It does not claim privacy for diagnostics, timing, process faults or retries.

## 1. Interface and permitted inputs

Fix an authenticated foundation registration C, its native `Prover`, and
an expected public vector s of the registered arity. A permitted witness
assignment supplies only the original private targets and satisfies the
relation with public vector s. The registration must satisfy the gate,
copy and masking premises of F3 and F6. The boundary does not establish
those premises merely by receiving a `Prover` or `PartialWitness` value.

The public operation is

    prove_once(Prover_C, inputs, s) -> Some(packet) or None.

It makes no native proof attempt when s has the wrong public arity.
Otherwise it invokes the native prover once. It discards any normal error.
On native success it compares the resulting public vector with s. If they
agree, it invokes the native compact encoder and returns its completed
bytes, or None on encoder error. The operation has no retry loop, output
stream, logging callback or public intermediate-result callback.

The complementary operation is

    verify_packet(Verifier_C, packet, s) -> bool.

It invokes `Verifier::verify_bytes` and returns whether that call succeeded.
It does not treat parsing success as acceptance. The application obtains C
and s from its trusted verification policy, not from unauthenticated packet
metadata.

The observer receives only the completed Option value from `prove_once`.
None denotes the same public failure in every normal error case. The
application must publish that value atomically and keep private state,
diagnostics and timing outside this observer's view. F6 does not include
memory inspection, OS faults, allocator failure, panic hooks or a service
that retries until success. This boundary introduces no claim about them.

## 2. Pathwise correspondence

Let P_atomic(C,s,w) be the F6 prover followed by its native public codec,
with every normal failure mapped to a single symbol bottom. Its randomness
is the native entropy and the external oracle. Fix arbitrary realizations
of both for which execution is defined. Identify None with bottom and
Some(b) with the packet b.

**Lemma.** For every permitted satisfying witness w, `prove_once` and
P_atomic have identical outputs and make the same oracle calls in the same
order. The boundary itself adds no entropy draw or oracle call.

**Proof.** The arity guard passes because s has the registered length.
The call to `Prover::prove` is exactly the native honest algorithm in the
[source-correspondence proof](PLONKY2_FOUNDATION_V1_VERIFIER.md). If that
call returns an error, `.ok()?` returns None. Neither the error text nor
the partially constructed proof leaves this function.

On success, the native prover's public targets equal s by the satisfying
witness and relation-projection premises. The equality guard therefore
passes for every coin realization on this branch. It introduces no further
honest abort and does not condition the coins on a new event. The call to
`Proof::to_bytes` is the same native codec used by P_atomic. The local proof
and any partially constructed output vector remain private until that call
returns. Its error maps to None; its success returns exactly its byte vector.
There is no subsequent transformation, extra verification or retry.

This establishes equality for each fixed execution, hence equality of the
joint output/oracle-state distributions. It does not infer privacy of raw
backend error strings and then apply a post-processing slogan: F6 already
analyzes the common-failure experiment, and this lemma identifies the code
with that experiment. Invalid witness assignments and wrong expected
statements are outside its completeness and privacy hypotheses.

For an honest success, the native prover's duplicate queries come from the
same tree rows. The codec's duplicate checks therefore pass. Its omitted
FRI value is the previous layer's known value, not a division by a random
coefficient. The grouping and frontier invariants proved in the verifier
note give its encode/decode round trip. Thus this boundary introduces no
unaccounted cryptographic abort or honest verification failure.

**Acceptance lemma.** If `verify_packet` returns true, native byte
verification accepts for precisely C and s. Consequently the mathematical
verification predicate of F3–F5 holds under the existing source premises.

**Proof.** `is_ok()` returns true exactly on the native verifier's Ok branch.
The boundary changes neither argument and performs no other acceptance
test. Apply the byte-verifier implication from the verifier note.

## 3. Simulation, completeness and costs

The simulator is F6's simulator with the same Option representation for
its output. The pathwise lemma identifies the real experiment with F6's
real experiment. Its simulator, programming conflicts, abort coupling and
later oracle-query analysis therefore apply without another hybrid or loss:

    Adv_ZK <= 37n/q^2 + epsilon_eval
              + Q_pre/2^256 + Q_post/q^4,
    epsilon_eval < 2^-139 for the registered t<=15 masking interface.

This statement is for one attempt with the observation boundary above.
The decoder cutoff and PI collision terms are extraction terms, not extra
privacy losses. The F7 completeness bound likewise remains unchanged:
the two application guards never reject a permitted satisfying input.

The boundary performs one arity comparison, at most m field comparisons
for m public inputs, and constant-size result dispatch. Its added cost is
O(m) ordinary operations and constant additional live metadata. It takes
ownership of the witness and moves the returned packet; it does not copy
the packet or allocate a second proof-sized buffer.

There is one native proof call and one encoder call. The encoder's own
structured verification is already included in F7's honest generation
budget. A subsequent call to `verify_packet` performs the one byte
verification already included there. Thus neither the random-oracle
budgets nor the frozen numerical coefficients change.

## 4. What is implemented and what remains

The application module compiles against an unchanged copy of the pinned
backend. It is exercised by the
[native integration test](tools/foundation_packet_integration.rs). That
test uses a reduced test profile, not the frozen security instantiation.
It covers two satisfying witnesses, native byte verification, a real
missing-witness error, wrong public arity, a wrong expected statement and
invalid packet inputs. A successful test is evidence of integration;
the pathwise proof supplies the universal failure and privacy argument.

For the [worked registration](PLONKY2_FOUNDATION_V1_WORKED_REGISTRATION.md),
use the returned original x,y targets and the declared 68-element public
vector. The registration/projection proof then supplies this boundary's
input premises. Combining that proof, the source correspondence, this
boundary and F1–F7 instantiates the standalone digest-relation knowledge
theorem and single-attempt ZK theorem in their declared model. This is a
manual mathematical/source proof, not formal verification.

Exact-input knowledge still includes the H_68 collision advantage at the
full reduction resource budget. A useful numerical bound for that term
remains unestablished. The full direct ZisK relation still needs its own
foundation registration and finite budget calculation. Its eventual
application entry point must call this boundary with the authenticated
statement and permitted target assignment. The old stock recursive CLI
does not gain that property merely because this module exists.

No full-profile proof or 37 KB recursive packet is certified by the
reduced integration test. No backend or frozen protocol parameter is changed.
