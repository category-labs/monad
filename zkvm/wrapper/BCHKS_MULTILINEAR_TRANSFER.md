# BCHKS25 transfer: algebra succeeds, block grinding remains unjustified

The proposed change has two distinct obligations. The first succeeds:
BCHKS25's affine MCA bound transfers to a fixed arity-A multilinear fold with
a factor log2(A). The second does not follow for the implemented transcript:
one ticket before the first coordinate does not establish a grinding discount
for the entire adaptively generated coordinate vector.

Consequently, this audit does **not** authorize replacing the existing factor
and rerunning the optimizer as if the resulting profile had certified security.
We shelve the Canopy optimization. The next task is to repair or prove the
baseline per-coordinate soundness/grinding accounting. No accepted false proof
has been constructed, and no attack achieving the displayed bound is claimed.

Follow-up: [the scalar-fold accounting audit](SCALAR_FOLD_ACCOUNTING.md) finds
that per-coordinate tickets alone are insufficient. The native-ZK theorem
also charges an earlier combination challenge and joint mask decoding lists.

## 1. The local statement we can establish

Work over the challenge field F, of size Q. Fix an RS code C of length n and
strict degree bound D, with 1 < D < n. Fix A=2^s words u_b in F^n, indexed by
b in {0,1}^s, before drawing the fold coordinates. These words need not be
codewords. In the ideal commitment model, they are the bound column oracles;
source batching scalars and other values used to define them must also be
fixed before the first coordinate.

For independent uniform r_1,...,r_s in F, define

    w_b(r) = product_i [(1-r_i) if b_i=0 else r_i],
    v_r = sum_b w_b(r) u_b.

At an allowed distance gamma, call r bad if there exists a set T of at least
(1-gamma)n coordinates such that v_r restricted to T agrees with a codeword,
but at least one u_b restricted to T does not agree with any codeword.
This quantification over a common T is the MCA property, not merely ordinary
distance preservation.

Set rho_hat=(D-1)/n and

    m = max(ceil(sqrt(rho_hat)/(1-sqrt(rho_hat)-gamma)), 3),
    t = m + 1/2,
    beta = [ (2 t^5 + 3 t gamma rho_hat)n/(3 rho_hat^(3/2))
             + t/sqrt(rho_hat) ] / Q.

Assume 0 < gamma < 1-sqrt(rho_hat). Then

    Pr_r[r is bad] <= min(1, s beta).

Proof from the published lemmas:

1. BCHKS25 Theorem 4.6 with M=1 gives MCA error beta for the generator
   P(x)=(1,x). Use its reduced-rate convention and its stated multiplicity;
   do not substitute the different two-word proximity-gap formula.
2. The invertible transformation

       (1,x) [[1,0],[-1,1]] = (1-x,x)

   preserves MCA by BCGM26 Lemma 4.1. Hence E(x)=(1-x,x) has error beta.
3. Apply BCGM26 Lemma 4.4 repeatedly to the tensor product of s copies of E.
   Its coordinate polynomials are exactly w_b. The errors add to s beta.

This is a transfer using BCGM26's transformation lemmas, not its larger
Theorem 9.2 RS expression. It relies on the stated published lemmas; it is
not a machine-checked proof or an independent reproof of those lemmas.

## 2. Match to the implementation and interactive conditioning

The hiding verifier's `fold_base_row_at_canonical_point` and
`fold_extension_row_at_canonical_point` in Hypercat's `pcs/whir/zk.rs` repeatedly
compute `low + r*(high-low)`. Thus their coefficients are exactly w_b, up to
the fixed coordinate/bit order. Canonical challenges are stored in reverse
chronological order and consumed in reverse; this does not change the lemma.
Base-field source values are embedded into F before these operations.

The initial and destination main encoders prepare common RS column domains
in `MultiplicativeTwoAdicWhirDomains::prepare`. The local lemma applies to
the column code with its actual prepared degree capacity and row count.
Applying it to randomized/hiding encodings must use that capacity, not silently
replace it with the smaller unpadded message occupancy. Merkle binding and
the code-switch argument are separate obligations.

Condition on a block-entry history tau that fixes these source words, their
batching scalars, code parameters, and the mask commitments. An interactive
prover may choose each sumcheck message as a function of the previous
coordinates. If the verifier subsequently samples each r_i freshly and
uniformly, the joint coordinate distribution conditioned on tau is still the
product uniform distribution. The bad event above depends on the fixed words
and coordinates, so the bound s beta applies even with those intervening
messages. One can complete aborted executions with unused independent coins;
the event of acceptance and bad folding is a subset of the same bad event.

This argument does not condition on acceptance, on an adversarially selected
Fiat–Shamir branch, or on a rare partial coordinate vector. A block-average
bound is not automatically a bound at every intermediate transcript prefix.
For a Fiat–Shamir proof, that distinction matters.

## 3. The actual grinding order

The odd-characteristic masked-sumcheck helper executes, for each coordinate:

    absorb the coordinate's prover wire
    invoke before_challenge(coordinate)
    squeeze the coordinate challenge
    update the residual

The initial and code-switch hiding prover hooks invoke the grinder only when
the coordinate index is zero. The production verifier's `verify_fold_grinding`
uses the same condition. For an arity-16 block the order is therefore

    fixed roots and auxiliary data
    wire_1, ticket_1, r_1
    wire_2,           r_2
    wire_3,           r_3
    wire_4,           r_4.

The ticket key is derived before r_1; it does not bind wire_2, wire_3, or wire_4.
A prover can reuse the prefix including ticket_1 while making distinct later
transcript queries. Precommitting the mask root does not syntactically fix
the later transmitted wires: the masked verifier returns a changed residual,
whose correctness is checked by subsequent protocol steps.

The existing STIR calculator instead constructs one error for the physical
fold and applies `.ground(fold_grinding_bits)` to that whole error.
WHIR imports this report. Changing its factor A-1 to s would leave the same
unproved discount in place.

## 4. What grinding accounting would require

The AES accounting note supplies a ticket/challenge-pair lemma. It assumes a
bad event fixed before a fresh challenge and explicitly leaves the relevant
round-by-round proof as an inherited obligation. A shared ticket can protect
multiple challenges drawn together from its bound prefix. It does not follow
that it protects arbitrarily many adaptively branched descendants of that
prefix.

For example, fix a non-codeword v and take u_b=v when the final bit of b is
zero and u_b=0 otherwise. Then v_r=(1-r_s)v. At full agreement, r_s=1 is a
bad folding event independently of r_1,...,r_(s-1). At the level of ideal
transcript queries, an adversary can obtain one valid first ticket, retain
that prefix, and vary a later wire to make H distinct last-challenge queries.
The probability of seeing r_s=1 is 1-(1-1/Q)^H, not that quantity multiplied
by 2^-g. The ticket has an up-front search cost, but no new ticket is charged
per descendant challenge.

This example refutes the generic inference that a first-coordinate ticket
discounts every later bad-challenge exposure. It does **not** give a forged
PCS proof, demonstrate an efficient way to pass the terminal checks, or show
that the specific numerical 100-bit target is false. A stronger protocol-specific
argument could constrain successful descendants; such an argument has not
been supplied by the tensor lemma or the current ledger.

The standard round-by-round route uses a conditional bad-challenge bound
delta_i for each coordinate. For distinct late challenge exposures H_i,
the conservative query accounting contains

    AES_ticket_pair_bound(delta_1, g; first-coordinate queries)
       + sum_{i=2}^s H_i delta_i
       + commitment/transcript/compiler errors.

There is no justified 2^-g multiplier on the displayed late-coordinate terms.
If one separately established a common conditional bound beta, an illustrative
per-exposure sum would be `(2^-g + s-1) beta`, not `s beta 2^-g`.
The static tensor lemma by itself does not establish that common conditional
bound. These formulas concern classical query accounting; a valid nonce does
not reduce the interactive probability of a subsequently uniform challenge.

WHIR Theorem 5.2 explicitly states an error for each scalar fold coordinate,
including an affine MCA term on the intermediate code and a list/sumcheck
term. Its state function conditions on the previous partial transcript. This
is the appropriate proof structure to instantiate with BCHKS25. In the pinned
Canopy repository, `vendor/whir/src/protocols/sumcheck.rs` calls `round_pow.prove`
and `round_pow.verify` inside every coordinate iteration, unlike our hook.

## 5. Reproducible transcript check

The new test
`hypercat/src/pcs/whir/zk/fold_conditioning_tests.rs` uses:

- the actual odd-characteristic masked-sumcheck replay helper;
- the production hiding verifier's `verify_fold_grinding` hook;
- `AesGrindingTranscript<Transcript>`;
- four coordinates and one eight-bit test ticket.

It obtains one valid nonce, replays the original wires, then changes one
coefficient of the fourth wire and replays with the same nonce. Both local
replays pass the nonce check. The first three challenges remain equal; the
fourth challenge and returned residual differ. It performs no additional nonce
search. Eight bits keeps the placement test cheap; the hook's coordinate
condition is identical at 24 bits.

The test passed. Its scope is prefix replay and ticket reuse, not whole-proof
verification. It neither searches for an exceptional field challenge nor
implements a false-proof construction. No production path was changed.

## 6. Numerical screen and stopping decision

We re-exported the actual geometry grid: 39 valid geometries and four mask
choices, with arities 4/8/16, source log blowup 1..3, and the same challenge
field and grinding schedule. Every initial block has an ungrounded second
coordinate. A necessary screen for the proposed explicit-affine proof route
already fails before choosing the later query or mask counts.

To make that screen generous, drop the positive gamma term from the BCHKS25
expression and set its multiplicity to the minimum three. This gives a lower
floor on the theorem's error expression, hence an upper ceiling on the bits
that this expression could certify. It is not a lower bound on actual error.

Even pricing one late affine event on the smaller final column code, the best
ceiling anywhere in the grid is **97.0482 bits**, without an applicable ticket.
Using WHIR's intermediate code after the second scalar fold instead gives
**95.0482 bits** at source rate 1/2. Both are below the outer 100-bit target and
the internal 101-bit target, before list/sumcheck or other errors are charged.
The smaller-column calculation is an optimistic diagnostic, not a substitute
for proving the full conditional intermediate-code statement.

Thus no profile is certified by this last-check route. We did not produce a
retuned complete-size number or enable a new accounting mode. The previous
281.750/286.382 KiB values remain historical outputs of the old ledger; their
whole-fold grinding credit has this unresolved proof obligation. The same
placement issue is relevant to the conditional-capacity ledger because it
shares the fold hook and discount mechanism. The capacity assumption alone
does not resolve it. Previously verified proofs still demonstrate functional
agreement, not this missing security argument.

Shelve the Canopy join. The focused next task is to account for scalar folds
correctly and decide whether to add per-coordinate tickets. If that route is
chosen, tickets must follow the relevant wire, and the actual per-coordinate
code/list bounds and other error terms must be charged before retuning. This
audit does not implement that protocol/codec change.

## Reproduction and sources

From the monad repository root:

```powershell
cargo test --manifest-path C:/Users/peter/repo/hypercat/Cargo.toml -p hypercat --lib later_fold_message_changes_challenge_without_new_grinding_ticket --no-default-features --features full,b8-backend-portable,b128-backend-portable -- --nocapture
cargo run --release --manifest-path zkvm/wrapper/adapter/Cargo.toml --bin johnson_bound_geometry -- zkvm/wrapper/results/bchks-multilinear-transfer/geometry.json
python zkvm/wrapper/tools/bchks_multilinear_transfer.py
```

Logs, the necessary-condition screen, and source hashes are under
`results/bchks-multilinear-transfer/`. The exact numeric screen deliberately
has `retuned_complete_size: null`.

Primary references:

- [BCHKS25, Theorem 4.6](https://www.math.toronto.edu/swastik/rs-proximity-gaps-2025.pdf).
- [BCGM26, Lemmas 4.1 and 4.4](https://eprint.iacr.org/2025/2051), May 19, 2026 revision.
- [WHIR, Theorem 5.2 and its state function](https://eprint.iacr.org/2024/1586),
  local November 21, 2024 PDF from the archived mirror.
- [Our AES ticket-pair accounting](AES_GRINDING_ACCOUNTING.md).
