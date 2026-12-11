# Private outer masks exposed by the opening reduction

The pinned wrapper's private-linear handoff exposes its three terminal witness
mask scalars in the opening-reduction wire. This is a source-level algebraic
finding, independent of decoding-list estimates, grinding, or the choice of
PCS assumption. No emitted proof was decoded in this audit. No full witness
recovery or concrete same-statement witness distinguisher was implemented.

## Inputs and layout

The pinned profile has 24 row variables and three committed witness columns.
Its private mask pool contains 659 extension-field elements. The group-zero
mask code places them into 24 polynomials with 28 coefficients each.

`OuterPrivateMasks::at` in `ml_plonk/hyper/zk_snark.rs` concatenates the first
outer sumcheck masks, the second outer sumcheck masks, then the three witness
masks. The witness masks therefore have logical indices 656, 657, and 658.

`install_private_masks` in `pcs/whir/zk/private_linear.rs` maps logical index
`i` to round `floor(i/28)` and polynomial coefficient `i mod 28`. Thus the
three witness masks become coefficients 12, 13, and 14 of round 23, using
zero-based numbering. The precommitment path installs these supplied values
after sampling the buffer; it does not add an independent fresh pad to them.

## The emitted algebra

`prove_masked_weighted_reduction_with_auxiliary` in `pcs/opening_batch.rs`
constructs a masked sumcheck with main degree two. The ordinary
`assemble_wire` function in `iop/sumcheck/masked.rs` emits, for round `j` and
polynomial degree `h >= 3`,

    wire_j[h-1] = 2^(23-j) * mask_j[h].

There is no main-polynomial contribution in those degrees. The omission of
the linear coefficient in the compressed sumcheck wire explains the `h-1`
index. In the last round the multiplier is one. Consequently,

    wire_23[11] = witness_mask_0,
    wire_23[12] = witness_mask_1,
    wire_23[13] = witness_mask_2.

This disclosure is harmless for an independent, single-use sumcheck mask.
Here the same values have already masked outer witness evaluations.

`SinglePointOracleMaskShape::mask_evaluation` in
`ml_plonk/hyper/oracle_mask.rs` sends

    y_i = f_i(r) + c_i * r_l * (1-r_l),

where `r` is the public transcript point, `l=23`, and `c_i` is the witness
mask. The observer can therefore compute the unmasked terminal value as

    f_i(r) = y_i - c_i * r_l * (1-r_l).

No inversion, discrete logarithm, search, or malformed proof is required for
this algebra. If `r_l` is Boolean, the value was already unmasked; otherwise
the disclosed scalar removes its intended mask.

## Claim boundary and impact

This establishes disclosure of the underlying witness-polynomial terminal
evaluations on the described honest prover path. It does not by itself show
recovery of the full execution witness. A formal counterexample to ZK for a
specific public relation also requires showing that these values are not
simulatable from that relation's public statement. We have not constructed
that separate example or tested an emitted full wrapper proof here.

The wrapper's privacy argument treats these terminal values as hidden. That
argument is invalid for this handoff. Merkle binding, more queries, and extra
grinding cannot restore the secrecy of explicitly transmitted mask values.
In particular, the unique-decoding mask cost screen in
`NATIVE_ZK_MASK_COMPARISON.md` addresses a soundness obligation only; it does
not repair this disclosure.

## Repair requirement

Treat the outer mask pool as private auxiliary witness data. Its commitment
and later linear openings must hide the coordinates used by the outer
protocol. The masking polynomial for a subsequent sumcheck needs independent
randomness, or a joint simulator/rank proof showing that its entire transcript
preserves the required outer privacy. Moving the three scalars to different
coefficients alone is not a proof: other reused outer masks remain affected.

The November construction provides a natural auxiliary-data interface, but
its structured sumcheck masks must remain fresh relative to that auxiliary
data. Merely moving the existing reused values into its spare mask coordinates
would repeat the conceptual error.

The next implementation milestone should separate auxiliary private data from
sumcheck masking randomness and establish the joint masking rank on a small
instance. No production protocol change was made in this audit.
