# FinalCompressed custom-gate semantics

This registry is for the Poseidon2 FinalCompressed circuit from ProofMan
`8db05c95d94d40ddb08547afc6b96d36a541a869`. The Phase 1 R1CS census records
23 gate definitions and 18,202 applications. R1CS section 5 lists wire
indices for each application. The order below was checked by joining each
gate family's exported wire indices to the R1CS label map and the pinned
Circom diagnostic symbol names.

| Template | Parameters in serialized order | Signals in serialized order | Relation |
|---|---|---|---|
| `CMul` | Empty | `a[3], b[3], out[3]` | Multiply in the cubic basis with `u³ = u + 1`. |
| `Poseidon2_16` | Empty | `in[16], out[16]` | Width-16 Goldilocks Poseidon2 permutation. |
| `CustPoseidon2_16` | Empty | `in[16], key[2], out[16]` | Insert input group 0 at slot `key[0]+2*key[1]`, fill the remaining slots with groups 1, 2 and 3 in order, and apply the same permutation. |
| `EvPol4` | Empty | `coefs[5][3], x[3], out[3], s[3], acc[3]` | Enforce `s=x²`, `acc=coefs[4]*s+coefs[3]*x+coefs[2]`, and `out=acc*s+coefs[1]*x+coefs[0]` in the cubic basis. |
| `FFT4` | `firstW, incW, scale, type` | `in[4][3], out[4][3]` | Apply the type-2 or type-4 linear map coordinatewise using fixed field coefficients. |
| `TreeSelector4` | Empty | `values[4][3], key[2], out[3]` | Select the value at index `key[0]+2*key[1]`. |
| `SelectValueArity4` | Empty | `values[4][4], key[2], out[4]` | Select the value at index `key[0]+2*key[1]`. |

All arrays are flattened in declaration order with the final index
changing fastest. The conditional permutation and both selectors require
Boolean keys. The independent evaluator checks all output coordinates,
including both named intermediates of `EvPol4`.

The permutation applies the external linear layer before the first
round. Its first and last four rounds add one constant to each coordinate,
raise every coordinate to the seventh power, and apply the external
layer. Its 22 middle rounds add one constant and raise coordinate zero
to the seventh power, then apply the internal layer. The external layer
uses four M4 products and adds the vector sum of those products to each
group. The internal layer multiplies by the pinned diagonal and adds the
sum of the input coordinates to each coordinate.

The pinned aggregation implementation reads `FFT4` parameters as
`[firstW, incW, scale, type]`. For one coordinate with inputs `a,b,c,d`,
write `w=firstW` and `i=incW`. Type 2 outputs the four values
`a+wb, a-wb, c+wid, c-wid`, each multiplied by `scale`. Type 4 forms
`e=a+w²b`, `o=a-w²b`, `p=wc+w³d`, and `m=i(wc-w³d)`. Its outputs
are `e+p, o+m, e-p, o-m`, each multiplied by `scale`.

The equations come from the pinned [Circom gate sources](https://github.com/0xPolygonHermez/pil2-proofman/tree/8db05c95d94d40ddb08547afc6b96d36a541a869/setup/stark-recurser/stark2circom/circom_verifier/circuits.gl).
The parameter order is confirmed by the pinned [Poseidon2 aggregation setup](https://github.com/0xPolygonHermez/pil2-proofman/blob/8db05c95d94d40ddb08547afc6b96d36a541a869/setup/stark-recurser/plonk2pil/setups/poseidon2/aggregation.rs#L270).
