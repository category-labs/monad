# Proof sizes for a leaf-only masking repair

The frozen chain submits a 36,759-byte terminal proof package with a 37,359-byte deterministic bound. The leaf accounts for 176,130 compact bytes internally. A candidate that adds four base-field values per leaf query and two quadratic-extension openings increases the leaf's compact ceiling by 928 bytes to 183,368. The terminal ceiling remains 37,359 bytes if the rebuilt terminal circuit has the frozen proof geometry.

These figures use the recovered source and the genuine-proof ledger from checkpoint 006. The candidate counts quantify its proof format. The cryptographic argument for the masks and the verifier changes is separate.

## Leaf proof

The frozen leaf has degree bound `N = 2^19 = 524,288`, an initial Merkle tree height of 22, 28 FRI queries, and cap height 4. The four initial oracles have widths `[84,139,24,20]` in base-field elements, including four salts in each private oracle. The proof contains 257 extension-field openings. FRI uses four 16-way folds with tree heights `[18,14,10,6]` and eight terminal coefficients.

For a width-only change to the existing oracles, let `w` count added base-field elements per initial query and `o` count added extension-field openings across both opening points. The raw leaf proof grows by `224w + 16o` bytes. The same formula gives the increase in the compact ceiling. For fixed query indices with `u` distinct draws, the compact payload grows by `8uw + 16o` bytes. Fresh commitments change the Fiat–Shamir transcript, so the measured compact size also depends on the new indices and Merkle frontiers. The frozen proof used 28 distinct initial indices.

| Candidate at the frozen degree | Added initial width | Added extension openings | Increase in compact ceiling |
| --- | ---: | ---: | ---: |
| Add both base-field coordinates of a quadratic-extension FRI mask to the quotient tree, with the verifier reading the mask at query positions | 2 | 0 | 448 B |
| Move from eight to nine masked quotient chunks per challenge, with two challenges | 2 | 2 | 480 B |
| Apply both changes to the quotient tree | 4 | 2 | 928 B |
| Add one base-field permutation polynomial to the existing permutation tree and open it at one extension point | 1 | 1 | 240 B |
| Add one base-field permutation polynomial to that tree and open it at both extension points | 1 | 2 | 256 B |

The quotient candidate uses chunks of degree below `N`, with offsets `[0,s,...,7s,7N]` for `s = N - 30`. The overlaps carry masks that cancel when the verifier recombines the chunks. The ninth chunk accommodates the smaller stride while covering the existing quotient degree budget. The FRI mask contributes directly to the initial FRI combination, alongside the usual opening quotients. This layout uses the quotient cap to bind both mask coordinates before the FRI batching challenge. It requires corresponding changes to the opening instance, native and recursive verifiers, and codecs.

The combined candidate changes the initial widths to `[84,139,24,24]` and the extension opening count to 259. The commitment caps, authentication budgets, index framing, fold caps and values, and terminal coefficient count have zero delta at the same FRI geometry. The raw proof grows from 190,272 to 191,200 bytes.

The proposed extension-field permutation argument has the same proof widths as the stock two-challenge base-field argument. One grand product and nine partial products in the quadratic extension occupy 20 base-field coordinates. Both grand-product coordinates open at the shifted point. The leaf byte delta is zero if the revised permutation constraints fit the existing quotient degree budget and preserve the two quotient challenges. Recursive constraint evaluation still changes.

A second quotient layout keeps eight chunks per challenge at stride `N` and permits degree below `N + 30`. If a revised FRI schedule uses the same LDE domain and four folds with nine terminal coefficients, the two mask columns add 448 bytes and the extra coefficient adds 16 bytes. That gives a leaf ceiling of 182,904 bytes at an effective FRI rate of 9/64. This layout needs a soundness analysis for the changed degree test and a format that decouples the LDE size from the coefficient bound.

If transcript ordering requires a separate prechallenge cap for the FRI mask, a fifth tree of the same height with two field elements per leaf costs 16,348 bytes in the compact ceiling. That total comprises 512 cap bytes, 448 query-value bytes, 15,360 authentication bytes, and 28 path-length bytes. An additional extension opening costs 16 bytes if required. The raw authentication term is 16,128 bytes, giving a total raw increment of 17,116 bytes before any extra opening. Each additional salt column adds 224 bytes. These figures assume the additional tree uses the same query indices as the existing oracles.

For other geometries, the compact ledger counts each cap as `2^c * h` bytes, where `c` is cap height and `h` is digest bytes. An initial tree of height `H` and width `W` contributes `8W` per distinct query, one path-length byte, and its compressed authentication frontier. A fold of arity `2^a` contributes `16 * (2^a - 1)` per distinct folded index, one path-length byte, and its compressed frontier. The raw proof carries all `2^a` values per fold query and a full authentication path. The terminal polynomial contributes `16 * 2^(d - sum(a))` bytes at leaf degree bits `d`. The compact encoder also spends four bytes per draw on its initial index.

For `H > c`, the worst-case frontier in digests at draw count `q` is `2 min(m, 2^c) - m + sum(min(m, 2^j), j = c+1 .. H-1)`, where `m = min(q, 2^(H-1))`. A tree of height `c` needs zero authentication digests. For example, degree bits 20 at the frozen rate and four folds add 7,168 authentication bytes and 128 terminal coefficient bytes to the leaf ceiling. The resulting ceiling is 190,664 bytes with the four-column candidate.

## Recursive chain and submission

The leaf compiler recorded 424,547 rows before blinding. The stock blinding rule adds 11,518 rows at the frozen degree, including paired rows for the permutation polynomials. There are 88,223 padding rows available at that degree. This budget applies to the net increase in rows after public-input hashing, constant placement, and blinding. Adding committed columns outside the circuit may use zero leaf rows, while still changing the first recursive verifier.

Each recursion circuit verifies its child using a constant child key and carries 68 public inputs. The parent instantiates a raw proof target from child common data, so the parent's circuit cost depends on the child proof dimensions and algebra. The compressed child's byte count does not determine the parent's circuit size. A joined quotient tree expands from 20 to 24 elements in the combined candidate. Both widths use three rate-eight Poseidon permutations to hash the quotient leaf per query. Added opening reductions, altered quotient recombination, and incorporation of the FRI mask still change the verifier circuit.

| Stage | Recorded gates before build | Padded rows | Rows minus recorded gates |
| --- | ---: | ---: | ---: |
| Standard 1 | 5,486 | 8,192 | 2,706 |
| Standard 2 | 4,001 | 8,192 | 4,191 |
| Standard 3 | 3,974 | 4,096 | 122 |
| High rate | 3,800 | 4,096 | 296 |
| Final | 3,270 | 4,096 | 826 |

The last column is a screening threshold. Build-time gates consume part of it. An unchanged padded degree at one stage also does not imply unchanged common data. Selector groups and constants can affect the proof shape seen by the next stage. Fixed child key values flow through constant placement, which can change the built circuit.

The terminal codec uses seven queries, rate bits 11, 25-byte digests, cap height zero, folds `[3,3]`, four initial oracles of widths `[43,135,10,16]`, and 206 extension openings. The deterministic complete bound is the stock compact ceiling minus the 544 public-input bytes plus the 269-byte application envelope and statement. If the rebuilt final stage fits in 4,096 rows and keeps these dimensions, its bound is 37,359 bytes. At 8,192 rows with the same widths and profile, the bound is 39,433 bytes. The increase is 1,050 bytes for the six authentication trees and 1,024 bytes for the terminal polynomial. At the frozen degree, each extra queried base-field column costs 56 bytes and each extra extension opening costs 16 bytes.

The ledger can be computed from rebuilt common circuit data before proof generation. A follow-up can first instantiate the patched recursive circuits and record their pre-padding rows, final degree, selector and opening counts, and FRI dimensions. The exact submission length and the verifier digest require the rebuilt chain and its new transcript.

Sources in the frozen restoration include bridge `src/compiler.rs::predict_leaf_rows`, `src/recursion.rs::recursive_builder`, `src/accounting.rs::compact_upper_bound`, and `src/submission.rs`. Upstream dimensions and encoding come from `plonk/circuit_builder.rs`, `recursion/recursive_verifier.rs`, `fri/recursive_verifier.rs`, `fri/reduction_strategies.rs`, and `util/serialization/mod.rs`. The frozen results are summarized in [PLONKY2_BASELINE_FREEZE.md](PLONKY2_BASELINE_FREEZE.md).
