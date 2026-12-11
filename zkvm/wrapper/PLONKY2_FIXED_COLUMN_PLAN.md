# Derive the fixed columns in the terminal verifier

The terminal proof opens 43 public polynomials, including six constant and selector columns and 37 permutation sigma columns. The verifier can evaluate those polynomials from its registered key. With the existing native codec geometry, this gives a complete-packet ceiling of 37,042 bytes at 8,192 trace rows and eight queries. The nine-query ceiling at that trace size is 40,910 bytes. These are projections for an independent-coefficient profile using the native codec layout. The derived-column codec is implemented for the powers and affine variants under distinct registrations. The independent-coefficient candidate remains unimplemented. [Terminal implementation](PLONKY2_TERMINAL_IMPLEMENTATION.md) Â· [Independent-coefficient screen](PLONKY2_TWO_SECURITY_MODES.md)

## Registration and coefficient storage

Let \(F\) be Goldilocks, \(K/F\) quadratic, and \(n\) the registered trace size. The circuit builder produces the ordered fixed tuple, with the constant and selector columns followed by the 37 sigma columns. Store each polynomial as exactly \(n\) coefficients, ascending by degree and padded with zeros. Encode every coefficient as a canonical little-endian unsigned 64-bit integer. For \(k\) fixed columns the coefficient section occupies exactly \(kn\cdot8\) bytes. The table projects \(k=43\) for circuits with six constant and selector columns. The common circuit metadata, registration digest, and distribution framing have their own storage costs.

| Trace rows | Fixed coefficients | Coefficient bytes | Approx. MiB |
| ---: | ---: | ---: | ---: |
| 4,096 | 176,128 | 1,409,024 | 1.344 |
| 8,192 | 352,256 | 2,818,048 | 2.688 |

The registered circuit and child verifier determine these polynomials. At key installation, derive the tuple from the approved circuit build or compare against a digest independently pinned from that build. A domain-separated registration digest binds the canonical common circuit data, proof and codec versions, field and domain conventions, coefficient count and order, exact coefficient bytes, challenge generator, overlap, and parameters. The verifier pins the approved registration identifier and rejects missing or mismatched key material. In particular, a proof submitter supplying a polynomial tuple cannot authorize that tuple merely by supplying its digest. The registration digest enters the first transcript prefix with the proof nonce and external public inputs. The registered tuple supplies the fixed-column binding directly, so this profile can omit the fixed Merkle tree from its prover and verifier interfaces. [Existing transcript and registration](PLONKY2_FULL_TRANSCRIPT_ZK.md)

## Proof encoding and transcript reconstruction

The compact packet carries the nonce, three private roots, 165 extension openings, FRI roots, final coefficients, and work index. The openings are the suffix of the full 208-element vector after removing \(P_0(\zeta),\ldots,P_{42}(\zeta)\). The two grand-product openings at \(g\zeta\) stay in that suffix. The packet then carries the private initial rows and their three shared Merkle frontiers, followed by the FRI blocks and frontiers. As in the native codec, query positions come from the transcript, and each distinct FRI block omits one recoverable extension value.

The prover computes the full opening vector and absorbs it in the prescribed order. It writes only the suffix to the compact packet. When the verifier parses the header, it reproduces the transcript through the private roots and derives \(\zeta\). It evaluates the registered \(P_j\) at \(\zeta\), restores the full vector, and absorbs it before deriving the batch coefficients. It restores the original indexing used by the quotient check and by the initial FRI batch. The fixed columns still contribute their raw values and divided differences in the batch.

For each distinct queried LDE index \(i\), the verifier computes \(x_i=s\omega^{\operatorname{rev}_h(i)}\), where \(s\) is the registered coset shift, \(\omega\) generates the size-\(2^h\) LDE subgroup, and \(\operatorname{rev}_h\) reverses \(h\) bits. It computes the 43 values \(P_j(x_i)\) locally. It authenticates the other three rows under their private roots, then uses all four logical rows to reconstruct the omitted FRI value. Identical query positions reuse the fixed evaluations.

A port can split the current challenge driver at the DEEP point. An internal prefix helper returns the transcript state and the challenges through \(\zeta\). The codec restores the opening vector with that state, then invokes the remaining challenge driver. The verifier can carry the reconstructed openings, challenges, and evaluated rows in decoder-owned state through quotient and FRI verification, so the normal byte entry point performs one evaluation pass. The fixed row has no authentication-path slot in the derived format. An object-level verifier should derive the fixed values itself or accept only decoder-owned derived state. Prover-supplied fixed values must never serve as authenticated values. Keep the legacy codec under its existing registration and reject trailing bytes in the derived format. [Native codec and proof structure](PLONKY2_TERMINAL_IMPLEMENTATION.md)

## Native codec byte bounds

Assume rate \(2^{-11}\), cap height zero, 25-byte digests, and the current native codec's shared-frontier format. Independent coefficients leave the ordinary FRI degree schedule intact. The schedules \([3,3]\) at \(n=4096\) and \([4,3]\) at \(n=8192\) both leave 64 final extension coefficients. Both have fold-tree heights 20 and 17. The initial tree heights are 23 and 24.

For \(t\) queries and tree height \(h>0\), let \(m=\min(t,2^{h-1})\). The maximum frontier has
\[
B(h,t)=2+\sum_{j=1}^{h-1}\min(m,2^j)-m
\]
digests. This is the occupied-parent count times two, summed across levels, minus the occupied-child count. Spreading openings across distinct penultimate nodes attains the bound. The codec transmits at most \(t\) distinct rows at all four tested geometries. With fold bits \(b_1,b_2\) and fold heights \(h_1,h_2\), the derived payload ceiling is
\[
\begin{aligned}
&32 + 5\cdot25 + 165\cdot16 + 8 + 64\cdot16\\
&\quad+ 8t(139+14+24)
 + 16t\sum_{i=1}^{2}(2^{b_i}-1)
 + 25\bigl(3B(h,t)+B(h_1,t)+B(h_2,t)\bigr).
\end{aligned}
\]
This formula charges the nonce and work index, and uses the native layout that infers query indices and row framing. Add 269 bytes for the modeled application envelope. To recover the ceiling with the fixed Merkle tree, add \(43\cdot16 + 43\cdot8t + 25B(h,t)\) bytes. [Terminal packet ledger](tools/plonky2_terminal_zk_cost.py)

| Trace rows | Queries | Derived payload | Derived with envelope | With fixed tree and envelope | Bytes below 40,000 with derived columns |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4,096 | 8 | 35,149 | 35,418 | 42,858 | 4,582 |
| 4,096 | 9 | 38,814 | 39,083 | 47,317 | 917 |
| 8,192 | 8 | 36,773 | 37,042 | 44,682 | 2,958 |
| 8,192 | 9 | 40,641 | 40,910 | 49,369 | âˆ’910 |

The historical ledger reports 37,114 and 40,991 bytes at 8,192 rows. Its surviving query-position and row markers add \(9t\) bytes. The native codec derives those positions and counts from the registration and transcript. The capacities above still require the specified circuit geometry and independent-coefficient protocol. In particular, the independent-coefficient capacity screen leaves its exceptional-set, extraction, and chain accounting assumptions open. With \(t=8,9\), the privacy construction needs quotient overlap at least \(t+2\), namely 10 or 11. [Historical capacity screen](PLONKY2_TWO_SECURITY_MODES.md) Â· [Joint privacy conditions](PLONKY2_AFFINE_TERMINAL_ARGUMENT.md)

## Verifier computation and L1 availability

The evaluator computes \(43(t+1)\) polynomial values in the worst case. It computes \(43t\) at base-field query points and 43 at the single extension-field point. Seed Horner evaluation with the leading coefficient of each length-\(n\) vector. Each base-field step uses one \(F\) multiplication and one \(F\) addition. Each extension-field step uses one \(K\) multiplication and an addition to the base coordinate. The table counts the fixed-column evaluation pass only. It excludes domain-point derivation, transcript replay, key installation, quotient checks, and FRI.

| Trace rows | Queries | Base-field multiplications and additions, each | Extension multiplications and base-coordinate additions, each |
| ---: | ---: | ---: | ---: |
| 4,096 | 8 | 1,408,680 | 176,085 |
| 4,096 | 9 | 1,584,765 | 176,085 |
| 8,192 | 8 | 2,817,704 | 352,213 |
| 8,192 | 9 | 3,169,917 | 352,213 |

A coefficient-major layout can reuse each coefficient across the distinct query points and parallelize across columns. The operation counts assume native execution and count the extension multiplication as a field operation in \(K\). They do not estimate the execution cost of an L1 verifier.

The sub-40,000-byte figures assume the verifier already has authenticated access to the coefficient section. A native verifier can cache it after registration and charge loading and validation at installation. An L1 verifier needs the same bytes available through its actual execution interface. A pinned digest, a downloadable artifact, or an off-chain cache alone cannot supply those coefficients to consensus execution. Persistent chain storage or a chain-supported data source must account for provisioning, retention, and reads. A call that supplies all coefficients must charge all 1,409,024 or 2,818,048 bytes plus authentication and framing to that call. A commitment with a separate evaluation proof is another protocol with its own bytes and verification work.

The next decision is whether the target verifier can access the registered coefficients without per-proof delivery. If it can, the 8,192-row eight-query geometry has 2,958 bytes of envelope-inclusive margin before additional format changes. The independent-coefficient profile remains a proposal. The existing derived-column prover and verifier are tested against locally built keys; an authenticated key-loading interface and application-level measurements remain separate work.

## Packing constant assignments into fewer rows

The synthetic probe with three PLONK repetitions in the high-rate child had 3,486 terminal gates before build, 873 distinct constant targets and 168 existing constant slots. The builder adds two public-input gates and 512 mask rows. The remaining 96 rows can hold at most \(96c\) extra assignments at \(c\) slots per row. With 705 assignments left, eight is the smallest fitting width for this probe's geometry. Four slots would require 177 rows, while eight require 89 and sixteen require 45. In general the fit condition uses the outstanding count immediately before the constant-gate loop, after the builder's public-input and lookup work.

Both widened configurations proved and passed fresh replay at 4,096 rows. They use affine batching, derived fixed columns, two terminal PLONK repetitions, rate bits 3, 13 queries, work bits 4 and fold bits [3, 3]. The strict degree schedule is [4136, 520, 68].

The eight-slot fit leaves seven padding rows in this two-public-word probe.
The bridge has 68 public words. Rebuild with that interface before selecting
the packed width; its longer child and parent public-input hashes can consume
the remaining rows. The 16-slot variant leaves more room. Neither measured
fit proves that the application or a retuned affine inner verifier fits.

| Constant slots per row | Constant and selector columns | All fixed columns | Fixed coefficient bytes | Measured payload | Payload ceiling |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 12 | 49 | 1,605,632 | 39,663 | 40,538 |
| 16 | 20 | 57 | 1,867,776 | 39,788 | 40,538 |

Each packed slot contributes a degree-one gate equation and uses one routed wire. In these builds the 16-entry random-access gates have one spare routed slot at either width, so the wider limit leaves their gate shape unchanged. The selector grouping still satisfies the terminal's degree check, and the packed constant equations stay below the existing maximum gate constraint count. The fixed rows and claims participate in the batch, taking it from 414 nonmask inputs to 426 or 442. Both fit the same 512-word padding, nine equal-degree levels and one asymmetric mask level. The private widths, mask rows and overlap requirement are unchanged. A new registration binds the wider gate and the exact fixed coefficient tuple.

The prior 4,096-row affine screen's derived payload ceiling and terminal coefficient bounds apply to either fixed width **at the screen's parameters**. Derived encoding still sends 165 extension openings and the same three private row widths. The coefficient bound uses the same affine depth, gate bound, routed width and degree schedule at those parameters. The registered coefficient storage and verifier evaluation counts must use 49 or 57 columns. A ceiling that includes a transmitted fixed tree must also use the new width. The probe uses different LDE, work and folding parameters, so the probe's measurements provide no application-size or 100-bit security result.

## Affine mode at lower LDE rates

The implemented combination of affine batching and derived fixed
columns can also use the published finite affine bounds. A separate
screen used the existing finite-bound evaluator with rate bits at
most 11, at most 15 queries, and 32 or 36 work bits. It checked the
interpolation inequalities at every affine level and recomputed the
native codec ceiling with the exact final coefficient count.
The table gives the smallest validated profiles in this grid for
each trace size and work setting. These are projections on the
six-constant-column application geometry, with its 269-byte envelope.

| Rows | Work bits | Rate bits | Queries | Fold bits | Strict degrees | Payload | With envelope | Dense wire array | Terminal coefficient bits |
| ---: | ---: | ---: | ---: | --- | --- | ---: | ---: | ---: | ---: |
| 4,096 | 32 | 11 | 13 | 4 | 4112, 261 | 52,184 B | 52,453 B | 8.4375 GiB | 100.688 |
| 4,096 | 36 | 11 | 13 | 4 | 4112, 261 | 52,184 B | 52,453 B | 8.4375 GiB | 102.174 |
| 8,192 | 32 | 11 | 13 | 4, 3 | 8256, 520, 68 | 56,177 B | 56,446 B | 16.875 GiB | 100.109 |
| 8,192 | 36 | 11 | 13 | 4, 3 | 8256, 520, 68 | 56,177 B | 56,446 B | 16.875 GiB | 101.473 |

With a rate-bit cap of 10, the smallest 4,096-row ceiling is 54,409
bytes at either work setting, with a 4.21875 GiB wire array.
At 8,192 rows the cap-of-10 ceilings are 62,161 bytes at 32 work
bits and 58,496 bytes at 36 work bits, with an 8.4375 GiB wire
array. At 36 work bits and rate bits 9, the screen found 56,165
bytes at 4,096 rows with a 2.109375 GiB wire array and 60,286
bytes at 8,192 rows with a 4.21875 GiB wire array. At 32 work
bits no screened profile with rate bits at most 9 reached the
coefficient target under the 15-query limit.

Expected unbounded honest work is $2^{32}$ or $2^{36}$ trials.
The wire array counts just $135\cdot8$ bytes per LDE point.
The exponents bound the sum of terminal field and trial
coefficients before adaptive group counts, Merkle and key
binding terms, and recursive extraction. The screen does not
certify any application packet or whole-chain security level.
[Finite-bound evaluator](tools/plonky2_terminal_affine_screen.py) /
[Screening driver and independent checker](tools/plonky2_affine_derived_screen.py)
Â· [Exact profiles and per-round bounds](results/plonky2-affine-derived-low-rate.json).
