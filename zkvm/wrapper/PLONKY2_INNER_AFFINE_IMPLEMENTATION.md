# Affine FRI in the inner Plonky2 verifier

The checkpoint also passed a clean offline restore. All 6,076 archived files
were authenticated and checked after extraction. An empty build target using
the restored source and vendored dependencies passed 116 library tests and
three documentation tests, with one existing ignored test in each group.
The restored build then replayed all three saved six-proof profiles. Separate
no-default-features and workspace checks passed in the working checkout.
The frozen application's manifest and baseline metadata hashes are unchanged.

See the [conditional chain theorem](PLONKY2_AFFINE_CHAIN_THEOREM.md) for the
extraction interface and remaining assumptions. It carries the auxiliary
choices admitted by recursive verification; it does not assume every extracted
child proof also passes canonical native verification.

The affine mode changes FRI inside the stock PLONK proof used by the five Poseidon stages. Each recursive parent verifies the registered mode of its concrete child. The external terminal proof retains its own affine transcript and fixed-column configuration. Powers remains the default inner mode and retains its existing proof layout and transcript.

## Batch and folds

Let \(F\) be the base field and \(K/F\) the extension used by FRI. For each opening claim \((f,z,v)\) in the stock instance order, the initial affine word consists of the divided difference \((f(X)-v)/(X-z)\). The prover and verifier reduce the ordered list, padded with public zeros to \(2^s\) words. The probe uses \(s=9\). The terminal proof has a separate batch over raw words and divided differences, with an additional mask polynomial. [Inner design](PLONKY2_INNER_RETUNE_PLAN.md) · [Terminal equations](PLONKY2_AFFINE_TERMINAL_ARGUMENT.md)

At each level, the prover and verifier draw a triple \((\theta,u,\nu)\) from the challenger. They combine pairs of words \(f,g\) by
\[
g(x)+(u+\nu x)(f(x)+\theta g(x)).
\]
The level shares its triple across all pairs. The challenger absorbs the opening claims before drawing the initial group and absorbs each fold cap before drawing that fold's group. The prover streams the polynomial reduction and uses the registered LDE domains. The native and recursive verifiers evaluate the same combination at the authenticated query points. The recursive circuit computes the two weights \(u+\nu x\) and \(1+\theta(u+\nu x)\) once per level and query.

A fold of arity \(r=2^b\) reduces the monomial coefficients of the interpolant on each fiber. Both verifiers derive the fiber coefficients from the bit-reversed committed evaluations. They use the child coordinate \(y=x^r\) to evaluate the affine weights. Let \(d_i\) be the strict coefficient bound for the polynomial at fold \(i\). The implementation chooses the smallest \(d_0\ge n+s\) that satisfies every divisibility condition \(r_i\mid d_i\), with \(d_{i+1}=d_i/r_i+b_i\). The LDE domain size divides by \(r_i\) at each step. The final polynomial carries exactly \(d_{\rm final}\) coefficients, including any required zero coefficients. The decoder, the recursive proof target, and the final polynomial check all use that length. [Degree and fold design](PLONKY2_INNER_RETUNE_PLAN.md)

The registered FRI configuration distinguishes affine from Powers, specifies the initial batch depth, and determines the fold and degree schedules. Registration checks bound the number of stock opening claims by \(2^s\), including lookup and shifted claims. The native prover rejects affine variable-degree padding. Compressed reconstruction uses the same affine batch and fold evaluators to recover the omitted value for the first query into each distinct fold leaf.

## Measured synthetic chain

The probe builds a multiplication leaf, three standard Poseidon recursive stages, one high-rate Poseidon stage, and the external terminal circuit. Each parent pins the concrete child verifier and forwards the complete public input vector. The 68-word variant uses the product and sum \([42,13]\) followed by 66 zeros. The statement exercises the interface width with synthetic inputs.

On December 8, 2026, the three-repetition affine inner profile produced six proofs that passed in-process verification. A fresh process rebuilt all registrations and accepted all six saved proofs. The saved two-repetition Powers and three-repetition Powers with 16 terminal constant slots also passed fresh-process replay. The backend suite recorded 116 passes and one ignored test. The separate affine filter recorded 12 passes. [Measured report and SHA-256 fingerprints](results/plonky2-inner-affine-probe.json)

| Stage | Gates before build | Padded rows | Strict degree schedule | Extension openings | Raw proof bytes | Compact proof or packet bytes |
| --- | ---: | ---: | --- | ---: | ---: | ---: |
| Blinded leaf | 513 | 16,384 | 19,392 / 1,216 / 80 / 9 | 276 | 153,764 | 137,534 |
| Standard 1 | 7,909 | 8,192 | 8,384 / 528 / 37 | 277 | 137,784 | 126,398 |
| Standard 2 | 7,284 | 8,192 | 8,384 / 528 / 37 | 277 | 137,784 | 126,701 |
| Standard 3 | 7,284 | 8,192 | 8,384 / 528 / 37 | 277 | 137,784 | 125,421 |
| High rate | 7,284 | 8,192 | 8,384 / 528 / 37 | 277 | 72,920 | 69,888 |
| Terminal | 6,715 | 8,192 | 8,232 / 1,032 / 132 | 221 | — | 41,937 |

The terminal's deterministic payload ceiling is 43,187 bytes. Both terminal payload figures exclude the application envelope and use 13 queries, rate bits 3, and four work bits. The derived key contains 56 columns of 8,192 coefficients, occupying 3,670,016 bytes in canonical encoding. The envelope and any key delivery have separate costs. The affine chain uses a synthetic relation and reduced terminal parameters. Security accounting still needs the stage-specific interpolation bounds, list caps, and adaptive budgets. [Opening transfer and bound inputs](PLONKY2_INNER_AFFINE_TRANSFER.md)

## Archive replay

A three-repetition affine run with 16 terminal constant slots uses the following command. The output path must be new and outside a Git checkout.

~~~powershell
cargo run --locked --offline --release -p plonky2 --example inner_retune_probe -- --repetitions 3 --leaf-degree-bits 10 --affine-inner --public-words 68 --terminal-constant-slots 16 --out <new-directory>
~~~

Fresh-process replay adds `--verify` and uses the saved output directory. The probe rebuilds the verifier data, checks the five saved raw inner proofs, and verifies the terminal packet against the rebuilt registration and the expected statement. The archive tool collects the source tree and lockfile, vendored dependencies, supplied evidence, and a hash manifest. The generated `replay.ps1` selects each run from its report and preserves the legacy Powers invocation. With `-RunTests`, it runs the full Plonky2 package suite in locked offline release mode with one test thread before replaying evidence. [Preservation tool](tools/preserve_terminal_zk.py)
