# Public second sumcheck implementation

An explicit `PUBLIC_SECOND=true` mode now removes the private masks for
MulPerm's second sumcheck. Actual 65,536-row AES proofs verify with this mode
and 18 mask queries. The direct-selector fixture emits **62,011 compact
bytes**, compared with **68,507 bytes** for the private-second, 20-query
baseline. The full-shape synthetic compact codec check gives **108,584 bytes
including the submission envelope**. The latter is a structural size test,
not a full 2^24-row cryptographic proof.

## Protocol and API

The fifth type parameter of `ZkHyperPlonk` is
`const PUBLIC_SECOND: bool = false`. Its default preserves the private-second
protocol. True mode retains the existing second-sumcheck coefficient wire,
epsilon challenge, auxiliary-target field, and five-claim PCS interface.
It changes the second mask polynomial to zero and removes its coefficient
span from the private pool. The second anchor has an empty mask covector
and the required value zero.

Both prover and verifier explicitly require the second auxiliary target to
be zero. They also require the replayed second terminal residual to be zero.
That residual is the claimed terminal minus epsilon times the expected
public-index relation. The verifier checks it before calling the PCS
verifier. The retained epsilon challenge has a separate `1/|F|` soundness
term; passing these tests does not discharge the security argument.

True mode adds `public-index-zero-mask-v1` under the
`second-sumcheck-mode` parameter-ID tag. False mode adds no tag and preserves
the prior parameter transcript. Prover keys, borrowed verifier keys, owned
public verifier keys, and both workspaces retain the mode. Prove and verify
reject mismatched key or workspace modes. Public-key reconstruction derives
the mode-bound ID and checks the caller's expected ID.

The additive workspace methods are:

```text
ZkHyperPlonkProverWorkspace::new_with_public_second(index, mulperm, bool)
ZkHyperPlonkVerifierWorkspace::new_with_public_second(index, mulperm, bool)
ZkHyperPlonkProverWorkspace::required_private_mask_elements_with_public_second(index, mulperm, bool)
ZkHyperPlonkProverWorkspace::required_private_mask_elements_for_verifier_with_public_second(index, mulperm, bool)
```

Existing constructors select false. The full second kernel-mask and terminal
covector buffers remain allocated to match the existing kernel interfaces;
the prover resets the kernel-mask buffer to zero for every proof. The private
second mask vector is empty. This change removes communication and random
mask sampling; it does not specialize away the second kernel's zero-mask
arithmetic.

`PrivateLinearClaim::unmasked` and `PrivateLinearMask::empty` provide explicit
zero-dimensional relations. Existing `new` constructors still reject empty
covectors or masks. The WHIR schedule retains the empty second claim, so
claim weights and indices are unchanged. Its mask-installation and covector
loops advance the coefficient offset by zero at that claim. A focused test
checks the following witness-mask positions and relation weights.

## Actual proof measurements

Both variants below use 65,536 rows, arity 16, three switches, four static
mask lanes, common mask domain size 65,536, fresh-main leaf width one, and
eight main queries per stage. Both use AES grinding at four-bit difficulty,
29 PCS tickets and 20 outer tickets. These are correctness fixtures, not
benchmarks or the full registered witness.

| Quantity | Private second, ordinary | Public second, ordinary | Private second, direct | Public second, direct |
|---|---:|---:|---:|---:|
| Mask queries | 20 | 18 | 20 | 18 |
| Private pool, field elements | 369 | 129 | 387 | 147 |
| Fixed PCS bytes | 11,768 | 7,704 | 12,024 | 7,960 |
| PCS framing bytes | 331 | 331 | 331 | 331 |
| Actual compact authentication | 49,920 | 46,560 | 50,144 | 47,712 |
| Compact PCS | 62,019 | 54,595 | 62,499 | 56,003 |
| Outer bytes | 5,720 | 5,720 | 6,008 | 6,008 |
| **Compact proof** | **67,739** | **60,315** | **68,507** | **62,011** |
| **Canonical proof** | **70,107** | **62,459** | **70,875** | **64,139** |

The private pool shrinks by 240 extension-field elements in both fixture
variants. Their fixed PCS cost falls by 4,064 bytes: 3,840 removed mask
coefficients and 224 fewer encoding-seed bytes after retuning q20 to q18.
The outer wire is unchanged. Authentication differences depend on the new
transcript's sampled query positions as well as the smaller query count.
The public-second direct fixture has seven distinct terminal rows from eight
queries; its omitted fresh values occupy 2,128 bytes, versus 2,144 without
that collision. The component audit uses the actual distinct-row counts.

## Full-shape serialization target

The full relation has 26 MulPerm variables and four groups. Its first mask
requires 208 elements; its second requires 448; witness masks require three.
Thus the private pool falls from 659 to 211 elements. The packed static
container falls from 724 to 276 elements, including the same four 16-element
PCS sumcheck blocks and one padding element. Its width remains four.

| Full-shape component | Private second, q20 | Public second, q20 | Public second, q18 |
|---|---:|---:|---:|
| Fixed PCS | 20,856 | 13,688 | 13,464 |
| Framing | 331 | 331 | 331 |
| Maximum compact authentication | 87,104 | 87,104 | 84,320 |
| Compact PCS | 108,291 | 101,123 | 98,115 |
| Outer | 10,200 | 10,200 | 10,200 |
| Submission envelope | 269 | 269 | 269 |
| **Complete compact submission** | **118,760** | **111,592** | **108,584** |

The q18 target saves 10,176 bytes: 7,168 removed private-pool bytes, 224 seed
bytes, and 2,784 maximum authentication bytes. The shape tests derive
maximum binary Merkle frontiers from actual tree geometry and exercise the
actual PCS and outer codecs with placeholder fields and roots. They allocate
no full-size codewords or prover workspace. The existing adapter envelope
adds the independently checked 269 bytes.

This mode does not change the default adapter profile or its registration.
The q18 agreement/list-size accounting remains a separate mathematical
obligation. No terminal-lane compression is implemented here.

## Validation and source scope

The actual proof fixture covers public-only verifier reconstruction,
canonical and compact codec replay, fresh repeated proving, changed nonce
and grinding tickets, malformed encodings, invalid witnesses, wrong
selector modes, and wrong transcripts/statements. Public-second checks also
cover zero auxiliary output, zero kernel masks, the empty second span,
mode-bound parameter IDs, wrong key/workspace modes, changed second
auxiliary target, and a changed terminal second-sumcheck coefficient.

Commands run serially from the Hypercat workspace:

```text
cargo test --release -p hypercat --features experimental-native-zk --lib public_second -- --nocapture --test-threads=1
cargo test --release -p hypercat --features experimental-native-zk --lib ml_plonk::hyper::zk_snark:: -- --nocapture --test-threads=1
cargo test --release -p hypercat --features experimental-native-zk --lib pcs::whir::zk:: -- --nocapture --test-threads=1
cargo check --release -p hypercat
```

The existing adapter call sites also compile with
`cargo check --release --features small-wrapper-v2` from the adapter
workspace. They retain the default false mode.

The targeted suite passes three tests. The broader suites pass 18 outer
tests and 61 WHIR tests; they include the legacy false-mode fixtures, whose
AES proof byte counts remain unchanged. Default-feature compilation passes.
Existing repository warnings remain. No benchmark was run.

Production changes are confined to these Hypercat files:

- `hypercat/src/ml_plonk/hyper/zk_snark.rs`: mode, parameter binding,
  workspaces, zero checks, and actual proof fixtures.
- `hypercat/src/ml_plonk/hyper/mulperm.rs`: read-only auxiliary-target getter.
- `hypercat/src/pcs/mod.rs`: additive zero-dimensional relation constructors.

Related test changes are in
`hypercat/src/pcs/whir/zk/private_linear.rs`,
`hypercat/src/pcs/whir/zk/codec_shape_tests.rs`, and
`hypercat/src/ml_plonk/hyper/zk_snark/codec_shape_tests.rs`.
Exact source hashes, logs and parsed component ledgers are in
`results/public-second-implementation/`.

The next step is to evaluate the separately specified terminal compression
against this baseline, preserving these explicit zero checks and mode
binding. A full 2^24-row cryptographic proof remains unrun locally.
