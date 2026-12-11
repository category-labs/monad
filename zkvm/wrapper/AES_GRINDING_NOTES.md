# Transcript-keyed AES grinding: candidate design

Status: integrated and verified as the wrapper default, 2 December 2026. The
[conditional accounting](AES_GRINDING_ACCOUNTING.md) and
[benchmark report](AES_GRINDING_BENCHMARK.md) document the primitive;
[the integration report](AES_GRINDING_INTEGRATION.md) records complete AES
proofs and legacy replay. The grinding-margin comparison measurements use
the BLAKE3 grinder.

The proposed optimization changes the per-nonce search primitive. It keeps the
Fiat–Shamir transcript, proof algebra, nonce encoding and acceptance predicate
width. The target property is resistance to finding a nonce that satisfies a
short output condition. It need not establish random-oracle behavior for every
possible use of the underlying function.

## Candidate interface

At an existing grinding point, squeeze a fresh 32-byte challenge from the
transcript under the appropriate fold/query label. Use those bytes as an AES-256
key K. The transcript prefix must already bind the registered profile,
statement, preceding prover messages and round position.

For a 64-bit nonce n, let X(n) be its canonical little-endian eight-byte encoding
followed by eight zero bytes. Compute

    Y = AES256_K(X(n)) XOR X(n).

Accept when the first g bits of Y are zero, using the existing bit-order
convention. Absorb n under the existing nonce label before deriving subsequent
proof challenges. Give the AES profile a new protocol/parameter identity so a
verifier cannot silently interpret a BLAKE3 nonce as an AES nonce.

Expand K once per grinding event, then evaluate batches with the same expanded
key. Changing keys between events therefore does not require a new key schedule
per nonce. AES-256 supplies a 256-bit key namespace from the existing transcript
squeeze; it does not change AES's 128-bit block width.

A key derived only from the statement is insufficient for the intended
per-event binding: a successful nonce could be reused while the prover changes
later commitments or messages. Deriving K at the actual grinding point binds
the work to that prefix. The remaining security analysis must include the
adversary's ability to try multiple prefixes and prequery candidate keys.

## Single-key search argument

Consider an ideal cipher: independently for each key K, its block map P_K is a
uniform random permutation of the 128-bit blocks. The classical adversary has
both forward and inverse access. Fix one key, with no prior queries under that
key, and a target condition that the first g bits of P_K(x) XOR x are zero.

After i distinct input/output pairs have been exposed for this key, a fresh
forward query fixes x and receives a uniform unused output y. At most
2^(128-g) outputs satisfy the condition. For a fresh inverse query, y is fixed
and x is uniform among unused inputs; again at most 2^(128-g) inputs satisfy
it. Requiring x to be a valid nonce encoding can only reduce that set.

Thus each fresh query succeeds with conditional probability at most

    2^(128-g) / (2^128 - i).

With at most q oracle queries and one final candidate output, q < 2^128, a
union bound gives at most

    min(1, (q+1) * 2^(128-g) / (2^128 - q)).

The extra query covers a candidate whose block pair has not been exposed.
Repeated queries reveal no new pair. This directly captures why an inverse
query does not trivially solve the feed-forward condition: choosing one end
of a fresh permutation pair leaves the other end random.

This is a single-key target-search argument, not a proof of the whole wrapper.
It does not require replacing the permutation by a random function and paying
a generic birthday switching bound merely to analyze this event. It also does
not establish that all random-oracle uses can be replaced by this construction.

## Accounting, prototype and remaining work

The joint accounting includes adaptive prefixes, advance cipher queries,
repeated keys and both orders of ticket/challenge exposure. In particular,
inverse queries require an extra cross-query term when the adversary inspects
bad challenges before completing their tickets. The single-key argument above
alone does not justify the wrapper's grinding discount. See the conditional
transfer in [the accounting](AES_GRINDING_ACCOUNTING.md).

Hypercat's `exploration/aes-grinding-bench` contains a checked AES-256 key
schedule and explicitly unrolled 14-round AES-NI/VAES kernels. The library's
existing `Aes128` interface is unchanged; `vaes256` denotes SIMD width, not
key size. Sequential Peach benchmarks measured about 6.3 times BLAKE3's
candidate throughput. The kernels are integrated into `crypto/aes_grinding`;
complete AES proofs passed independent verification in both encodings.

The default AES registration has prover/verifier transcript agreement, nonce
exhaustion and profile separation tests. Production qualification still
requires discharging the inherited Fiat–Shamir compiler
and transcript premises. The analysis is classical and ideal-cipher based;
standard secret-key AES security and quantum security are separate questions.
Faster honest grinding also means faster adversarial grinding, so equal bit
counts do not imply equal elapsed attack cost across primitives.
