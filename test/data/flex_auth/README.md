# Flexible authentication test vectors

Signatures over a 32-byte signing digest in the pure variant with an empty
context string, the form the FLEX_AUTH feature uses.
`category/crypto/flex_auth_test.cpp` reads them.

- `ml_dsa_65.json`: an ML-DSA-65 signature, generated with aws-lc v5.10.0.
  The key pair comes from `ml_dsa_65_keypair_internal` with the seed
  `00 01 .. 1f`. The signature comes from `ml_dsa_65_sign_internal` over the
  digest, with the prefix `00 00` (pure, empty context) and an all-zero `rnd`
  (the deterministic variant), so any FIPS 204 implementation reproduces it
  from the seed. The digest is the SHA-256 of `digest_preimage`.

The SLH-DSA-SHA2-128s tests reuse `test/data/slh_dsa/mip24_vectors.json`,
whose 32-byte-message vectors have the same form.
