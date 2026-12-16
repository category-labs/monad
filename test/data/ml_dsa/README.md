# ML-DSA test vectors

- `mip27_vectors.json`: the precompile vectors published with MIP-27
  (<https://mips.monad.xyz/assets/MIP-27/vectors.json>; `monad-xyz/MIPs`,
  `assets/MIP-27/vectors.json` at commit
  `6c90dd9c71d0ba3d1f801d658e261384935eaa87`), unchanged: 27 cases for each
  of `VERIFY_MLDSA44`, `VERIFY_MLDSA65` and `VERIFY_MLDSA87`, each with its
  input, the gas available to the call, the call status, the return data
  and the gas consumed. SHA-256
  `c3fcbc2369d037e63fe492ddafc9cc37fd195da47e26431547178a5d40552ddd`. CC0.
- `acvp_sigver.json`: the NIST ACVP signature verification vectors
  (`usnistgov/ACVP-Server`,
  `gen-val/json-files/ML-DSA-sigVer-FIPS204/internalProjection.json`, at
  commit `c719d09ba78c58c8a2083f0967c23fafb2e088bc`, release v1.1.0.44) of
  the three groups, one for each parameter set, that verify through the pure
  external interface without an external μ, the only interface
  `category/crypto/ml_dsa.hpp` offers. The pre-hash, external-μ and
  internal-interface groups are dropped, as are the fields the verifier
  does not read. 45 tests, 9 of them valid signatures. Public domain.
- `acvp_siggen.json`: the six tests of the NIST ACVP signature generation
  vectors (`gen-val/json-files/ML-DSA-sigGen-FIPS204/internalProjection.json`
  at the same commit) that sign through the pure external interface with a
  255-byte context, the longest FIPS 204 allows: one deterministic and one
  hedged signature for each parameter set. Each is a valid signature, kept
  without its private key and signing randomness. Public domain.

`scripts/fetch-ml-dsa-vectors.py` regenerates the ACVP files from that
commit, checking each upstream file against a pinned SHA-256, and with
`--check` confirms that the files here match.
