# SLH-DSA test vectors

- `acvp_sha2_128s.json`: the SLH-DSA-SHA2-128s groups of the NIST ACVP
  signature verification vectors
  (`usnistgov/ACVP-Server`, `gen-val/json-files/SLH-DSA-sigVer-FIPS205/internalProjection.json`,
  at commit `c719d09ba78c58c8a2083f0967c23fafb2e088bc`, release v1.1.0.44),
  keeping the pure external-interface group and the internal-interface group
  and dropping the pre-hash group and the signing-only fields.
  `scripts/fetch-slh-dsa-acvp-vectors.py` regenerates the file from that
  commit, and with `--check` confirms that it matches. Public domain.
- `acvp_sha2_128s_siggen.json`: the two SLH-DSA-SHA2-128s tests of the NIST
  ACVP signature generation vectors
  (`gen-val/json-files/SLH-DSA-sigGen-FIPS205/internalProjection.json` at the
  same commit) that sign through the pure external interface with a 255-byte
  context, the longest allowed. Each is a valid signature, kept without its
  private key and signing randomness. The same script regenerates and checks
  the file. Public domain.
- `mip24_vectors.json`: the precompile vectors published with MIP-24
  (<https://mips.monad.xyz/assets/MIP-24/vectors.json>), in the go-ethereum
  precompile test layout, with the ACVP release added to the names of the
  two vectors taken from NIST ACVP. Those are tcIds 255 and 258 of the pure
  SLH-DSA-SHA2-128s group of
  `gen-val/json-files/SLH-DSA-sigVer-FIPS205/internalProjection.json` at
  release v1.1.0.40 (commit `d98cad66639bf9d0822129c4bcae7a169fcf9ca6`),
  which v1.1.0.41 to v1.1.0.43 leave unchanged. v1.1.0.44, from which
  `acvp_sha2_128s.json` is taken, regenerated that file, so its tcIds 255
  and 258 are different tests, and none of its pure-interface tests with a
  modified R has the empty context the precompile verifies with. CC0.
