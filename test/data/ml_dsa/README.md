# ML-DSA test vectors

- `acvp_ml_dsa_65.json`: the ML-DSA-65 group of the NIST ACVP signature
  verification vectors that uses the pure external interface
  (`usnistgov/ACVP-Server`, `gen-val/json-files/ML-DSA-sigVer-FIPS204/internalProjection.json`,
  at commit `c719d09ba78c58c8a2083f0967c23fafb2e088bc`, release v1.1.0.44).
  It keeps neither the pre-hash group nor the internal-interface groups, nor
  the private keys. `scripts/fetch-ml-dsa-acvp-vectors.py` regenerates the
  file from that commit, and with `--check` confirms that it matches. Public
  domain.
