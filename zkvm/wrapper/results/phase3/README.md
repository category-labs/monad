# Phase 3 accepted wrapper proofs

Two complete proofs of the accepted L2 fixture passed separate public-only
verification. See the [acceptance report](../../PHASE3_STATUS.md) for the
checked claims, measured costs and security scope.

- [acceptance.json](acceptance.json) records the root audit and acceptance.
- [prove-report.json](prove-report.json) records both prover calls, fresh
  commitments, preparation stages and retained scratch.
- [verify-and-test-0.json](verify-and-test-0.json) and
  [verify-1.json](verify-1.json) are separate-process verification receipts.
- [proof-byte-ledger.json](proof-byte-ledger.json) splits every submitted
  byte into PCS, outer proof, statement and framing.
- [public-package-size.json](public-package-size.json) separates reusable
  public package storage from submissions.
- [ledger.json](ledger.json) records the conditional 100-bit comparison
  profile; both verifier processes independently reproduced it.
- The `.time` files record elapsed process time, peak RSS and exit status.

[host-provenance.json](host-provenance.json), [wrapper.sha256](wrapper.sha256),
the two source manifests and their corresponding JSON records identify the
accepted build. Source-manifest paths are relative to sibling `monad` and
`hypercat` repositories. They describe the exact tested snapshot, including
preexisting Hypercat changes. They are not a hash of later documentation.

[report-files.sha256](report-files.sha256) authenticates the 19 exported
records against the captured remote manifest. The root audit compared each
hash and all 793 source files. The shell/Python scripts are exact execution
records tied to the private cache and source archives; ordinary usage is
documented in [WRAPPER.md](../../adapter/WRAPPER.md).

These repository records contain public build and measurement metadata.
The proof binaries, application statement, raw witness, inner proof and
private receipts remain on Peach. The public verifier package and submissions
are retained there for replay. No masking seed was recorded.

The prover report's `verified_in_separate_process: false` describes only
the prover invocation. The two subsequent verifier receipts establish
acceptance; it would be misleading to rewrite the original prover output.
