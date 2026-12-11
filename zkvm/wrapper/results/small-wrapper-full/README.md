# Repaired wrapper full-run package

This directory prepares the experimental `small-wrapper-v2` profile:
`monad-zisk-small-wrapper-indexed-v2-uniform30`. No full-size execution result
is present until `summary.json` is produced by the runner. The conditional
security ledger is packaged explicitly; the runner rejects an assertion that
this profile has a legacy security certificate.

`python snapshot.py` captures the complete Hypercat build source, its BLST path
dependency, all four Rust workspace members, the adapter, both Cargo locks,
accepted Phase 1 metadata, and the conditional model. It includes untracked
source files and hashes the dirty working trees. It checks that no captured
file changed during archiving. This snapshot does not depend on an older source
overlay. Capture only after the source owners confirm their edits are complete.

Run `python package.py` after capture to produce `incoming.tar.gz` and its
SHA-256 record. On the execution host, check that digest and extract the archive
inside `~/.cache/zisk-wrapper-small-v2/`; it creates the `incoming/` directory.
Run `bash incoming/run-full.sh` from that cache. Set `SMALL_WRAPPER_ROOT`,
`SMALL_WRAPPER_PHASE1`, `SMALL_WRAPPER_CPU`, `SMALL_WRAPPER_TOOLCHAIN`, or
`SMALL_WRAPPER_CARGO_HOME` when the host differs from the existing Peach cache.
The default toolchain is Rust 1.94.1 and the default CPU is 0.

The runner holds both existing shared locks through all Cargo commands, proving
and verification. It executes these stages sequentially. It checks the accepted
raw-witness, generator, original verification, leaf-flag and R1CS receipts before
proving. The wrapper generates two independent proofs. Separate processes verify
both compact submissions and both full reference submissions using directories
that contain only public material. Rejection checks mutate the statement,
program key, proof and registration, and check truncation/trailing bytes.

`check_run.py` checks the actual registration, nonce count and conditional
ledger, verifies emitted sizes against the public files, and requires both
compact submissions to satisfy the exact 118,760-byte complete-submission bound
and to be strictly below 128 KiB. Full reference proofs are not subject to the
compact bound. It writes the observed size
margins before failing if the target is missed. These tests demonstrate execution
and verifier agreement; they do not replace the privacy or soundness argument.

After a completed run, execute `python3 incoming/export_reports.py "$PWD"`.
It exports the four public proof samples, source/binary/input receipts, test
logs, timing reports and conditional ledger. It never packages the raw witness.
The public circuit remains in the accepted Phase 1 cache and is identified by
its pinned SHA-256 digest.
