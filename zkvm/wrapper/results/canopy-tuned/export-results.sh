#!/usr/bin/env bash
set -euo pipefail
root=$HOME/.cache/zisk-wrapper-canopy-tuned
cd "$root"
test -f completed
cp /tmp/canopy-tuned-run.sh run-tune.sh
cp /tmp/canopy-tuned-proofs.sh run-proofs.sh
cp /tmp/canopy-tuned-source.tar.gz source-overlay.tar.gz
{
    date -u --iso-8601=seconds
    uname -a
    "$HOME/.cargo/bin/rustc" +1.94.1 -Vv
    lscpu
} > host.txt
find src/hypercat/hypercat/src src/hypercat/hypercat/native -type f -print0 |
    sort -z | xargs -0 sha256sum > backend-files.sha256
sha256sum src/hypercat/Cargo.lock src/hypercat/hypercat/Cargo.toml src/hypercat/hypercat/build.rs >> backend-files.sha256
sha256sum best/proof.bin all-trees/proof.bin columns/proof.bin columns-all-trees/proof.bin arity-8/proof.bin arity-16/proof.bin source-overlay.tar.gz > artifact-files.sha256
tar -czf /tmp/canopy-tuned-results.tar.gz best all-trees columns columns-all-trees arity-8 arity-16 \
    best.log all-trees.log columns.log columns-all-trees.log arity-8.log arity-16.log build.log test.log sweep.json sweep.log selected.json \
    best.config.json all-trees.config.json columns.config.json columns-all-trees.config.json arity-8.config.json arity-16.config.json \
    binary.sha256 source.sha256 backend-files.sha256 artifact-files.sha256 \
    source-overlay.tar.gz host.txt run-tune.sh run-proofs.sh completed
sha256sum /tmp/canopy-tuned-results.tar.gz
