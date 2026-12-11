#!/usr/bin/env bash
set -euo pipefail
root=$HOME/.cache/zisk-wrapper-canopy-prototype
cd "$root"
test -f completed
cp /tmp/run-canopy-prototype.sh run-prototype.sh
cp /tmp/canopy-prototype-source.tar.gz source-overlay.tar.gz
{
    date -u --iso-8601=seconds
    uname -a
    "$HOME/.cargo/bin/rustc" +1.94.1 -Vv
    lscpu
} > host.txt
find src/hypercat/hypercat/src src/hypercat/hypercat/native -type f -print0 |
    sort -z | xargs -0 sha256sum > backend-files.sha256
sha256sum src/hypercat/Cargo.lock src/hypercat/hypercat/Cargo.toml \
    src/hypercat/hypercat/build.rs >> backend-files.sha256
sha256sum smoke/proof.bin h6/proof.bin h4/proof.bin h3/proof.bin h2/proof.bin \
    source-overlay.tar.gz > artifact-files.sha256
tar -czf /tmp/canopy-prototype-results.tar.gz smoke h6 h4 h3 h2 \
    smoke.log h6.log h4.log h3.log h2.log build.log test.log \
    binary.sha256 source.sha256 backend-files.sha256 artifact-files.sha256 \
    source-overlay.tar.gz host.txt run-prototype.sh completed
sha256sum /tmp/canopy-prototype-results.tar.gz
