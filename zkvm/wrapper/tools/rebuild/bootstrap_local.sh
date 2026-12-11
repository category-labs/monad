#!/usr/bin/env bash
# Local WSL prerequisites and isolated pinned Monad checkout. No remote execution.
set -euo pipefail
umask 077
export PATH="$HOME/.cargo/bin:$PATH"
stage=${1:?inventory, dependencies, proofman-dependencies, node, guest-toolchain, or checkout}
work=${2:-/root/zisk-wrapper-rebuild-2026-12-03}
preserve=${3:-/mnt/c/Users/peter/Documents/zisk-wrapper-private/rebuild-2026-12-03}
host_monad=${4:-/mnt/c/Users/peter/repo/monad}
revision=3e01251d5df91144c1a8cd282bc3a53a44ed394a
mkdir -p "$work/logs" "$preserve/bootstrap" "$work/src"
log="$preserve/bootstrap/${stage}-$(date -u +%Y%m%dT%H%M%SZ).log"
exec 3>&1 4>&2
exec > >(tee "$log") 2>&1
logger_pid=$!
finish() {
    status=$?
    set +x
    exec 1>&3 2>&4
    wait "$logger_pid"
    sha256sum "$log" > "$log.sha256"
    exit "$status"
}
trap finish EXIT
set -x
case "$stage" in
  inventory)
    uname -a
    free -b
    df -B1 / "$preserve"
    lscpu
    rustup toolchain list
    gcc-15 --version
    cmake --version
    dpkg-query -W
    ;;
  dependencies)
    apt-get update
    DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
      ca-certificates curl git rsync xz-utils zstd unzip pkg-config time \
      ripgrep build-essential ninja-build cmake bison flex texinfo \
      libboost1.83-dev libboost-context1.83-dev libboost-filesystem1.83-dev \
      libboost-json1.83-dev libboost-stacktrace1.83-dev libboost-test1.83-dev \
      libarchive-dev libbenchmark-dev libbrotli-dev libcap-dev libcgroup-dev \
      libclang-19-dev libcli11-dev libcrypto++-dev libgmock-dev libgmp-dev \
      libgtest-dev libtbb-dev liburing-dev libzstd-dev libssl-dev libmpfr-dev \
      libmpc-dev libopenmpi-dev openmpi-bin nlohmann-json3-dev nasm libsodium-dev libomp-dev \
      protobuf-compiler
    dpkg-query -W > "$preserve/bootstrap/packages-installed.tsv"
    ;;
  proofman-dependencies)
    # Native README requirements and pilout/build.rs's prost/protoc dependency.
    # The base dependency stage already installed GMP, MPI and build tools.
    DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
      nlohmann-json3-dev nasm libsodium-dev libomp-dev protobuf-compiler
    dpkg-query -W > "$log.packages.tsv"
    sha256sum "$log.packages.tsv" > "$log.packages.tsv.sha256"
    ;;
  node)
    DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends nodejs npm
    /usr/bin/node --version
    /usr/bin/npm --version
    dpkg-query -W > "$preserve/bootstrap/packages-installed.tsv"
    ;;
  guest-toolchain)
    alias=zisk-wrapper-4.0.0
    directory="$work/upstream/guest-toolchain"
    if ! rustup toolchain list | grep -q "^$alias "; then
      rustup toolchain link "$alias" "$directory"
    fi
    [[ $(realpath "$(rustup which --toolchain "$alias" rustc)") == "$directory/bin/rustc" ]]
    rustc +"$alias" -Vv
    ;;
  checkout)
    destination="$work/src/monad"
    if [[ ! -e "$destination" ]]; then
      git clone --no-hardlinks --no-checkout "$host_monad" "$destination"
      git -C "$destination" checkout --detach "$revision"
    fi
    [[ $(git -C "$destination" rev-parse HEAD) == "$revision" ]]
    [[ -z $(git -C "$destination" status --porcelain --untracked-files=no) ]]
    # The omitted modules contain external test corpora/specifications and are
    # not build inputs to the corpus generator or guest. All build modules and
    # their nested dependencies are initialized at the recorded Git revisions.
    git -C "$destination" submodule update --init --recursive --depth 1 -- \
      third_party/BLAKE3 third_party/asmjit third_party/blst \
      third_party/c-kzg-4844 third_party/concurrentqueue third_party/cthash \
      third_party/ethash third_party/evmc third_party/fiber third_party/immer \
      third_party/intx third_party/komihash third_party/magic_enum \
      third_party/nanobench third_party/nlohmann_json third_party/quill \
      third_party/silkpre third_party/unordered_dense third_party/zkevm-standards
    git -C "$destination" submodule status --recursive > "$preserve/bootstrap/monad-submodules.txt"
    git -C "$destination" status --porcelain > "$preserve/bootstrap/monad-status.txt"
    ;;
  *) exit 2 ;;
esac
