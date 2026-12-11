#!/usr/bin/env bash
# Isolated GCC 15.2 DMA compiler; root scheduler owns all build execution.
# Usage: bash monad_fixture_dma.sh fetch|prepare|forward-port|build WORK PINNED_MONAD [JOBS]
set -euo pipefail
umask 077
stage=${1:?fetch, prepare, forward-port, or build}
work=${2:?absolute toolchain work directory}
monad=${3:?clean Monad checkout at the accepted pin}
jobs=${4:-2}
[[ "$work" = /* && "$monad" = /* && "$jobs" =~ ^[1-9][0-9]*$ ]]
[[ $(git -C "$monad" rev-parse HEAD) == 3e01251d5df91144c1a8cd282bc3a53a44ed394a ]]
mkdir -p "$work/downloads" "$work/logs" "$work/src"
log="$work/logs/$stage-$(date -u +%Y%m%dT%H%M%SZ).log"
exec 3>&1 4>&2
exec > >(tee "$log") 2>&1
tee_pid=$!
finish() {
  status=$?
  set +x
  exec 1>&3 2>&4
  wait "$tee_pid" || true
  sha256sum "$log" > "$log.sha256"
  exit "$status"
}
trap finish EXIT
set -x
version=15.2.0
src="$work/src/gcc-$version"
xpack="$work/xpack-riscv-none-elf-gcc-$version-1"
prefix="$work/zisk-dma-gcc-$version"
build="$work/build-gcc-$version"
patches="$monad/zkvm/toolchain/zisk-dma-gcc"
tools=$(cd "$(dirname "$0")" && pwd)
gcc_sha512=89047a2e07bd9da265b507b516ed3635adb17491c7f4f67cf090f0bd5b3fc7f2ee6e4cc4008beef7ca884b6b71dffe2bb652b21f01a702e17b468cca2d10b2de
xpack_sha256=aaaa8060c914851a3e5ee1ba82cc3d6f80972f90638a05c6e823a37557a33758
case "$stage" in
  fetch)
    # GCC primary release sha512.sum; xPack maintainer package.json linux-x64.
    gcc_archive="$work/downloads/gcc-$version.tar.xz"
    xpack_archive="$work/downloads/xpack-riscv-none-elf-gcc-$version-1-linux-x64.tar.gz"
    if [[ ! -f "$gcc_archive" ]]; then
      curl --fail --location --retry 3 --output "$gcc_archive.partial" \
        "https://gcc.gnu.org/ftp/gcc/releases/gcc-$version/gcc-$version.tar.xz"
      mv "$gcc_archive.partial" "$gcc_archive"
    fi
    if [[ ! -f "$xpack_archive" ]]; then
      curl --fail --location --retry 3 --output "$xpack_archive.partial" \
        "https://github.com/xpack-dev-tools/riscv-none-elf-gcc-xpack/releases/download/v$version-1/xpack-riscv-none-elf-gcc-$version-1-linux-x64.tar.gz"
      mv "$xpack_archive.partial" "$xpack_archive"
    fi
    printf '%s  %s\n' "$gcc_sha512" "$gcc_archive" | sha512sum --check --strict
    printf '%s  %s\n' "$xpack_sha256" "$xpack_archive" | sha256sum --check --strict
    ;;
  prepare)
    [[ ! -e "$src" && ! -e "$xpack" ]]
    gcc_archive="$work/downloads/gcc-$version.tar.xz"
    xpack_archive="$work/downloads/xpack-riscv-none-elf-gcc-$version-1-linux-x64.tar.gz"
    printf '%s  %s\n' "$gcc_sha512" "$gcc_archive" | sha512sum --check --strict
    printf '%s  %s\n' "$xpack_sha256" "$xpack_archive" | sha256sum --check --strict
    tar -xf "$gcc_archive" -C "$work/src"
    tar -xf "$xpack_archive" -C "$work"
    # Preserve exact patch provenance. Use the strict forward-port because the
    # GCC14 patch's contexts do not all apply to pristine GCC15.
    sha256sum "$patches"/000{1,2,3}-* > "$work/patches.sha256"
    python3 "$tools/monad_fixture_forward_port.py" --gcc-source "$src" \
      --monad-source "$monad" --report-dir "$work/forward-port"
    grep -q riscv_zisk_expand_cpymem "$src/gcc/config/riscv/riscv-string.cc"
    sha256sum "$src/gcc/config/riscv/"{riscv.h,riscv.md,riscv.opt,riscv-protos.h,riscv-string.cc} > "$work/patched-sources.sha256"
    ;;
  forward-port)
    # Recover the failed original-patch attempt without deleting its evidence.
    # Only the five known source files are restored from the authenticated tar.
    [[ -d "$src" && -d "$xpack" && ! -e "$build" && ! -e "$work/forward-port" ]]
    backup="$work/failed-prepare-before-forwardport"
    [[ ! -e "$backup" ]]
    mkdir "$backup"
    for name in riscv.h riscv.md riscv.opt riscv-protos.h riscv-string.cc; do
      for suffix in '' .orig .rej; do
        file="$src/gcc/config/riscv/$name$suffix"
        [[ ! -e "$file" ]] || cp -a "$file" "$backup/"
      done
    done
    sha256sum "$backup"/* > "$backup/manifest.sha256"
    gcc_archive="$work/downloads/gcc-$version.tar.xz"
    printf '%s  %s\n' "$gcc_sha512" "$gcc_archive" | sha512sum --check --strict
    tar -xf "$gcc_archive" -C "$work/src" \
      "gcc-$version/gcc/config/riscv/"{riscv.h,riscv.md,riscv.opt,riscv-protos.h,riscv-string.cc}
    python3 "$tools/monad_fixture_forward_port.py" --gcc-source "$src" \
      --monad-source "$monad" --report-dir "$work/forward-port"
    sha256sum "$src/gcc/config/riscv/"{riscv.h,riscv.md,riscv.opt,riscv-protos.h,riscv-string.cc} > "$work/patched-sources.sha256"
    ;;
  build)
    [[ ! -e "$build" && ! -e "$prefix" ]]
    sha256sum --check --strict "$work/patched-sources.sha256"
    [[ $("$xpack/bin/riscv-none-elf-gcc" -dumpfullversion) == "$version" ]]
    export PATH="$xpack/bin:$PATH"
    export CC=${DMA_HOST_CC:-gcc-15}
    export CXX=${DMA_HOST_CXX:-g++-15}
    export CFLAGS='-O2 -g0'
    export CXXFLAGS='-O2 -g0'
    "$CC" --version
    "$CXX" --version
    mkdir "$build"
    cd "$build"
    "$src/configure" --target=riscv-none-elf --prefix="$prefix" \
      --with-as="$xpack/bin/riscv-none-elf-as" --with-ld="$xpack/bin/riscv-none-elf-ld" \
      --with-arch=rv64ima_zicsr --with-abi=lp64 --disable-multilib --disable-nls \
      --disable-shared --disable-threads --disable-libssp --disable-libquadmath \
      --disable-libgomp --disable-libatomic --disable-bootstrap \
      --enable-languages=c,c++ --without-headers --with-newlib
    make -j"$jobs" all-gcc
    make install-gcc
    # Match the pinned helper's RV64 library graft, without deleting any tree.
    multi=$("$xpack/bin/riscv-none-elf-gcc" -march=rv64ima -mabi=lp64 -print-multi-directory)
    mkdir -p "$prefix/riscv-none-elf/lib"
    ln -s "$xpack/riscv-none-elf/include" "$prefix/riscv-none-elf/include"
    ln -s "$xpack/riscv-none-elf/bin" "$prefix/riscv-none-elf/bin"
    for file in "$xpack/riscv-none-elf/lib/$multi"/*; do
      ln -s "$file" "$prefix/riscv-none-elf/lib/$(basename "$file")"
    done
    ln -s "$xpack/riscv-none-elf/lib/ldscripts" "$prefix/riscv-none-elf/lib/ldscripts"
    for tool in as ld ar ranlib nm objcopy objdump strip readelf; do
      [[ ! -e "$xpack/bin/riscv-none-elf-$tool" ]] || ln -s "$xpack/bin/riscv-none-elf-$tool" "$prefix/bin/"
    done
    srclib="$xpack/lib/gcc/riscv-none-elf/$version/$multi"
    [[ -f "$srclib/libgcc.a" ]]
    for file in "$srclib"/*; do
      ln -sf "$file" "$prefix/lib/gcc/riscv-none-elf/$version/$(basename "$file")"
    done
    for file in "$prefix"/bin/riscv-none-elf-*; do
      base=$(basename "$file")
      ln -s "$file" "$prefix/bin/riscv64-unknown-elf-${base#riscv-none-elf-}"
    done
    printf '%s\n' '#include <cstring>' 'extern void sink(void*);' \
      'void f(void*d,const void*s){std::memcpy(d,s,32);sink(d);}' > "$work/dma-probe.cpp"
    "$prefix/bin/riscv-none-elf-g++" -O2 -march=rv64ima_zicsr -mabi=lp64 -mcmodel=medany \
      -mzisk-dma -S -o "$work/dma-probe.s" "$work/dma-probe.cpp"
    grep -Eq 'csrs?[[:space:]]+.*0x813' "$work/dma-probe.s"
    "$prefix/bin/riscv-none-elf-g++" --version
    sha256sum "$prefix/bin/riscv-none-elf-gcc" "$prefix/bin/riscv-none-elf-g++" \
      "$prefix/libexec/gcc/riscv-none-elf/$version/cc1plus" "$work/dma-probe.s" > "$work/compiler.sha256"
    ;;
  *) echo "stage must be fetch, prepare, forward-port, or build" >&2; exit 2 ;;
esac
