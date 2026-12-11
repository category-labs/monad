#!/usr/bin/env bash
# Source after zisk_sources.sh; no installation, build, or proof is started.
ZISK_REBUILD_WORK="${ZISK_REBUILD_WORK:-/root/zisk-wrapper-rebuild-2026-12-03}"
export ZISK_REBUILD_WORK
export ZISK_REPO_DIR="$ZISK_REBUILD_WORK/upstream/zisk"
export PROOFMAN_DIR="$ZISK_REBUILD_WORK/upstream/pil2-proofman"
export ZISK_HOME="$ZISK_REBUILD_WORK/upstream/zisk-bundle"
export ZISK_CACHE_DIR="$ZISK_REBUILD_WORK/program-cache"
export PIL2C_EXEC="$ZISK_REBUILD_WORK/upstream/pil2-compiler/src/pil.js"
export CIRCOM_HELPERS_DIR="$PROOFMAN_DIR/setup/circom"
export FINAL_SNARK_CIRCOM_HELPERS_DIR="$PROOFMAN_DIR/setup/final_snark_circom"
export CIRCUITS_GL_PATH="$PROOFMAN_DIR/setup/stark-recurser/stark2circom/circom_verifier/circuits.gl"
export CIRCUITS_BN128_PATH="$PROOFMAN_DIR/setup/stark-recurser/stark2circom/circom_verifier/circuits.bn128"
export RECURSER_CIRCUITS_PATH="$PROOFMAN_DIR/setup/stark-recurser/stark2circom/circom_verifier/helper_circuits"
export RECURSER_CIRCUITS_COMPRESSED_FINAL_PATH="$RECURSER_CIRCUITS_PATH"
export RECURSER_PIL_PATH="$PROOFMAN_DIR/setup/stark-recurser/plonk2pil/pil"
export STD_PIL_PATH="$PROOFMAN_DIR/pil2-components/lib/std/pil"
export GOLDILOCKS_SRC_DIR="$PROOFMAN_DIR/pil2-stark/src/goldilocks/src"
# Non-login WSL commands do not necessarily inherit rustup's bin directory.
# Read HOME without changing it; keep the existing host toolchain selection.
if [ -d "${HOME}/.cargo/bin" ]; then
    case ":$PATH:" in
        *":${HOME}/.cargo/bin:"*) ;;
        *) PATH="${HOME}/.cargo/bin:$PATH" ;;
    esac
fi
case ":$PATH:" in
    *":$ZISK_HOME/bin:"*) ;;
    *) PATH="$ZISK_HOME/bin:$PATH" ;;
esac
export PATH
# Deliberately do not replace rustup's active host toolchain. Guest compiler:
export ZISK_GUEST_TOOLCHAIN="$ZISK_REBUILD_WORK/upstream/guest-toolchain"
