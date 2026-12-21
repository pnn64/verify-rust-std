# Sourced by the Vec runner and the standalone diagnostics.
# Non-login shells launched through wsl.exe can miss the rustup proxies.
if ! command -v rustup >/dev/null || ! command -v rustc >/dev/null; then
    rust_bin=${CARGO_HOME:-$HOME/.cargo}/bin
    if [[ -x "$rust_bin/rustup" && -x "$rust_bin/rustc" ]]; then
        export PATH="$rust_bin:$PATH"
    else
        echo 'The Vec checks require rustup and its rustc proxy on PATH.' >&2
        exit 1
    fi
    unset rust_bin
fi
export VFVERSION=26.10 RUSTUP_TOOLCHAIN=nightly-2026-09-25
export VERIFAST_HOME="${VERIFAST_HOME:-${VFTOOLCHAINS:-$HOME/.verifast/toolchains}/verifast-$VFVERSION}"
