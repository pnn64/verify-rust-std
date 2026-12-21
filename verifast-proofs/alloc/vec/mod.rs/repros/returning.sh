#!/bin/bash
# Check the adapter, then the caller in another pass over the same Rust.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.returning
