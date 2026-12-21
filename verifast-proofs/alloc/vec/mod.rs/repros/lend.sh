#!/bin/bash
# Check the temporary loan and its two consecutive uses in the same crate.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.lend
