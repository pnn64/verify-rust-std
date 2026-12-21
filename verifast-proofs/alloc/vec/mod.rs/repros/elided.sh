#!/bin/bash
# Keep the original, elided signature in both public push proofs.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.elided
