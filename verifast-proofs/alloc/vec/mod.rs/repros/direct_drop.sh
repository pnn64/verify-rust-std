#!/bin/bash
# Check the direct stack client and both repeated calls in two crates.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.direct_drop
