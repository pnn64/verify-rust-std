#!/bin/bash
# Check both public methods and return the ordinary loan in a single pass.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -m repros.scoped_slot
