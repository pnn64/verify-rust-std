#!/bin/bash
# Check the same exclusive slot loan in the public prototype and four safe callers.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.tracked
