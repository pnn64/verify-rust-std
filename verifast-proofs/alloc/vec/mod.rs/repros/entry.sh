#!/bin/bash
# Check the lifetime needed for one operation on an ordinary Vec loan.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.entry
