#!/bin/bash
# Check externally funded push, replacement and pop on one ordinary loan.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.prepaid
