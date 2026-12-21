#!/bin/bash
# Verify the checked interface and both callers on a closed Vec loan.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.scoped_entry
