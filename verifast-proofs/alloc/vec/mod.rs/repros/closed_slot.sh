#!/bin/bash
# Convert a closed slot loan and verify both public methods and clients.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.closed_slot
