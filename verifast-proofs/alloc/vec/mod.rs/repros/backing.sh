#!/bin/bash
# Check token-free storage cases and locally supplied support.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.backing
