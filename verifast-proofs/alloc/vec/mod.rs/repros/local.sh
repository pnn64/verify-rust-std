#!/bin/bash
# Check forwarding, replacement and recovery together in one crate.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.local
