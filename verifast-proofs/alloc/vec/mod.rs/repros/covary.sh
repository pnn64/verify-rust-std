#!/bin/bash
# Shorten loans and verify repeated exchanges through the returned slot.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.covary
