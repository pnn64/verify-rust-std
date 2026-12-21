#!/bin/bash
# Supplemental proof of scoped access to the ordinary allocation.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.storage
