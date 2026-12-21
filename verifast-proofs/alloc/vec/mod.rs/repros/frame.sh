#!/bin/bash
# Keep the existing prefix outside the two Vec method calls.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.frame
