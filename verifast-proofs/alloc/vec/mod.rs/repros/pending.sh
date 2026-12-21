#!/bin/bash
# Check the single-crate destructor clients and their cleanup paths.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.pending
