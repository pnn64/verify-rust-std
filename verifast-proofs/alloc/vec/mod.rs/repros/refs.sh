#!/bin/bash
# Test by-value shortening of a vector of mutable references.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.refs
