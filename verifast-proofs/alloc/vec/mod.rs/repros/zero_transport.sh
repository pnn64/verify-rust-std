#!/bin/bash
# Test ownership conversion at zero stride and both target calls.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.zero_transport
