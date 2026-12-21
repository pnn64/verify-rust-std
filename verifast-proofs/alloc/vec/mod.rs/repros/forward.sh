#!/bin/bash
# Check the full-lifetime reference and the ordinary caller in two crates.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.forward
