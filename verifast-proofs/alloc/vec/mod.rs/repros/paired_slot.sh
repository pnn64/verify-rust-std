#!/bin/bash
# Check the public and nested slot conversions without inferring a lifetime bound.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -m repros.paired_slot
