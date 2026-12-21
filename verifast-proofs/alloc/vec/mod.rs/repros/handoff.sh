#!/bin/bash
# Verify that the exact caller gets its exclusive loan from push itself.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -m repros.handoff
