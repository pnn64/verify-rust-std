#!/bin/bash
# Check the public calls and a separate ordinary receiver proof.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.closed
