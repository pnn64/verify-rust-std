#!/bin/bash
# Attach an index to the value behind an existing Vec borrow.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.receiver
