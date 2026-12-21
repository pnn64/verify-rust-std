#!/bin/bash
# Keep the allocation lifetime on the returned loan until the caller uses it.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.deferred
