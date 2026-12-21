#!/bin/bash
# Recover the complete Vec contracts from the public one-slot proofs.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.partition
