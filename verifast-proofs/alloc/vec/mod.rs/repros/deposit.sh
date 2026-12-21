#!/bin/bash
# Verify repayment through ordinary and tracked slot loans.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u -m repros.deposit
