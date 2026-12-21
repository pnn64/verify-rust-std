#!/bin/bash
# Check the same one-slot contract at both the public and exact callers.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -m repros.segment
