#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
proofs=$(cd ../../.. && pwd)
# A Windows checkout may have CRLF wrappers. Keep the checkout untouched.
if grep -q $'\r' "$proofs/setup-verifast-home"; then
    wrappers=$(mktemp -d)
    trap 'rm -f "$wrappers"/{verifast,refinement-checker,setup-verifast-home}; rmdir "$wrappers"' EXIT
    for tool in verifast refinement-checker setup-verifast-home; do
        sed 's/\r$//' "$proofs/$tool" > "$wrappers/$tool"
        chmod +x "$wrappers/$tool"
    done
    proofs=$wrappers
fi
export PATH="$proofs:$PATH"
. ./toolchain.sh
# setup-verifast-home uses optional unset variables.
set +u
. "$proofs/setup-verifast-home"
set +x
set -u
python3 -B -u check.py
