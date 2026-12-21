#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if ! git diff --quiet -- . || ! git diff --cached --quiet -- .; then
    echo 'Commit or stash the current Vec proof changes first.' >&2
    exit 1
fi
for module in raw_vec vec; do
    src="../../../../library/alloc/src/$module/mod.rs"
    git merge-file --diff3 "verified/$module/mod.rs" "original/$module/mod.rs" "$src"
    cp "$src" "original/$module/mod.rs"
done
