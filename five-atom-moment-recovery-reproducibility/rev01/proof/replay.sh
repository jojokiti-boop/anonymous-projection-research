#!/usr/bin/env bash
set -euo pipefail
: "${MATHLIB_ROOT:?set absolute pinned Mathlib v4.24.0 with imports built}"
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c OriginalSelectedPins.sha256
cmp mathlib-lake-manifest.json "$MATHLIB_ROOT/lake-manifest.json"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -- *.lean modules.txt build.py lean-toolchain "$work"
cd "$work"
export LEAN_PATH="$work:$MATHLIB_ROOT/.lake/build/lib/lean"
for p in "$MATHLIB_ROOT"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"
done
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lean --version
lean --version | grep -q "version 4.24.0,"
lean --version | grep -q "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
python3 -B build.py
lean --run RecheckScoped.lean
lean -DwarningAsError=true ClaimCheck.lean
lean -DwarningAsError=true AggregateAxioms.lean
