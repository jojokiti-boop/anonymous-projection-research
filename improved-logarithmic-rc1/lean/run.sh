#!/bin/bash
# Set MATHLIB_ROOT to an absolute directory containing the built Mathlib.
set -euo pipefail
: "${MATHLIB_ROOT:?built Mathlib directory required}"
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -- *.lean lean-toolchain "$work"
cd "$work"
export LEAN_PATH="$work:$MATHLIB_ROOT/.lake/build/lib/lean"
for p in "$MATHLIB_ROOT"/.lake/packages/*;do
  export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"
done
lean --version
lean --version | grep -q "version 4.24.0,"
for f in Core Gain Loss Ranks Grid Clouds FilterRanks Binomial Pivot Partial Strict Weighted LogarithmicBound;do
  echo "Building $f"
  lean -DwarningAsError=true -o "$f.olean" "$f.lean"
done
lean Scope.lean
lean -DwarningAsError=true Statement.lean
lean --run Recheck.lean
