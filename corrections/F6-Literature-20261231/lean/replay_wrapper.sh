#!/bin/bash
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
: "${MATHLIB_ROOT:?Set absolute path of pinned built Mathlib checkout}"
python3 "$root/verify_pins.py" "$MATHLIB_ROOT"
cd "$root"
lean --version | grep -F "commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
export LEAN_PATH="$root:$MATHLIB_ROOT/.lake/build/lib/lean"
for p in "$MATHLIB_ROOT"/.lake/packages/*; do LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"; done
for f in Core Gain Loss Ranks Grid Clouds FilterRanks Binomial Pivot Partial Strict Weighted LogarithmicBound UniversalWeightedErasure; do
  echo "Building $f"
  lean -DwarningAsError=true -o "$f.olean" "$f.lean"
done
lean -DwarningAsError=true WrapperReadback.lean
