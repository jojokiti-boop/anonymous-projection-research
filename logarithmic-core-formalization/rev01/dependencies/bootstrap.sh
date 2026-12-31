#!/usr/bin/env bash
# Optional preparation of external library files only. No project sources are sent.
set -eu
d=$(cd "$(dirname "$0")" && pwd)
mkdir mathlib-preparation
cd mathlib-preparation
curl -fSL --retry 2 https://codeload.github.com/leanprover-community/mathlib4/tar.gz/refs/tags/v4.24.0 -o mathlib.tar.gz
tar -xzf mathlib.tar.gz
cd mathlib4-4.24.0
cmp lake-manifest.json "$d/lake-manifest.json"
cmp lean-toolchain "$d/lean-toolchain"
cp "$d"/{getdeps.py,FetchLean.lean,fetch.sh} .
python3 getdeps.py
(cd .lake/packages/batteries && lake build Batteries.Data.String.Matcher)
export LEAN_PATH=.:.lake/packages/batteries/.lake/build/lib/lean
for a in Lean IO Hashing Requests; do lean -o "Cache/$a.olean" "Cache/$a.lean"; done
bash fetch.sh
for f in "$d"/more02*.sh; do bash "$f"; done
echo "$PWD"
