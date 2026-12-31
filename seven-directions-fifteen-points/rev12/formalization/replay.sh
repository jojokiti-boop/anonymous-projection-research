#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
M="${MATHLIB_ROOT:?Set to exact pinned Mathlib directory with built dependencies}"
M="$(cd "$M" && pwd)"
test "$(git -C "$M" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
python3 - "$M" <<'PY'
import sys,json,pathlib,subprocess
m=pathlib.Path(sys.argv[1])
lock=json.load(open('provenance/mathlib-lake-manifest.json'))
assert json.load(open(m/'lake-manifest.json'))==lock
for x in lock['packages']:
 assert subprocess.check_output(['git','-C',str(m/lock['packagesDir']/x['name']),'rev-parse','HEAD'],text=True).strip()==x['rev']
PY
lean --version | grep -F '797c613e'
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp src/*.lean negative_controls/*.lean "$work"
cd "$work"
export LEAN_PATH="$work:$M/.lake/build/lib/lean"
for p in "$M"/.lake/packages/*;do export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean";done
for f in FanoPoints FanoRow0 FanoRow1 FanoRow2 FanoRow3 FanoRow4 FanoRow5 FanoRow6 FanoOrder Fano Arbitrary Challenge Bridge FanoNodup FanoOrdinaryPadding;do
 echo "Build $f"; lean -DwarningAsError=true -o "$f.olean" "$f.lean"
done
lean -DwarningAsError=true FinalAudit.lean
for f in BadCard BadPair BadPadding;do
 if lean -DwarningAsError=true "$f.lean"; then echo "Unexpected acceptance $f"; exit 1; else echo "PASS: rejected $f"; fi
done
