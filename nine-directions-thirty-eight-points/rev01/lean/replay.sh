#!/bin/sh
set -eu
cd "$(dirname "$0")"
L=${LEAN:-lean}
"$L" --version
"$L" Boundary.lean
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
sed 's/disc 38 11 24 < 0/0 < disc 38 11 24/' Boundary.lean > "$tmpdir/Test.lean"
if (cd "$tmpdir" && "$L" Test.lean > rejection 2>&1); then exit 1; fi
grep -i 'error' "$tmpdir/rejection" | head -1
grep -i -E 'false|decide' "$tmpdir/rejection" | head -2
grep -q -i 'decide' "$tmpdir/rejection"
echo "PASS incorrect sign rejected"
sed 's/40+4\*p ≤ 8\*q/41+4*p ≤ 8*q/' Boundary.lean > "$tmpdir/Test.lean"
if (cd "$tmpdir" && "$L" Test.lean > rejection 2>&1); then exit 1; fi
grep -i 'error' "$tmpdir/rejection" | head -1
grep -q -i 'omega' "$tmpdir/rejection"
echo "PASS excessive cost bound rejected"
