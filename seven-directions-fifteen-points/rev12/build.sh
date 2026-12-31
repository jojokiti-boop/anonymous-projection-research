#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=$(printf '%s:' "${PACKAGES:-.lake/packages}"/*/.lake/build/lib/lean)
lean --version
lean New.lean
if lean Negative.lean > negative.log 2>&1; then exit 1; fi
test "$(grep -c 'error:' negative.log)" = 3
for line in 9 19 21; do grep -q "^Negative.lean:$line:.*error:" negative.log; done
echo 'Three negative controls rejected'
