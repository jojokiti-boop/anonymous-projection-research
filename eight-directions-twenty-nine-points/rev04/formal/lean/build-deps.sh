#!/usr/bin/env bash
set -euo pipefail
for m in FanoPoints FanoRow{0..6} FanoOrder Fano Arbitrary FanoNodup FanoOrdinaryPadding Triangle Transfer Doubling Link Cancel Graded Jets Final Fixed26 Review28;do
  echo "checking $m"
  lean -j2 -o "$m.olean" "$m.lean" > "$m.log" || { cat "$m.log";exit 1; }
  cat "$m.log"
  if grep -q sorryAx "$m.log";then exit 1;fi
done
