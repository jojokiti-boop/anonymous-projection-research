#!/usr/bin/env bash
set -euo pipefail
for m in Radix29 Gate29 Review29 Positive; do
  echo "checking $m"
  lean -j2 -o "$m.olean" "$m.lean" > "$m.log" || { cat "$m.log"; exit 1; }
  cat "$m.log"
  if grep -q 'sorryAx' "$m.log"; then exit 1; fi
done
for m in BadUnconditional BadPrefix BadThirty BadRadix; do
  echo "rejection expected for $m"
  if lean -j2 "$m.lean" > "$m.log" 2>&1; then
    echo "Unexpected acceptance of $m"; exit 1
  fi
  cat "$m.log"
  grep -iq 'type mismatch' "$m.log"
done
echo "PASS with explicit ReducedTest premise and all four intentional rejections"
