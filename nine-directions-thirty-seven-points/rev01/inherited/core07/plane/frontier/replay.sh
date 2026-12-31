#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for pair in plane:base/check_plane.py enumeration:enumerate36.py support:support36.py audit:audit36.py
do
    key=${pair%:*}
    python3 -B "${pair#*:}" > "$tmp/$key"
    python3 -B ../../../../controls/expected.py "$key" "$tmp/$key"
    tail -1 "$tmp/$key"
done
echo 'PASS full planar replay'
