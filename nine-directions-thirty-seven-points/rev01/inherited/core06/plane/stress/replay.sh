#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -V
g++ --version | head -1
for key in stress next fano verify_endpoints
do
    case "$key" in
        stress|next) src=check_$key.py ;;
        *) src=$key.py ;;
    esac
    python3 -B "$src" > "$out/$key"
    python3 -B ../../../../controls/expected.py "$key" "$out/$key"
done
g++ -O3 -std=c++17 layers7.cpp -o "$out/layers7"
"$out/layers7" > "$out/counts"
python3 -B ../../../../controls/expected.py layers7 "$out/counts"
echo PASS
