#!/usr/bin/env bash
# Set MATHLIB to the directory containing the compiled mathlib release.
# Use the pinned Lean binary in PATH. This script does not download anything.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
M=$(cd "${MATHLIB:?Please set MATHLIB to a compiled Mathlib 4.24.0 tree}" && pwd)
lean --version | grep '797c613eb9b6d4ec95db23e3e00af9ac6657f24b'
test "$(sha256sum "$M/lake-manifest.json" | cut -d' ' -f1)" = 'd1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8'
sha256sum --quiet -c input-sources.sha256
echo 'PASS project input checksums and dependency manifest'
b=$(mktemp -d)
trap 'rm -rf "$b"' EXIT
cp sources/*.lean ./*.lean "$b/"
cd "$b"
export LEAN_PATH="$b:$M/.lake/build/lib/lean"
for p in "$M"/.lake/packages/*; do export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"; done
bash "$here/build-deps.sh"
bash "$here/check.sh"
