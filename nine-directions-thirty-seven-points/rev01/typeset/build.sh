#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")/.." && pwd)
mkdir -- "${1:?Supply a new output directory}"
out=$(cd "$1" && pwd)
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
bash "$src/typeset/main.sh" "$out/main"
cmp "$out/main/D37.tex" "$src/paper/D37.tex"
bash "$src/inherited/build.sh" "$out/parts"
python3 -B "$src/typeset/bind.py" "$out/main/D37.pdf" "$out/parts" "$out/D37_Rev01_Release_EN.pdf"
