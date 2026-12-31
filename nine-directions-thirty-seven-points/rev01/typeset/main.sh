#!/usr/bin/env bash
# Run from the extracted root. Writes to a new output directory.
set -euo pipefail
src=$(cd "$(dirname "$0")/.." && pwd)
out=$1
mkdir -p "$out"
python3 -B "$src"/typeset/print.py "$out"
cd "$out"
if [ "${LOCAL_TEX_FORMAT:-0}" = 1 ]; then
  export TEXMF="{.,$PWD,/usr/share/texmf,/usr/share/texlive/texmf-dist}"
  echo 'english hyphen.tex' >language.dat
  pdftex -ini -etex -jobname=pdflatex -progname=pdflatex -interaction=nonstopmode -halt-on-error pdflatex.ini >create.log
  for f in lm-ts1 lm-ec lm-math lm-rm cm symbols; do cat "$(kpsewhich "$f.map")"; done >pdftex.map
  export TEXFORMATS=$PWD: TEXFONTMAPS=$PWD:
fi
if [ -n "${FMTDIR:-}" ]; then export TEXMF="{.,$PWD,$FMTDIR,/usr/share/texmf,/usr/share/texlive/texmf-dist}" TEXFORMATS=$FMTDIR: TEXFONTMAPS=$FMTDIR:; fi
for n in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error D37.tex >tex-console.log
done
pdfinfo D37.pdf | grep -E 'Pages:|Page size:'
if grep -Ei 'Overfull|Underfull|warning (\(|:)|Warning:|^!' D37.log; then exit 1; fi
