#!/usr/bin/env bash
# Build Parts II to VII in one new staging directory. Source trees are read-only.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=${1:?Supply a new output directory}
mkdir -- "$out"
cp "$src"/core06/plane/{plane.tex,edge/edge.tex,stress/stress.tex,stress/next.tex} "$src"/core07/plane/frontier/{plane07.tex,density.tex} "$src"/core07/print/Supplement.tex "$out/"
cd "$out"
if [ "${LOCAL_TEX_FORMAT:-0}" = 1 ]; then
  export TEXMF="{.,$PWD,/usr/share/texmf,/usr/share/texlive/texmf-dist}"
  echo 'english hyphen.tex' >language.dat
  pdftex -no-shell-escape -ini -etex -jobname=pdflatex -progname=pdflatex -interaction=nonstopmode -halt-on-error pdflatex.ini >create.log || { tail -20 create.log; exit 1; }
  for f in lm-ts1 lm-ec lm-math lm-rm cm symbols; do cat "$(kpsewhich "$f.map")"; done >pdftex.map
  export TEXFORMATS=$PWD: TEXFONTMAPS=$PWD:
fi
pdflatex --version | head -n 2
for b in plane edge stress next plane07 Supplement; do
  for run in 1 2; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$b.tex" >"$b-console.txt" || { tail -20 "$b-console.txt"; exit 1; }
  done
  grep -E 'Output written|Warning:|Overfull|Missing character' "$b.log" || true
done
python3 -B - <<'PY'
import fitz
print('Page count via PyMuPDF',fitz.VersionBind)
n=0
for b,want in zip('plane edge stress next plane07 Supplement'.split(),[16,8,14,14,16,14]):
    with fitz.open(b+'.pdf') as doc:
        if len(doc)!=want:raise ValueError((b,len(doc),want))
        n+=len(doc)
print('PASS',n,'pages in the six appendices')
PY

