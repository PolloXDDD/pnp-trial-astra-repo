#!/bin/bash
set -eu
cd /workspace/work/tex
name="$1"
shift
mkdir -p "../review/$name"
cat "$@" > "$name.tex"
for i in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -file-line-error "$name.tex" > "../review/$name/log$i.txt" || { tail -n 38 "../review/$name/log$i.txt"; exit 1; }
done
grep -nE 'Overfull|Underfull|Warning:|Output written' "$name.log" || true
pdfinfo "$name.pdf" | grep 'Pages\|Page size\|File size'
pdftotext -layout "$name.pdf" "../review/$name/pages.txt"
pdftoppm -scale-to 870 -png "$name.pdf" "../review/$name/p"
