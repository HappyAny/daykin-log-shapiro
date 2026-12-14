#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -n "${TEXBIN:-}" ]]; then export PATH="$TEXBIN:$PATH"; fi
mkdir -p tmp/pdfs output/pdf
for pass in 1 2; do
  pdflatex -halt-on-error -interaction=nonstopmode -no-shell-escape -output-directory=tmp/pdfs paper.tex > "tmp/pdfs/latex-$pass.txt" || { tail -40 "tmp/pdfs/latex-$pass.txt"; exit 1; }
done
grep -E 'Overfull|Warning|Output written|Error|Document Class' tmp/pdfs/paper.log || true
cp tmp/pdfs/paper.pdf output/pdf/daykin-log-shapiro.pdf
if command -v pdftoppm >/dev/null; then
  pdftoppm -scale-to 1150 -png output/pdf/daykin-log-shapiro.pdf tmp/pdfs/paper
fi
