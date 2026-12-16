#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p build ../output/pdf
for manuscript in sparse-counting rectangular-multiplication; do
    latexmk -pdf -outdir=build -interaction=nonstopmode -halt-on-error -file-line-error "$manuscript.tex"
    cp "build/$manuscript.pdf" "../output/pdf/$manuscript.pdf"
done
