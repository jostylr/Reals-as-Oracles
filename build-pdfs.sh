#!/usr/bin/env bash
# Build the PDFs of the current papers and the book into pdfs/ (ignored by git).
# Needs latexmk, biber, and a TeX distribution. The "Release PDFs" workflow runs this too.
set -euo pipefail
cd "$(dirname "$0")"

# A source may be followed by =name to give its PDF a different name.
sources=(
  papers/dedekind-relations.tex
  papers/oracles_short.tex
  papers/probabilistic_oracles.tex
  papers/metric.tex
  papers/median_convex.tex
  papers/linear_structures.tex
  papers/spacetime.tex
  measure/measure.tex=taking-the-measure
  measure/solutions.tex=taking-the-measure-solutions
)

mkdir -p pdfs
for entry in "${sources[@]}"; do
  src="${entry%%=*}"
  name="$(basename "${src%.tex}")"
  if [ "$entry" != "$src" ]; then name="${entry#*=}"; fi
  echo "Building $src"
  if ! latexmk -cd -pdf -interaction=nonstopmode -halt-on-error "$src" > pdfs/build.log 2>&1; then
    tail -n 40 pdfs/build.log
    echo "Failed: $src" >&2
    exit 1
  fi
  cp "${src%.tex}.pdf" "pdfs/$name.pdf"
done
rm -f pdfs/build.log
ls -l pdfs
