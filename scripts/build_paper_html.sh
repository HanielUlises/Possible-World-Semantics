#!/usr/bin/env bash
# Build the web version of the paper into OUT (default: build/paper).
# OUT receives index.html, its stylesheets and figures, and paper.pdf,
# a copy of the committed paper/main.pdf.
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
out="$(mkdir -p "${1:-$root/build/paper}" && cd "${1:-$root/build/paper}" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

cp "$root"/paper/main.tex "$root"/paper/references.bib "$root"/paper/main.bbl "$work"/
cd "$work"
make4ht -u -f html5+common_domfilters main.tex "mathjax,fn-in" > make4ht.log 2>&1 \
  || { tail -40 make4ht.log; exit 1; }
python3 "$root/scripts/paper_html.py" main.tex main.html

rm -f "$out"/*
cp index.html main.css ./*.svg "$out"/
cp "$root/paper/web.css" "$out"/
cp "$root/paper/main.pdf" "$out/paper.pdf"
echo "web version of the paper written to $out"
