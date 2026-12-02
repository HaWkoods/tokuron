#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
id="${1:-}"
if [[ ! "$id" =~ ^[A-Z0-9]+$ || ! -f "$root/lectures/$id/main.tex" ]]; then
  echo "Usage: bash scripts/build-pdf.sh COURSE_ID" >&2
  exit 2
fi
mkdir -p "$root/build"
cd "$root/lectures/$id"
platex -kanji=utf8 -interaction=nonstopmode -halt-on-error main.tex
platex -kanji=utf8 -interaction=nonstopmode -halt-on-error main.tex
dvipdfmx -o "$root/build/$id.pdf" main.dvi
