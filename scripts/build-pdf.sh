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
# LIN2 and GRP: embed Japanese fonts without altering the verified TeX sources.
# Harano Aji is provided by TeX Live; IPA is an alternative on Ubuntu.
if [[ "$id" == LIN2 || "$id" == GRP ]]; then
  if kpsewhich ptex-haranoaji.map >/dev/null && kpsewhich HaranoAjiMincho-Regular.otf >/dev/null && kpsewhich HaranoAjiGothic-Medium.otf >/dev/null; then
    fontmap=ptex-haranoaji.map
  elif kpsewhich ptex-ipa.map >/dev/null && kpsewhich ipam.ttf >/dev/null && kpsewhich ipag.ttf >/dev/null; then
    fontmap=ptex-ipa.map
  else
    echo "$id: Japanese embedding fonts not found (Harano Aji or IPA)." >&2
    exit 1
  fi
  dvipdfmx -f "$fontmap" -o "$root/build/$id.pdf" main.dvi
  if command -v pdffonts >/dev/null; then
    pdffonts "$root/build/$id.pdf" | tee "$root/build/$id.fonts.txt"
    awk 'NR > 2 && NF >= 5 && $(NF-4) != "yes" {bad=1} END {exit bad}' "$root/build/$id.fonts.txt" || {
      echo "$id: PDF contains unembedded fonts." >&2
      exit 1
    }
  fi
else
  dvipdfmx -o "$root/build/$id.pdf" main.dvi
fi
