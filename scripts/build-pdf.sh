#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
id="${1:-}"
edition="${2:-current}"
if [[ ! "$id" =~ ^[A-Z0-9]+(-[A-Z0-9]+)*$ || ! "$edition" =~ ^(current|registered)$ || $# -gt 2 ]]; then
  echo "Usage: bash scripts/build-pdf.sh COURSE_ID [current|registered]" >&2
  exit 2
fi
src="$(python3 - "$root" "$id" "$edition" <<'PY'
import json, sys
from pathlib import Path
root, course, edition = sys.argv[1:]
root = Path(root)
row = json.loads((root / "registry/sources.json").read_text())["courses"].get(course)
if not row or not row.get(edition):
    sys.exit(f"Unknown course or edition: {course} {edition}")
p = (root / row[edition]).resolve()
if not p.is_relative_to(root / "lectures" / course) or not p.is_file():
    sys.exit(f"Invalid source: {p}")
print(p)
PY
)"
output="$root/build"
work="$output/$id-review"
mkdir -p "$output"
rm -rf "$work"
mkdir -p "$work"
rm -f "$output/$id.pdf"
cd "$(dirname "$src")"
name="$(basename "$src" .tex)"
for pass in 1 2 3; do
  platex -kanji=utf8 -interaction=nonstopmode -halt-on-error -file-line-error -recorder -output-directory="$work" "$name.tex" >"$work/pass-$pass.txt" 2>&1 || {
    tail -80 "$work/pass-$pass.txt" >&2; exit 1;
  }
done
if grep -Ei 'undefined references|undefined citations|Reference .* undefined|Citation .* undefined|Missing character:|Label\(s\) may have changed' "$work/$name.log"; then
  echo "Unresolved references or missing glyphs; inspect log" >&2
  exit 1
fi
if kpsewhich ptex-haranoaji.map >/dev/null && kpsewhich HaranoAjiMincho-Regular.otf >/dev/null && kpsewhich HaranoAjiGothic-Medium.otf >/dev/null; then
  fontmap=ptex-haranoaji.map
elif kpsewhich ptex-ipa.map >/dev/null && kpsewhich ipam.ttf >/dev/null && kpsewhich ipag.ttf >/dev/null; then
  fontmap=ptex-ipa.map
else
  echo "Japanese embedding fonts not found" >&2; exit 1
fi
dvipdfmx -f "$fontmap" -o "$work/$id.pdf" "$work/$name.dvi" >"$work/dvipdfmx.txt" 2>&1
pdffonts "$work/$id.pdf" | tee "$work/fonts.txt"
awk 'NR > 2 && NF >= 5 && $(NF-4) != "yes" {bad=1} END {exit bad}' "$work/fonts.txt"
pdfinfo "$work/$id.pdf" | tee "$work/pdfinfo.txt"
printf 'course=%s\nedition=%s\nsource=%s\ncommit=%s\n' "$id" "$edition" "${src#"$root"/}" "$(git -C "$root" rev-parse HEAD)" >"$work/build-info.txt"
git -C "$root" hash-object "$src" >>"$work/build-info.txt"
git -C "$root" hash-object "$work/$id.pdf" >>"$work/build-info.txt"
cp "$work/$id.pdf" "$output/$id.pdf"
echo "Candidate only: $output/$id.pdf"
