# 特論

大学の数学講義を想定した講義レジュメ集。

## 目的

- 一つの数学理論を全15回の講義に分けて解説する。
- 講義そのものの逐語録や教科書ではなく、講義レジュメを制作する。
- 一つの講義シリーズは、集中的に2〜3日を費やせば通読できる程度の分量とする。
- 原論（genron）とは独立したプロジェクトとし、講義順に理論を学習できるようにする。
- 公開閲覧サイトとその原稿・制作規約は本リポジトリ tokuron で管理する。

## 暫定制作方針

- シリーズごとに前提知識、到達目標、全15回の目次を定める。
- 定義、命題、定理、証明、例を中心とし、数学的な厳密性と簡潔さを両立させる。
- 理論の導入動機と主要な帰結を示し、既知とする結果と証明する結果を区別する。
- 参考文献を明示する。
- 分量の参考値は全15回でA4換算30〜60頁程度とする。ただし固定の制約ではなく、内容と通読時間に応じて調整する。
- 原稿はpLaTeXとし、1科目の全15回を一冊のPDFにまとめる。30回の合冊は行わず、長い理論は独立した15回の科目に分割する。

## 必須制作規約

[制作規約（AGENTS.md）](AGENTS.md) に従う。開講学期より前の科目と当該講義内の既出事項のみを利用し、先行レジュメの知識を最大限に活用する。同一学期の別科目および後続科目の知識は既知としない。

[学部カリキュラム](CURRICULUM.md)

## 公開サイト

カリキュラムから科目ごとのPDFを直接閲覧する方式とする。閲覧サイトの原稿は `docs/index.html`、公開PDFは `docs/pdf/` に置く。GitHub Pages の公開元は main ブランチの /docs を想定する。

## 原稿のビルド

各科目の `lectures/COURSE_ID/main.tex` を共通プリアンブルと各回の原稿から構成する。`bash scripts/build-pdf.sh CAL1` で pLaTeX → dvipdfmx により `build/CAL1.pdf` を生成する。完成前のPDFは執筆中と明示する。

## 公開レジュメ

- [微分積分学Ⅰ（全15回、A4・25ページ）](docs/pdf/CAL1.pdf) — [pLaTeX正本](lectures/CAL1/main.tex)
- [線形代数学Ⅰ（全15回、A4・23ページ）](docs/pdf/LIN1.pdf) — [pLaTeX正本](lectures/LIN1/main.tex)
- [集合と論理（全15回、A4・20ページ）](docs/pdf/SET.pdf) — [pLaTeX正本](lectures/SET/main.tex)
- [微分積分学Ⅱ（全15回、A4・24ページ）](docs/pdf/CAL2.pdf) — [pLaTeX正本](lectures/CAL2/main.tex)
- [線形代数学Ⅱ（全15回、A4・18ページ）](docs/pdf/LIN2.pdf) — [pLaTeX正本](lectures/LIN2/main.tex)
- [位相空間論（全15回、A4・18ページ）](docs/pdf/TOP.pdf) — [pLaTeX正本](lectures/TOP/main.tex)

微分積分学Ⅰの完成版は単一の main.tex に統合されており、旧 `01.tex` は履歴用で参照しない。

## Lean形式検証：VSCodeターミナル用コマンドの必須規約

講義レジュメの形式検証では、GitHub上の講義原稿（`lectures/COURSE_ID/main.tex`）と公開PDFを参照し、Leanコードを `verification/COURSE_ID.lean` に保存する。ユーザーへ提示するVSCodeのPowerShellターミナル用コマンドは、以下の一括貼り付け形式に統一する。

- 新しいLeanコードをGitHubへコミットしてから、その実在する完全なコミットSHAを指定したraw URLを提示する。mainなどの可変参照や未確認のSHAを使用しない。
- 科目ID・検証番号（3桁）・コミットSHAを実際の対象に合わせ、Leanファイル名、ログ名、ログ見出しを一致させる。
- `$HOME\MathAI` で実行し、Leanのバージョン、Mathlibのコミット、検証対象ファイルのSHA256、Leanの全出力（標準エラーを含む）、終了コードをUTF-8のログに記録する。
- Lean実行直後に終了コードを保存し、最後に終了コードを表示してエクスプローラーを開く。ユーザーには生成された結果ログを返送してもらう。
- 手動ダウンロードやCopy-Itemを標準手順にせず、実際に取得・保存できたGitHub上のコードを対象とする。未検証のコードを検証済みと扱わない。

以下はLIN2の検証015における指定形式の例である。以後の検証では実際の新しいコミットSHAと検証番号に置換する。

```powershell
cd "$HOME\MathAI"

Invoke-WebRequest -Uri "https://raw.githubusercontent.com/HaWkoods/tokuron/73325cff12c6b9c0dc8566397263a2982b732074/verification/LIN2.lean" -OutFile ".\LIN2_v015.lean"

"=== LIN2 Verification 015 ===" | Set-Content .\LIN2_result015.txt -Encoding UTF8

lake env lean --version | Out-File .\LIN2_result015.txt -Append -Encoding UTF8

git -C .lake/packages/mathlib rev-parse HEAD | Out-File .\LIN2_result015.txt -Append -Encoding UTF8

Get-FileHash .\LIN2_v015.lean -Algorithm SHA256 | Out-File .\LIN2_result015.txt -Append -Encoding UTF8

lake env lean .\LIN2_v015.lean 2>&1 | Tee-Object -Variable leanOutput

$code = $LASTEXITCODE

$leanOutput | Out-File .\LIN2_result015.txt -Append -Encoding UTF8

"Exit code: $code" | Out-File .\LIN2_result015.txt -Append -Encoding UTF8

$code

explorer "$HOME\MathAI"
```
