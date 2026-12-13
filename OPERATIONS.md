# 特論 制作・検証の実行手順

制作規約は[AGENTS.md](AGENTS.md)および該当詳細規約。

## PDF制作・再ビルドの実行手順（必須・新規チャットでも適用）

1. README・AGENTSと対象詳細規約を取得し、registry/sources.jsonで対象の原稿・台帳・版を特定する。固定blobを照合し、検証のみなら原稿を変更しない。
2. ローカルで `bash scripts/build-pdf.sh COURSE_ID` を実行する。旧登録版が存在する場合は第二引数 `registered` で明示的に選択する。既定は現行確認版。pLaTeX、dvipdfmx、Python 3、Poppler、和文埋込フォントが必要。生成先は build/COURSE_ID.pdf と build/COURSE_ID-review/（ログ、フォント、ページ情報、版情報）。
3. [GitHub Actions: Build lecture PDFs](https://github.com/HaWkoods/tokuron/actions/workflows/build-pdf.yml) は科目指定の汎用ビルド。Run workflow → main → course_id（ALLも可）・editionを選ぶ。mainへの原稿変更では該当科目、共通資材変更では全科目を候補ビルドする。純粋な構造移管のコミットのみ [repo-structure-only]、別経路で全検査済みの原稿・台帳・PDFを同時反映したコミットのみ [reviewed-pdf] で不要な再ビルドを避ける。通常の数学的変更には使用しない。
4. Actionsの成果物 lecture-COURSE_ID-current / registered を取得し、ログ、pdfinfo、pdffonts、pdftotext、pdftoppm、全ページ目視で確認する。GitHub連携の成果物ダウンロードが使える場合は試す。直接アクセス不可なら連携・ローカル・Actionsを順に検討し、実行できなかった操作を成功扱いしない。
5. **候補と公開を分離する。** Actionsは生成物をGitに書き戻さず、14日間のartifactとして保存する。公開は明示的な許可と詳細規約に従う検査後、原稿・台帳・PDF・PUBLICATIONS.md・サイトを整合させて別コミットする。旧公開PDFは勝手に上書きしない。必要な固有検証証拠は固定コミット等で保全する。
6. 実行失敗時は実際のエラー、取得・検査できた範囲、未完了事項、残った操作を明記する。ローカルのネットワークやTeXの一方が使えないだけで制作不能としない。

## 知識・検証索引の更新

数学的改訂後は詳細台帳と原稿を同期した上で `python3 scripts/update-indexes.py` を実行する。`--check` は生成索引の差異を検出し、ファイルを変更しない。検索用台帳は正本ではなく、検証の判定・記録は科目別ファイルで管理する。旧固定記録を現行原稿に自動的に読み替えない。

## Lean形式検証：VSCodeターミナル用コマンドの必須規約

講義レジュメの形式検証では、GitHub上の講義原稿（`registry/sources.json` で特定した原稿）と公開PDFを参照し、Leanコードを `verification/COURSE_ID.lean` に保存する。ユーザーへ提示するVSCodeのPowerShellターミナル用コマンドは、以下の一括貼り付け形式に統一する。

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
