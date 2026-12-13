# 特論 制作・検証の実行手順

制作規約は[AGENTS.md](AGENTS.md)。以下は従来のREADMEから移管した必須操作手順。

## PDF制作・再ビルドの実行手順（必須・新規チャットでも適用）

新規チャットや実行環境の変更時にも、PDF制作を不可能と判断する前に、以下の経路を順に確認する。ローカルのネットワーク接続、TeX環境、GitHub連携の一つが利用できないことは、PDF制作全体が不可能であることを意味しない。過去のチャットの成功・失敗の記憶ではなく、現在のリポジトリと実行環境を確認すること。

1. **正本と進捗の確認。** GitHub連携で README.md、AGENTS.md、対象科目の lectures/COURSE_ID/main.tex、知識台帳、該当する検証記録、docs/pdf/ の公開状況を取得する。コンテナから git clone や raw URL への直接接続に失敗しても、GitHub連携によるテキスト取得・更新を試す。Lean成功記録がある場合はコード・原稿・台帳の固定blobを照合し、組版のみの作業で不要な再検証を要求しない。
2. **既設のGitHub Actionsを優先的に確認する。** [Build lecture PDFs](.github/workflows/build-pdf.yml) が標準のリモートビルド経路である。GitHub上の [実行画面](https://github.com/HaWkoods/tokuron/actions/workflows/build-pdf.yml) から workflow_dispatch により main を対象として実行できる。また、main の lectures/**、tex/**、scripts/build-pdf.sh、当該ワークフローに対する実際の変更の push で自動起動する。README.md の変更だけでは起動しない。別経路で作成・全ページ検査したPDFと同一の候補原稿・台帳・PDF blobを原子的に反映する場合のみ、検査記録を伴うコミットに `[reviewed-pdf]` を付け、既設ワークフローによる不要な再ビルド・未検査PDFへの上書きを回避する。通常の原稿変更ではこの標識を用いない。ワークフローは pLaTeX・dvipdfmx 等をインストールし、docs/pdf/ に既に存在する各科目のPDFを再生成、未解決参照を検査し、成果物を保存して公開用PDFをコミットする。新規科目の初回公開は既存PDFの再生成とは区別し、対象科目がビルド対象に含まれるよう整備する。
3. **実行可能な経路を使って作業する。** 正当な組版・原稿修正が必要ならGitHubに保存し、自動ビルドを利用する。原稿の数学的内容は無断変更せず、原稿変更時は知識台帳と同期し、変更の性質を記録する。再ビルドの起動だけを目的とする無意味な原稿変更や、不要なワークフロー改変は行わない。変更が不要なら手動起動を利用する。連携で直接起動できない場合は、他の利用可能な実行経路を確認し、それでも不可なら上記実行画面で Run workflow → main → Run workflow の操作のみを具体的に依頼する。実際に起動していないのに起動済みと報告しない。
4. **ローカル経路も確認する。** pLaTeX、dvipdfmx の有無を実際のコマンドで確認し、利用可能ならGitHub連携等で取得した正本と必要な依存ファイルを用いて bash scripts/build-pdf.sh COURSE_ID を実行する。取得元と版を照合し、欠落・文字化け・取得時の切り詰めがある原稿を正本として使わない。ローカルにTeXがない場合でも第2項の経路を確認する。
5. **ビルドと最終版判定を区別する。** Actionsの実行状況、ジョブの成否、ログ、成果物、docs/pdf/ のコミット履歴を確認する。既存PDFが最新原稿に対応しているかは原稿の版とビルド対象の版を照合して判断する。ビルド成功後もAGENTS.mdに従い、全ページの数式・日本語・図版・改ページ・参照を検査する。成果物が取得できない場合は公開PDF・Actions成果物等の取得経路を検討し、未実施の目視検査を完了扱いしない。必要に応じてページ数や公開サイトの表示も同期する。
   - **成果物を取得する具体的な経路（実証済み）：** GitHub連携でリポジトリの Actions runs を event=push で絞り、`Build lecture PDFs` の成功run IDを取得する。そのrunのジョブ・ログおよび `lecture-pdfs` artifact IDを取得し、GitHub連携の `download_workflow_artifact` でZIPをダウンロードする。ZIPは実行環境の `/mnt/data/` に配置される場合があるので、実在確認して対象PDFを展開する。`git hash-object` と公開PDFのblob SHAを比較し、`pdfinfo`、`pdffonts`、`pdftotext`、`pdftoppm` で検査する。この経路は2026年12月5日のLIN2制作で成功しており、公開URLへの直接接続が失敗した場合も必ず試す。
6. **失敗報告の条件。** 作業不能と報告するときは、試した経路、実際のエラーまたは権限制約、完了した工程、未完了の工程、残された具体的な実行方法を記載する。一つの手段の失敗だけで作業を中止しない。確認していない環境・コマンドの成功や公開完了を断定しない。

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
