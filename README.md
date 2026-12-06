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
- 重要な証明の中間段階、具体例・反例・応用、各回の演習を充実させ、Lean検証やコンパイル成功とは別に講義内容の完成度を判定する。既存公開科目も順次見直す。初回の横断点検は[分量・内容再点検記録](verification/volume-review-2026-12-07.md)を参照。
- 分量の標準は全15回でA4換算30〜60頁程度（1回あたり概ね2〜4頁）とする。30頁相当未満は内容の不足を点検・補完し、短い方が適切な場合は理由を記録してユーザーの承認を得る。ページ数を稼ぐための組版変更・水増しは認めない。詳細はAGENTS.md「分量・講義内容の充実度および完成判定」に従う。
- 原稿はpLaTeXとし、1科目の全15回を一冊のPDFにまとめる。30回の合冊は行わず、長い理論は独立した15回の科目に分割する。

## 必須制作規約

[制作規約（AGENTS.md）](AGENTS.md) に従う。開講学期より前の科目と当該講義内の既出事項のみを利用し、先行レジュメの知識を最大限に活用する。同一学期の別科目および後続科目の知識は既知としない。

[学部カリキュラム](CURRICULUM.md)

## 公開サイト

カリキュラムから科目ごとのPDFを直接閲覧する方式とする。閲覧サイトの原稿は `docs/index.html`、公開PDFは `docs/pdf/` に置く。GitHub Pages の公開元は main ブランチの /docs を想定する。

## 原稿のビルド

各科目の `lectures/COURSE_ID/main.tex` を共通プリアンブルと各回の原稿から構成する。`bash scripts/build-pdf.sh CAL1` で pLaTeX → dvipdfmx により `build/CAL1.pdf` を生成する。完成前のPDFは執筆中と明示する。

## PDF制作・再ビルドの実行手順（必須・新規チャットでも適用）

新規チャットや実行環境の変更時にも、PDF制作を不可能と判断する前に、以下の経路を順に確認する。ローカルのネットワーク接続、TeX環境、GitHub連携の一つが利用できないことは、PDF制作全体が不可能であることを意味しない。過去のチャットの成功・失敗の記憶ではなく、現在のリポジトリと実行環境を確認すること。

1. **正本と進捗の確認。** GitHub連携で README.md、AGENTS.md、対象科目の lectures/COURSE_ID/main.tex、知識台帳、該当する検証記録、docs/pdf/ の公開状況を取得する。コンテナから git clone や raw URL への直接接続に失敗しても、GitHub連携によるテキスト取得・更新を試す。Lean成功記録がある場合はコード・原稿・台帳の固定blobを照合し、組版のみの作業で不要な再検証を要求しない。
2. **既設のGitHub Actionsを優先的に確認する。** [Build lecture PDFs](.github/workflows/build-pdf.yml) が標準のリモートビルド経路である。GitHub上の [実行画面](https://github.com/HaWkoods/tokuron/actions/workflows/build-pdf.yml) から workflow_dispatch により main を対象として実行できる。また、main の lectures/**、tex/**、scripts/build-pdf.sh、当該ワークフローに対する実際の変更の push で自動起動する。README.md の変更だけでは起動しない。ワークフローは pLaTeX・dvipdfmx 等をインストールし、docs/pdf/ に既に存在する各科目のPDFを再生成、未解決参照を検査し、成果物を保存して公開用PDFをコミットする。新規科目の初回公開は既存PDFの再生成とは区別し、対象科目がビルド対象に含まれるよう整備する。
3. **実行可能な経路を使って作業する。** 正当な組版・原稿修正が必要ならGitHubに保存し、自動ビルドを利用する。原稿の数学的内容は無断変更せず、原稿変更時は知識台帳と同期し、変更の性質を記録する。再ビルドの起動だけを目的とする無意味な原稿変更や、不要なワークフロー改変は行わない。変更が不要なら手動起動を利用する。連携で直接起動できない場合は、他の利用可能な実行経路を確認し、それでも不可なら上記実行画面で Run workflow → main → Run workflow の操作のみを具体的に依頼する。実際に起動していないのに起動済みと報告しない。
4. **ローカル経路も確認する。** pLaTeX、dvipdfmx の有無を実際のコマンドで確認し、利用可能ならGitHub連携等で取得した正本と必要な依存ファイルを用いて bash scripts/build-pdf.sh COURSE_ID を実行する。取得元と版を照合し、欠落・文字化け・取得時の切り詰めがある原稿を正本として使わない。ローカルにTeXがない場合でも第2項の経路を確認する。
5. **ビルドと最終版判定を区別する。** Actionsの実行状況、ジョブの成否、ログ、成果物、docs/pdf/ のコミット履歴を確認する。既存PDFが最新原稿に対応しているかは原稿の版とビルド対象の版を照合して判断する。ビルド成功後もAGENTS.mdに従い、全ページの数式・日本語・図版・改ページ・参照を検査する。成果物が取得できない場合は公開PDF・Actions成果物等の取得経路を検討し、未実施の目視検査を完了扱いしない。必要に応じてページ数や公開サイトの表示も同期する。
   - **成果物を取得する具体的な経路（実証済み）：** GitHub連携でリポジトリの Actions runs を event=push で絞り、`Build lecture PDFs` の成功run IDを取得する。そのrunのジョブ・ログおよび `lecture-pdfs` artifact IDを取得し、GitHub連携の `download_workflow_artifact` でZIPをダウンロードする。ZIPは実行環境の `/mnt/data/` に配置される場合があるので、実在確認して対象PDFを展開する。`git hash-object` と公開PDFのblob SHAを比較し、`pdfinfo`、`pdffonts`、`pdftotext`、`pdftoppm` で検査する。この経路は2026年12月5日のLIN2制作で成功しており、公開URLへの直接接続が失敗した場合も必ず試す。
6. **失敗報告の条件。** 作業不能と報告するときは、試した経路、実際のエラーまたは権限制約、完了した工程、未完了の工程、残された具体的な実行方法を記載する。一つの手段の失敗だけで作業を中止しない。確認していない環境・コマンドの成功や公開完了を断定しない。

## 公開レジュメ

- [微分積分学Ⅰ（全15回、A5・31ページ）](docs/pdf/CAL1.pdf) — [pLaTeX正本](lectures/CAL1/main.tex)
- [線形代数学Ⅰ（全15回、A5・36ページ）](docs/pdf/LIN1.pdf) — [pLaTeX正本](lectures/LIN1/main.tex)
- [集合と論理（全15回、A4・20ページ）](docs/pdf/SET.pdf) — [pLaTeX正本](lectures/SET/main.tex)
- [微分積分学Ⅱ（全15回、A5・37ページ）](docs/pdf/CAL2.pdf) — [pLaTeX正本](lectures/CAL2/main.tex)
- [線形代数学Ⅱ（全15回、A4・19ページ）](docs/pdf/LIN2.pdf) — [pLaTeX正本](lectures/LIN2/main.tex)
- [位相空間論（全15回、A4・19ページ）](docs/pdf/TOP.pdf) — [pLaTeX正本](lectures/TOP/main.tex)
- [群論（全15回、A4・13ページ）](docs/pdf/GRP.pdf) — [pLaTeX正本](lectures/GRP/main.tex)

微分積分学Ⅰの完成版は単一の main.tex に統合されており、旧 `01.tex` は履歴用で参照しない。

## Lean形式検証の提出単位・完成条件（必須）

1. 完成させる対象は既に与えられた講義レジュメそのものではなく、そのレジュメに対応するLeanコードである。原則として一科目・全15回の既存原稿を固定した検証対象とし、原稿と知識台帳に照らして対象となる定義・命題・定理・系および証明を漏れなく形式化し、対応するLeanコード全体の執筆を完了してから、ユーザーにLeanコードおよびVSCodeターミナル用検証コマンドを提示する。補助定理だけ、証明途中、または形式化に未完了項目が残る段階で小刻みに検証を依頼しない。Leanコード制作のために講義原稿を新規執筆・改訂したり、定理を弱めたり仮定を追加したりしない。原稿に誤りや形式化上の問題を発見した場合は、その箇所と理由を報告し、原稿の改訂は別途ユーザーの指示を得て行う。
2. 特定の定理の完成が指示された場合も、必要な補助定理だけで完了とせず、原稿に対応する主定理そのものの完全な証明まで構成する。Jordan標準形については冪零鎖基底の存在、複素有限次元作用素のJordan標準形の存在およびブロックの順序を除く一意性を含める。仮定を追加して未証明の核心を回避しない。
3. 制作途中のコード・試行・補助定理はGitHubに作業記録として保存してよいが、ユーザーに実行を求める提出版と区別する。提出前に原稿・知識台帳との対応を点検し、未証明の対象、sorry、admit、独自公理、証明すべき命題を仮定に置き換えた箇所が残っていないことを確認する。Mathlibの既存定理による命題の検証と、原稿に記載された証明手順そのものの形式化を区別する。
4. 提出版の全対象に対して公理依存性の監査を設定する。コードの執筆完了とLeanによる実行検証の成功を区別し、終了コード0かつ対象定理にsorryAx等の不適切な依存がないことを確認するまでは検証済みと記載しない。提出後に発見されたコンパイルエラーの修正版は再検証のため提示してよい。
5. 提出時はREADMEのコミットSHA固定・実行環境・ファイルハッシュ・ログ・終了コードを含むPowerShell形式を使用する。ユーザーが明示的に途中版を希望した場合のみ、未完成箇所を明示して途中版を提示できる。
6. Lean形式検証では、原稿の数学的主張（定義・仮定・結論）の忠実性と証明の妥当性を優先する。原稿と完全に同一の証明手順を再現する必要はなく、Mathlibの既存定理、同値な定式化、適切な別証明を利用してよい。原稿の教育上の既習知識・講義順序の規約は原稿に適用し、Leanの別証明におけるライブラリ依存はそれだけで提出を妨げない。ただし循環論法、主張の弱化、追加仮定による核心の回避、未証明の箇所は認めず、重要な証明方法の相違は記録する。原稿そのものの証明の検証と数学的主張の検証は区別し、別証明であることのみを理由に提出を延期しない。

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
