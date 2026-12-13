# 特論

大学の数学講義を想定した講義レジュメ集。

## 目的

- 一つの数学理論を全15回の講義に分けて解説する。
- 講義そのものの逐語録や教科書ではなく、講義レジュメを制作する。
- 一つの講義シリーズは、集中的に2〜3日を費やせば通読できる程度の分量とする。
- 原論（genron）とは独立したプロジェクトとし、講義順に理論を学習できるようにする。
- 公開閲覧サイトとその原稿・制作規約は本リポジトリ tokuron で管理する。

## 制作方針（Mathlib・Google Drive併用方式）

- 今後の新規科目および既存科目の数学的内容の増補・改訂は、Mathlibの固定版の実際の定義・定理・証明と、ユーザーがGoogle Driveに提供した数学の参考資料の双方を必須の基礎資料とする。一方を他方の単なる補助資料とせず、定義・定理・証明・講義構成を双方から検討する。2026年12月8日より試行ではなく恒常的な必須方式とする。
- シリーズごとに前提知識、到達目標、全15回の目次を定める。Google Driveの関連書籍・論文の該当章節の本文と、Mathlibの関連宣言・仮定・結論・証明・主要依存を調査・比較し、既存の形式的証明を再利用し、不足する接続や主張のみ独自形式化する。
- 定義、命題、定理、証明、例を中心とし、数学的な厳密性と簡潔さを両立させる。
- 理解に有効な図式・図版は全科目で積極的に用い、特に圏論では自然性・普遍性・証明の説明を可換図式中心に構成する。詳細はAGENTS.md「図式・図版による説明」に従う。
- 定理名等は定着した日本語名を用い、日本語名が揺れているか一般に定着していない場合は、文献で用いられる英語名・その他の外国語名を採用する。[定理名・数学用語の表記規約](AGENTS.md#定理名数学用語の表記必須) に従い、本文と知識台帳で統一する。
- 「行間を埋める」とは数学的な論理の飛躍を埋めることを指す。既存の定理・証明・説明について、適用する定理の仮定の確認、核心となる中間推論、構成の動機、必要な等式や場合分けを補い、読者が既習知識のみで議論を追えるようにする。物理的な行送り・余白の縮小とは区別し、ユーザーが組版変更を明示しない限り、説明の不足を組版で解決しない。既に明らかな推論やLean固有の詳細まで逐一展開する必要はない。
- 理論の導入動機と主要な帰結を示し、既知とする結果と証明する結果を区別する。
- 参考文献を明示する。
- 重要な証明の中間段階、具体例・反例・応用、各回の演習を充実させ、Lean検証やコンパイル成功とは別に講義内容の完成度を判定する。既存公開科目も順次見直す。初回の横断点検は[分量・内容再点検記録](verification/volume-review-2026-12-07.md)を参照。
- 分量の標準は全15回で統一A4縦判30〜60頁程度（1回あたり概ね2〜4頁）とする。30頁相当未満は内容の不足を点検・補完し、短い方が適切な場合は理由を記録してユーザーの承認を得る。ページ数を稼ぐための組版変更・水増しは認めない。詳細はAGENTS.md「分量・講義内容の充実度および完成判定」に従う。
- 全科目の用紙はA4縦判（210 mm × 297 mm）に統一し、原則11pt・共通体裁を用いる。旧A5版は本文の版差を照合してA4に移行する。既存公開版は移行検査が完了するまで維持する。
- 制作順序は、講義計画・Google Driveの関連資料検索 → Google Driveの該当章節の精読とMathlibの版固定・ソース調査・相互照合 → Leanによる形式的基礎の整備・検証 → 人間向けpLaTeX原稿化 → 台帳・意味照合・独立査読 → PDF組版・全ページ検査 → 公開とする。講義回単位の進行および障害時の確認用原稿化は「制作依頼を受けた場合の実行原則」に従う。既存原稿の検証だけを依頼された場合は原稿を固定する。
- Mathlibの数学的議論を基礎としても、形式的証明の全手順を原稿に再現しない。Leanは数学的主張の検証手段であり、独立査読を代替しない。人間向けの自然で簡潔な証明・適切な行間を保ち、機械検証を理由とする冗長化や余白の拡大を禁止する。
- 原稿はpLaTeXとし、1科目の全15回を一冊のPDFにまとめる。30回の合冊は行わず、長い理論は独立した15回の科目に分割する。

## 必須制作規約

[制作規約（AGENTS.md）](AGENTS.md) に従う。開講学期より前の科目と当該講義内の既出事項のみを利用し、先行レジュメの知識を最大限に活用する。同一学期の別科目および後続科目の知識は既知としない。

併用方式の詳細は[制作規約の併用制作節](AGENTS.md#mathlibとgoogle-driveを基礎とする講義レジュメpdf制作必須)を参照する。既刊原稿・公開PDF・検証履歴は規約変更だけを理由に削除・全面再制作しない。両資料の参照箇所と採用した論証を記録する。関連資料がない場合・アクセスできない場合・記述に差異がある場合はその事実と補完・解決方法を記録し、未確認資料を参照済みと扱わない。

[学部カリキュラム](CURRICULUM.md)

## 制作依頼を受けた場合の実行原則（必須）

2026年12月9日の多様体論Ⅰ制作における中断事例を踏まえ、[制作依頼の実行・中断防止](AGENTS.md#制作依頼の実行中断防止必須2026年12月9日)を適用する。

- 制作・続行指示には実際の執筆、保存、ビルドで応える。規約確認・資料検索・目次案・進捗報告だけで制作を終了しない。
- MathlibとGoogle Driveの併用および先行形式化を維持する。ただし講義回・主張単位で進め、Lean実行不能や一部形式化未完了を理由に人間向け原稿と確認用PDFの制作全体を停止しない。障害と未検証事項を記録し、正式完成版とは区別する。
- PDF制作依頼そのものを確認用PDFの生成・提示の許可とみなし、別途の確認を求めない。これはLean途中コードの提出許可や正式公開の許可を意味しない。
- 現在の環境を実際のコマンド・取得結果で確認する。GitHub上の保存・PDF生成・検査は成功結果を確認してから報告する。
- 意味のある作業単位ごとにGitHubへ保存し、固定版と残作業を記録する。続行時は保存済みの成果を利用し、同じ調査を理由なく繰り返さない。
- 全工程を終えられない場合も実行可能な作業を最大限進め、実在する成果・保存先・未完了項目・具体的エラーを報告する。品質基準は維持し、部分稿や標準分量未達を完成扱いしない。

## 公開サイト

カリキュラムから科目ごとのPDFを直接閲覧する方式とする。閲覧サイトの原稿は `docs/index.html`、公開PDFは `docs/pdf/` に置く。GitHub Pages の公開元は main ブランチの /docs を想定する。

## 原稿のビルド

各科目の `lectures/COURSE_ID/main.tex` を共通プリアンブルと各回の原稿から構成する。`bash scripts/build-pdf.sh CAL1` で pLaTeX → dvipdfmx により `build/CAL1.pdf` を生成する。完成前のPDFは執筆中と明示する。

## PDF制作・再ビルドの実行手順（必須・新規チャットでも適用）

新規チャットや実行環境の変更時にも、PDF制作を不可能と判断する前に、以下の経路を順に確認する。ローカルのネットワーク接続、TeX環境、GitHub連携の一つが利用できないことは、PDF制作全体が不可能であることを意味しない。過去のチャットの成功・失敗の記憶ではなく、現在のリポジトリと実行環境を確認すること。

1. **正本と進捗の確認。** GitHub連携で README.md、AGENTS.md、対象科目の lectures/COURSE_ID/main.tex、知識台帳、該当する検証記録、docs/pdf/ の公開状況を取得する。コンテナから git clone や raw URL への直接接続に失敗しても、GitHub連携によるテキスト取得・更新を試す。Lean成功記録がある場合はコード・原稿・台帳の固定blobを照合し、組版のみの作業で不要な再検証を要求しない。
2. **既設のGitHub Actionsを優先的に確認する。** [Build lecture PDFs](.github/workflows/build-pdf.yml) が標準のリモートビルド経路である。GitHub上の [実行画面](https://github.com/HaWkoods/tokuron/actions/workflows/build-pdf.yml) から workflow_dispatch により main を対象として実行できる。また、main の lectures/**、tex/**、scripts/build-pdf.sh、当該ワークフローに対する実際の変更の push で自動起動する。README.md の変更だけでは起動しない。別経路で作成・全ページ検査したPDFと同一の候補原稿・台帳・PDF blobを原子的に反映する場合のみ、検査記録を伴うコミットに `[reviewed-pdf]` を付け、既設ワークフローによる不要な再ビルド・未検査PDFへの上書きを回避する。通常の原稿変更ではこの標識を用いない。ワークフローは pLaTeX・dvipdfmx 等をインストールし、docs/pdf/ に既に存在する各科目のPDFを再生成、未解決参照を検査し、成果物を保存して公開用PDFをコミットする。新規科目の初回公開は既存PDFの再生成とは区別し、対象科目がビルド対象に含まれるよう整備する。
3. **実行可能な経路を使って作業する。** 正当な組版・原稿修正が必要ならGitHubに保存し、自動ビルドを利用する。原稿の数学的内容は無断変更せず、原稿変更時は知識台帳と同期し、変更の性質を記録する。再ビルドの起動だけを目的とする無意味な原稿変更や、不要なワークフロー改変は行わない。変更が不要なら手動起動を利用する。連携で直接起動できない場合は、他の利用可能な実行経路を確認し、それでも不可なら上記実行画面で Run workflow → main → Run workflow の操作のみを具体的に依頼する。実際に起動していないのに起動済みと報告しない。
4. **ローカル経路も確認する。** pLaTeX、dvipdfmx の有無を実際のコマンドで確認し、利用可能ならGitHub連携等で取得した正本と必要な依存ファイルを用いて bash scripts/build-pdf.sh COURSE_ID を実行する。取得元と版を照合し、欠落・文字化け・取得時の切り詰めがある原稿を正本として使わない。ローカルにTeXがない場合でも第2項の経路を確認する。
5. **ビルドと最終版判定を区別する。** Actionsの実行状況、ジョブの成否、ログ、成果物、docs/pdf/ のコミット履歴を確認する。既存PDFが最新原稿に対応しているかは原稿の版とビルド対象の版を照合して判断する。ビルド成功後もAGENTS.mdに従い、全ページの数式・日本語・図版・改ページ・参照を検査する。成果物が取得できない場合は公開PDF・Actions成果物等の取得経路を検討し、未実施の目視検査を完了扱いしない。必要に応じてページ数や公開サイトの表示も同期する。
   - **成果物を取得する具体的な経路（実証済み）：** GitHub連携でリポジトリの Actions runs を event=push で絞り、`Build lecture PDFs` の成功run IDを取得する。そのrunのジョブ・ログおよび `lecture-pdfs` artifact IDを取得し、GitHub連携の `download_workflow_artifact` でZIPをダウンロードする。ZIPは実行環境の `/mnt/data/` に配置される場合があるので、実在確認して対象PDFを展開する。`git hash-object` と公開PDFのblob SHAを比較し、`pdfinfo`、`pdffonts`、`pdftotext`、`pdftoppm` で検査する。この経路は2026年12月5日のLIN2制作で成功しており、公開URLへの直接接続が失敗した場合も必ず試す。
6. **失敗報告の条件。** 作業不能と報告するときは、試した経路、実際のエラーまたは権限制約、完了した工程、未完了の工程、残された具体的な実行方法を記載する。一つの手段の失敗だけで作業を中止しない。確認していない環境・コマンドの成功や公開完了を断定しない。

## 特別講義

通常の学期別カリキュラムとは独立した講義レジュメ。通常科目の科目数・講義数・先修関係には算入しない。確認版は正式完成版と区別する。

- [非線型積分汎関数の表現論（SPECIAL-001・第2稿精査増補確認版・A4・34頁・全15回）](docs/pdf-special/Nonlinear_integral_functionals-rev2.pdf) — [旧版](docs/pdf-special/Nonlinear_integral_functionals.pdf) — [原稿](verification/drafts/SPECIAL-001-rev2/main.tex) — [精査記録](verification/drafts/SPECIAL-001-rev2/review.md) — [知識台帳](registry/knowledge/SPECIAL-001.json)。旧98項目の番号を維持し、63項目増補（全161項目・演習35問）。全項目の形式検証・独立査読・意味依存監査は未完。正式完成版ではない。

## 公開レジュメ

- [3年次前期・全12科目の横断精査記録（2026-12-13）](verification/semester5-cross-review-2026-12-13.md)

- [偏微分方程式論Ⅰ（第3稿・増補確認版・A4・31頁・全15回）](docs/pdf-revised/PDE1.pdf) — [原稿](lectures/PDE1/main.tex) — [改訂・検査記録](verification/drafts/PDE1-semester5-revision-003.md)。全194知識項目・演習47問。全対象形式検証・独立数学査読・意味依存監査は未完。正式完成版ではない。

- [数値解析学（第2稿・精査増補確認版・A4・37頁・全15回）](docs/pdf-revised/NUM.pdf) — [原稿](lectures/NUM/main.tex) — [Mathematica実習15本](lectures/NUM/labs) — [精査記録](verification/drafts/NUM-review-003.md)。175知識項目、20計算実験。Wolfram・Lean実行検証および独立査読未完、正式完成版ではない。

- [圏論Ⅰ（第3稿・精査増補確認版・A4・36頁・全15回）](docs/pdf-revised/CAT1.pdf) — [原稿](lectures/CAT1/main.tex) — [精査・増補記録](verification/drafts/CAT1-enrichment-003.md) — [組版・公開記録](verification/drafts/CAT1-pdf-revision-003.md)。全212知識項目、84図式、旧181 ID維持。全対象形式検証・依存監査・独立数学査読は未完。正式完成版ではない。

- [可換環論（第2稿・定理名修正版・A4・39頁・全15回）](docs/pdf-revised/COMM.pdf) — [原稿](lectures/COMM/main.tex) — [改訂記録](verification/drafts/COMM-revision-002.md) — [組版・公開記録](verification/drafts/COMM-pdf-revision-003.md)。全281知識項目、定理55・例題51・問49。全対象形式検証・暗黙依存監査・独立数学査読は未完了。正式完成版ではない。

- [代数的位相幾何学Ⅰ（第3稿・Mathlib照合中確認版・A4・36頁・全15回）](docs/pdf-revised/AT1.pdf) — [原稿](lectures/AT1/main.tex) — [Mathlib照合・改訂記録](verification/drafts/AT1-mathlib-item-audit.md) — [組版検査・公開記録](verification/drafts/AT1-pdf-revision-003.md)。全260知識ID維持、9項目修正。全項目の一次対応調査は完了、全対象形式検証・独立数学査読・全意味照合は未完。正式完成版ではない。

- [複素解析学Ⅱ（第2稿・増補確認版・A4・31頁・全15回）](docs/pdf-revised/CX2.pdf) — [原稿](verification/CX2-draft-001/main.tex) — [改訂・検査記録](verification/drafts/CX2-semester5-revision-002.md)。全170知識項目・演習36問。全対象形式検証・独立数学査読・意味依存監査は未完。正式完成版ではない。

- [関数解析学Ⅰ（第3稿・増補確認版・A4・34頁・全15回）](docs/pdf-revised/FA1.pdf) — [原稿](lectures/FA1/main.tex) — [改訂・検査記録](verification/drafts/FA1-semester5-revision-003.md)。全202知識項目・演習32問。全対象形式検証・独立数学査読・意味依存監査は未完。正式完成版ではない。

- [整数論Ⅰ（第2稿・改訂確認版・A4・31頁・全15回）](docs/pdf-revised/NT.pdf) — [原稿](lectures/NT/main.tex) — [改訂・公開記録](verification/drafts/NT-pdf-revision-002.md)。全221知識項目の意味照合・全対象形式検証・先行参照の意味監査・独立数学査読は未完了。正式完成版ではない。


- [多様体論Ⅱ（第2稿・改訂確認版・A4・31頁・全15回）](docs/pdf-revised/MAN2.pdf) — [原稿](lectures/MAN2/main.tex) — [改訂・公開記録](verification/drafts/MAN2-pdf-revision-002.md)。全219知識項目の意味照合・全対象形式検証・先行参照の意味監査・独立数学査読は未完了。正式完成版ではない。


- [体論・Galois理論（第2稿・改訂確認版・A4・32頁・全15回）](docs/pdf-revised/GAL.pdf) — [原稿](lectures/GAL/main.tex) — [改訂・公開記録](verification/drafts/GAL-pdf-revision-002.md)。全211知識項目の意味照合・全対象形式検証・先行参照の意味監査・独立数学査読は未完了。正式完成版ではない。


- [数理統計学Ⅰ（初稿確認版・A4・30頁・全15回）](docs/pdf-revised/STAT1.pdf) — [原稿](lectures/STAT1/main.tex) — [制作・公開記録](verification/drafts/STAT1-pdf-draft-review.md)。全185知識項目の意味照合・全対象形式検証・先行参照の意味監査・独立数学査読は未完了。正式完成版ではない。


- [常微分方程式論Ⅱ（第2稿・改訂確認版・A4・34頁・全15回）](docs/pdf-revised/ODE2.pdf) — [原稿](lectures/ODE2/main.tex) — [改訂・公開記録](verification/drafts/ODE2-pdf-revision-002.md)。全188知識項目の意味照合・全対象形式検証・先行参照の意味監査・独立数学査読は未完了。正式完成版ではない。


- [多様体論Ⅰ（第2稿・改訂確認版・A4・32頁・全15回）](docs/pdf-revised/MAN1.pdf) — [原稿](lectures/MAN1/main.tex) — [改訂・公開記録](verification/drafts/MAN1-pdf-revision-002.md)。全211知識項目の意味照合・全対象形式検証・先行参照の意味監査・独立数学査読は未完了。正式完成版ではない。


- [複素解析学Ⅰ（第2稿・改訂確認版・A4・37頁・全15回）](docs/pdf-revised/CX1.pdf) — [原稿](lectures/CX1/main.tex) — [改訂・公開記録](verification/drafts/CX1-pdf-revision-002.md)。先行開発Lean17宣言の実行・公理監査は成功。全242知識項目の意味照合・全対象形式検証・先行参照の意味監査・独立数学査読は未完了。正式完成版ではない。

- [解析学Ⅱ（基礎事項増補確認版・A4・37頁・全15回）](docs/pdf-revised/ANA2.pdf) — [増補原稿](verification/drafts/ANA2-next/main.tex) — [増補記録](verification/drafts/ANA2-next/review.md)。全263知識項目。全対象形式検証・独立数学査読は未完了。

- [環論（基礎事項増補確認版・A4・35頁・全15回）](docs/pdf-revised/RING.pdf) — [増補原稿](verification/drafts/RING-next/main.tex) — [増補記録](verification/drafts/RING-next/review.md)。全263知識項目。全対象形式検証・独立数学査読は未完了。

- [確率論Ⅰ（第3稿・増補確認版・A4・35頁・全15回）](docs/pdf-revised/PRO1.pdf) — [原稿](lectures/PRO1/main.tex) — [増補・公開記録](verification/drafts/PRO1-enrichment-003.md)。全236知識項目。全対象形式検証・意味照合・独立数学査読は未完了。
- [確率論Ⅱ（第2稿・増補確認版・A4・34頁・全15回）](docs/pdf-revised/PRO2.pdf) — [原稿](lectures/PRO2/main.tex) — [改訂・検査記録](verification/drafts/PRO2-semester5-revision-002.md)。全197知識項目・演習48問。全対象形式検証・独立数学査読・意味依存監査は未完。正式完成版ではない。

- [数理論理学（第2稿・増補確認版・A4・35頁・全15回）](docs/pdf-revised/LOG.pdf) — [原稿](lectures/LOG/main.tex) — [改訂・検査記録](verification/drafts/LOG-semester5-revision-002.md)。全215知識項目・演習50問。全対象形式検証・独立数学査読・意味依存監査は未完。正式完成版ではない。

- [常微分方程式論Ⅰ（第2稿・改訂確認版・A4・31頁・全15回）](docs/pdf-revised/ODE1.pdf) — [原稿](lectures/ODE1/main.tex) — [改訂・公開記録](verification/drafts/ODE1-pdf-revision-002.md)。既存開発Lean69宣言の成功は旧コードの履歴であり、第2稿全体の形式検証・独立数学査読は未完了。正式完成版ではない。

- [曲線と曲面（Lean検証後改訂確認版・A4・34頁・全15回）](docs/pdf-revised/CUR.pdf) — [原稿](lectures/CUR/main.tex) — [改訂・組版・公開記録](verification/drafts/CUR-pdf-revision-019.md)。開発版Lean検証019は567宣言すべて成功。原稿全105対象の意味照合・独立数学査読は未完了。正式完成版ではない。

- [解析学Ⅰ（第2稿・改訂確認版・A4・32頁・全15回）](docs/pdf-revised/ANA1.pdf) — [原稿](verification/drafts/ANA1/main.tex) — [改訂・公開記録](verification/drafts/ANA1-pdf-revision-007.json)。Lean実行検証007は全493宣言成功。第2稿の独立した意味照合・数学査読は未完了。

### 第一次本文改訂・確認版（2026年12月7日）

ユーザーの指示により、全7科目の数学的な行間を補った改訂候補を閲覧用に先行公開する。正式版・A4組版確認版はそのまま保持する。改訂確認版は執筆中であり、標準分量・数学査読・台帳およびLean照合の完了を意味しない。先行科目の参照番号に未照合の箇所がある。

- [微分積分学Ⅰ（A4・29頁、改訂確認版）](docs/pdf-revised/CAL1.pdf) — [改訂記録](verification/drafts/CAL1-exposition-review.md)
- [線形代数学Ⅰ（A4・28頁、改訂確認版）](docs/pdf-revised/LIN1.pdf) — [改訂記録](verification/drafts/LIN1-exposition-review.md)
- [集合と論理（A4・24頁、改訂確認版）](docs/pdf-revised/SET.pdf) — [改訂記録](verification/drafts/SET-exposition-review.md)
- [微分積分学Ⅱ（基礎事項増補確認版・A4・34頁・全15回）](docs/pdf-revised/CAL2.pdf) — [増補原稿](verification/drafts/CAL2-next/main.tex) — [増補記録](verification/drafts/CAL2-next/review.md)。全175知識項目。全対象形式検証・独立数学査読は未完了。
- [線形代数学Ⅱ（基礎事項増補確認版・A4・33頁・全15回）](docs/pdf-revised/LIN2.pdf) — [増補原稿](verification/drafts/LIN2-next/main.tex) — [増補記録](verification/drafts/LIN2-next/review.md)。全179知識項目。全対象形式検証・独立数学査読は未完了。
- [位相空間論（第3稿・増補確認版・A4・35頁・全15回）](docs/pdf-revised/TOP.pdf) — [増補原稿](verification/drafts/TOP-next/main.tex) — [増補・公開記録](verification/drafts/TOP-next/review.md)。全226知識項目。全対象形式検証・独立数学査読は未完了。旧正式版は保持。
- [群論（基礎事項増補確認版・A4・25頁・全15回）](docs/pdf-revised/GRP.pdf) — [増補原稿](verification/drafts/GRP-next/main.tex) — [増補記録](verification/drafts/GRP-next/review.md)。全135知識項目。全対象形式検証・独立数学査読は未完了。標準分量未達。

[全7科目の公開確認記録](verification/exposition-preview-publication-2026-12-07.md)

全7科目のA4組版を実施。集合と論理・線形代数学Ⅱ・位相空間論・群論は数学本文不変の正式な組版改訂版に差し替えた。微分積分学Ⅰ・Ⅱおよび線形代数学Ⅰは現行原稿と旧知識台帳の内容差が残るため、A4組版確認版を先行公開し、旧正式版を保持する。[組版検査・移行記録](verification/a4-layout-review-2026-12-07.md)。分量・内容の増補は未完了。

- [微分積分学Ⅰ（A4組版確認版・22ページ・全15回）](docs/pdf-a4/CAL1.pdf) — [旧正式A5版・31ページ](docs/pdf/CAL1.pdf) — 原稿・台帳照合中
- [線形代数学Ⅰ（A4組版確認版・24ページ・全15回）](docs/pdf-a4/LIN1.pdf) — [旧正式A5版・36ページ](docs/pdf/LIN1.pdf) — 原稿・台帳照合中
- [集合と論理（全15回、A4・20ページ）](docs/pdf/SET.pdf) — [pLaTeX正本](lectures/SET/main.tex)
- [微分積分学Ⅱ（A4組版確認版・25ページ・全15回）](docs/pdf-a4/CAL2.pdf) — [旧正式A5版・37ページ](docs/pdf/CAL2.pdf) — 原稿・台帳照合中
- [線形代数学Ⅱ（全15回、A4・19ページ）](docs/pdf/LIN2.pdf) — [pLaTeX正本](lectures/LIN2/main.tex)
- [位相空間論（全15回、A4・18ページ）](docs/pdf/TOP.pdf) — [pLaTeX正本](lectures/TOP/main.tex)
- [群論（全15回、A4・13ページ）](docs/pdf/GRP.pdf) — [pLaTeX正本](lectures/GRP/main.tex)

微分積分学Ⅰの完成版は単一の main.tex に統合されており、旧 `01.tex` は履歴用で参照しない。

## Lean形式検証の提出単位・完成条件（必須）

0. Leanは講義レジュメの数学的主張・議論の正当性をある程度担保するための補助的な検証手段であり、原稿そのものをLeanの証明過程と完全に一致させることを目的としない。数学的な正確性、教育上の自然な構成、簡潔で読みやすい文章を原稿の独立した基準とする。Leanでの形式化に必要な細分化、補助定理、型クラス処理、書き換え等を講義本文に再現する必要はなく、それを理由に証明を冗長にしたり、数式を過剰に分割したり、行間・余白を広げたりしない。形式化結果は対応表・検証記録に分離し、数学的な不備が判明した場合に限り、別途原稿の改訂を検討する。Leanの成功は対応する形式的主張の証明を保証するが、原稿の全論証・定式化との同一性・教育的完成度を自動的に保証するものではない。

1. 本節はLeanコードの提出・検証に適用する。新規レジュメ制作および数学的改訂の順序はMathlibとGoogle Driveを基礎とする制作規約に従う。既存レジュメに対するLean検証のみを依頼された場合は、一科目・全15回の原稿を固定した検証対象とし、原稿と知識台帳に照らして対象となる定義・命題・定理・系の数学的主張を漏れなく対応付け、妥当な形式的証明を与え（原稿の各推論を逐語的に再現する必要はない）、対応するLeanコード全体の執筆を完了してから、ユーザーにLeanコードおよびVSCodeターミナル用検証コマンドを提示する。補助定理だけ、証明途中、または形式化に未完了項目が残る段階で小刻みに検証を依頼しない。既存原稿の検証のみの依頼においては、Leanコード制作のために講義原稿を無断で改訂したり、定理を弱めたり仮定を追加したりしない。新規制作ではMathlib・Google Driveの参考資料・先行Leanコードを基に原稿を作成する。原稿に誤りや形式化上の問題を発見した場合は、その箇所と理由を報告し、原稿の改訂は別途ユーザーの指示を得て行う。
2. 特定の定理の完成が指示された場合も、必要な補助定理だけで完了とせず、原稿に対応する主定理そのものの完全な証明まで構成する。Jordan標準形については冪零鎖基底の存在、複素有限次元作用素のJordan標準形の存在およびブロックの順序を除く一意性を含める。仮定を追加して未証明の核心を回避しない。
3. 制作途中のコード・試行・補助定理はGitHubに作業記録として逐次保存し、ユーザーに実行を求める提出版と区別する。提出前に原稿・知識台帳との対応を点検し、未証明の対象、sorry、admit、独自公理、証明すべき命題を仮定に置き換えた箇所が残っていないことを確認する。Mathlibの既存定理による命題の検証と、原稿に記載された証明手順そのものの形式化を区別する。
4. 提出版の全対象に対して公理依存性の監査を設定する。コードの執筆完了とLeanによる実行検証の成功を区別し、終了コード0かつ対象定理にsorryAx等の不適切な依存がないことを確認するまでは検証済みと記載しない。提出後に発見されたコンパイルエラーの修正版は再検証のため提示してよい。
5. 提出時はREADMEのコミットSHA固定・実行環境・ファイルハッシュ・ログ・終了コードを含むPowerShell形式を使用する。ユーザーが明示的に途中版を希望した場合のみ、未完成箇所を明示してLeanコードの途中提出版を提示できる。この制限は人間向け確認用PDFには適用しない。
6. Lean形式検証では、原稿の数学的主張（定義・仮定・結論）の忠実性と証明の妥当性を優先する。原稿と完全に同一の証明手順を再現する必要はなく、Mathlibの既存定理、同値な定式化、適切な別証明を利用してよい。原稿の教育上の既習知識・講義順序の規約は原稿に適用し、Leanの別証明におけるライブラリ依存はそれだけで提出を妨げない。ただし循環論法、主張の弱化、追加仮定による核心の回避、未証明の箇所は認めず、重要な証明方法の相違は検証記録に記す。原稿の証明を機械検証の粒度に合わせて書き換えたり、分量・行間を増加させたりしない。原稿そのものの証明の検証と数学的主張の検証は区別し、別証明であることのみを理由に提出を延期しない。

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


[2026-12-11 最新確認版の一括公開記録](verification/publication-2026-12-11.md)

### 定理名表記の改訂（2026年12月12日）

曲線と曲面・多様体論Ⅱ・常微分方程式論Ⅱ・解析学Ⅱ・整数論Ⅰの名称修正済み確認版を公開。頁数・数学的主張・知識IDは維持。詳細は[検査記録](verification/drafts/theorem-name-review-2026-12-12.md)。正式完成判定は従前どおり未完。
