# 特論

大学の数学講義を想定した講義レジュメ集。原論（genron）とは独立したプロジェクト。

## 目的・制作方針

- 一科目は全15回、A4縦判30〜60頁程度、集中して2〜3日で通読できる講義レジュメとする。
- Mathlib固定版とGoogle Driveの関連資料の双方を数学的内容の基礎とする。
- 前提知識・到達目標・講義順序を定め、先行形式化、pLaTeX原稿、知識台帳、独立査読、PDF検査を行う。確認版と正式完成版を区別する。
- 制作規約の正本は [AGENTS.md](AGENTS.md)。詳細な規約はここに重複記載しない。

## 読み込み順序

新規チャットは必ず本ファイルと [AGENTS.md](AGENTS.md) の最新版を確認する。その後は依頼に応じて必要な科目・資料だけを取得する。全科目の原稿・全知識台帳・全検証ログ・PDFを一括取得しない。

| 用途 | 参照先 |
| --- | --- |
| 開講順・前提科目 | [CURRICULUM.md](CURRICULUM.md) |
| 公開版・確認版・原稿と検査記録の対応 | [PUBLICATIONS.md](PUBLICATIONS.md) |
| 数学原稿 | [現行原稿対応表](registry/sources.json)（`lectures/COURSE_ID/`） |
| 知識台帳 | [検索用索引](registry/catalog.json)、`registry/search/COURSE_ID.json`、対応する詳細台帳 |
| 検証・進捗 | [検証索引](verification/index.json)、`verification/courses/COURSE_ID.json` |
| 制作・再ビルド操作 | [OPERATIONS.md](OPERATIONS.md) |
| 旧版の保管場所 | [第1回整理](verification/cleanup-2026-12-13.md)・[第2回整理](verification/cleanup-2026-12-13-02.md)・[第3回整理](verification/cleanup-2026-12-13-03.md) |

## 公開サイト

[閲覧サイトの原稿](docs/index.html)。GitHub Pages の公開元は main の /docs。公開PDFは `docs/pdf/` 等に置く。科目ごとの版・頁数・検証状態は [公開版一覧](PUBLICATIONS.md) を確認する。

## 特別講義

- [加熱の数理 I　熱力学と伝熱の基礎（SPECIAL-003・第2稿・改訂確認版・A4・39頁・全15回）](docs/pdf-special/SPECIAL-003-rev2.pdf) — [原稿](lectures/SPECIAL-003/main.tex)・[台帳](registry/knowledge/SPECIAL-003.json)・[検査記録](plans/SPECIAL-003-rev2.md)。2026年12月19日公開。全項目の形式検証・独立査読は未完了。
- [変数変換公式はどこまで簡単に証明できるか（SPECIAL-002・第3稿・改訂確認版・A4・48頁・全15回）](docs/pdf-special/SPECIAL-002-rev3.pdf) — [原稿](lectures/SPECIAL-002/main.tex)・[台帳](registry/knowledge/SPECIAL-002.json)・[第2稿](docs/pdf-special/SPECIAL-002-rev2.pdf)・[第2稿原稿](https://github.com/HaWkoods/tokuron/tree/c53fc2ef96e8ff43fd95ab38c96924adc072257f/lectures/SPECIAL-002)・[第2稿台帳](https://github.com/HaWkoods/tokuron/blob/c53fc2ef96e8ff43fd95ab38c96924adc072257f/registry/knowledge/SPECIAL-002.json)・[初稿](docs/pdf-special/SPECIAL-002.pdf)・[初稿原稿](https://github.com/HaWkoods/tokuron/blob/417685000405f16bbac68a9e6702d42f2ef3e6dc/lectures/SPECIAL-002/main.tex)・[初稿台帳](https://github.com/HaWkoods/tokuron/blob/417685000405f16bbac68a9e6702d42f2ef3e6dc/registry/knowledge/SPECIAL-002.json)・[検査記録](plans/SPECIAL-002.md)。2026年12月28日公開。全項目の形式検証・独立査読は未完了。

通常の学期別カリキュラムとは独立した講義レジュメ。通常科目の科目数・講義数・先修関係には算入しない。確認版は正式完成版と区別する。

- [非線型積分汎関数の表現論（SPECIAL-001・第2稿精査増補確認版・A4・34頁・全15回）](docs/pdf-special/Nonlinear_integral_functionals-rev2.pdf) — [旧版](docs/pdf-special/Nonlinear_integral_functionals.pdf) — [原稿](lectures/SPECIAL-001/main.tex) — [精査記録](verification/drafts/SPECIAL-001-rev2/review.md) — [知識台帳](registry/knowledge/SPECIAL-001.json)。旧98項目の番号を維持し、63項目増補（全161項目・演習35問）。全項目の形式検証・独立査読・意味依存監査は未完。正式完成版ではない。

## 科目別校正・指摘コメント

公開サイトの各科目の「指摘・訂正コメント」から、PDFの頁・引用・知識番号・分類・指摘内容・対応状態を記録できる。PDFの版はURLと取得時のSHA-256で識別する（取得できない場合は未確認と表示）。コメントは科目ごとにブラウザ内に保存し、JSONの書き出し・読み込みで受け渡す。自動でGitHubへ送信・公開されるものではない。PDF選択機能は外部の固定版PDF.jsを利用し、読み込み不可時には標準PDFビューアと手入力に切り替える。未公開科目にも構成等の指摘を記録できる。

## 原稿のビルド

`bash scripts/build-pdf.sh COURSE_ID` で pLaTeX → dvipdfmx により `build/COURSE_ID.pdf` を生成する。

## PDF制作・再ビルドの実行手順（必須・新規チャットでも適用）

[詳細な必須手順](OPERATIONS.md#pdf制作再ビルドの実行手順必須新規チャットでも適用) を実作業時に確認する。

## Lean形式検証：VSCodeターミナル用コマンドの必須規約

[固定コミット・PowerShell提出形式](OPERATIONS.md#lean形式検証vscodeターミナル用コマンドの必須規約) を提出時に確認する。
