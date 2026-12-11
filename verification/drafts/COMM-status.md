# 可換環論 COMM 制作状況

2026-12-12 JST：全15回の初稿候補を制作し、85項目を増補。計242項目、A4 32頁、定理45・例題45・問45。公開前の確認版。

- 作業ブランチ：draft/comm-001
- 原稿固定コミット：35eada2fe3e5057c5ba4b07f267cc6fd7627733f
- [原稿](https://github.com/HaWkoods/tokuron/tree/draft/comm-001/lectures/COMM)
- [知識台帳](https://github.com/HaWkoods/tokuron/blob/draft/comm-001/registry/knowledge/COMM.json)
- [制作・出典・検査記録](https://github.com/HaWkoods/tokuron/blob/draft/comm-001/verification/drafts/COMM-source-review.md)
- [確認用PDF](https://github.com/HaWkoods/tokuron/blob/draft/comm-001/verification/pdf-candidates/COMM-draft-001.pdf) blob ba7623c3c56762985e1b209d627d91ffe68e407c
- [組版成功記録](https://github.com/HaWkoods/tokuron/actions/runs/48856277103)

先行Mathlibと参考文献本文を確認。個別の意味照合、Lean実行・全対象対応、独立査読は未完。正式完成・公開状態には変更していない。

## 初稿精査（2026-12-12）

[精査・改訂および後続科目接続計画](https://github.com/HaWkoods/tokuron/blob/draft/comm-001/verification/drafts/COMM-audit-2026-12-12.md)（commit 1f973d5a5a3dce53f6896aa5a3b344141a342286、blob c0cf9d519d3b30df2182c001d5d4cd8b35d31020）。修正指示A01–A11、優先増補P1（局所化と貼り合わせ、平坦性、完備化、高さ・正則局所環、分数イデアル）およびP2（going-down、一般加群の随伴素イデアル、超越次数等）を記録。原稿・台帳・PDFは変更していない。独立査読・全形式検証は未完。次稿の改訂着手時はこの精査記録から開始する。

## 第2稿（2026-12-12）

精査に基づき修正・優先増補を実施。全15回、A4 39頁、281項目（+39）、定理55、例題51、問49。既存242 ID維持。原稿固定コミット 35c86dc914673655bbdf3b283e46cc536a47e3b8。台帳 blob 7e4c7dcbc31f06803892e928d4a6ce5c3e49287d。

- [第2稿PDF](https://github.com/HaWkoods/tokuron/blob/draft/comm-001/verification/pdf-candidates/COMM-revision-002.pdf) blob 549563e8c4a59cd3dd311af46c48edd26c8b00ee
- [改訂・検査記録](https://github.com/HaWkoods/tokuron/blob/draft/comm-001/verification/drafts/COMM-revision-002.md)
- [組版成功記録](https://github.com/HaWkoods/tokuron/actions/runs/48861298756)

初稿PDF・台帳を保存。A11全暗黙依存・形式検証・独立査読は未完。Going-downと超越次数は後続科目に委ねる。正式完成・公開状態は未変更。

## 定理名の表記改訂（2026-12-12）

新規規約に基づく名称修正を原稿 commit 0b0d441fbc27da3b587122e54e6fddf1ad2d79ec と台帳 commit 0d5c44a1c89adc02ad6b7ec158aae65782f06cef に保存。5定理等と問1件、参照を改訂。281知識IDと数学的主張を保持。[横断点検記録](../theorem-name-status-2026-12-12.md)。[候補組版 run 48865905875](https://github.com/HaWkoods/tokuron/actions/runs/48865905875) は最新確認時実行中、改訂後PDF検査未完。第2稿のPDFは引き続き保持する。

## 定理名修正版の公開

Actions再実行成功、A4 39頁・281項目、PDF blob f920f6623c60c29227ad2afe6ee4229d7dbfd7ec。docs/pdf-revised/COMM.pdf に改訂確認版として掲載。詳細は COMM-pdf-revision-003.md。正式完成条件未充足。
