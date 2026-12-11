# 定理名表記の既存原稿改訂（2026-12-12）

新規規約に基づき既刊22科目と制作中COMMを点検（22科目の台帳、ANA1は原稿15回の見出し）。全6科目の定理・命題・補題・系11件と関連する講義見出し・参照・演習名を改訂。名称のみ変更し、数学的主張・論証・知識IDを保持。日本語で定着した名称は維持。

## 既刊5科目の改訂候補

- 作業ブランチ：[draft/theorem-names-2026-12-12](https://github.com/HaWkoods/tokuron/tree/draft/theorem-names-2026-12-12)
- [名称対照・検査記録](https://github.com/HaWkoods/tokuron/blob/draft/theorem-names-2026-12-12/verification/drafts/theorem-name-review-2026-12-12.md)
- [確認用PDF 5冊](https://github.com/HaWkoods/tokuron/tree/draft/theorem-names-2026-12-12/verification/pdf-candidates/theorem-names-2026-12-12)
- 原稿固定 commit 69a5275179d7fbf0cdb4db8105876656c424b642、台帳・検査記録 commit bf64c3d45d54f45560a940415a9beff35b041cbe。
- Actions run 48865839894 成功、artifact 16565531452。CUR 34頁、MAN2 31頁、ODE2 34頁、ANA2 37頁、NT 31頁、合計167頁の縮小外観を確認。候補PDFのblob・台帳の原稿参照blobを照合。公開版未変更。

## COMM

- 原稿 commit 0b0d441fbc27da3b587122e54e6fddf1ad2d79ec、台帳 commit 0d5c44a1c89adc02ad6b7ec158aae65782f06cef、台帳 blob 5ce2f737606b5e329897a6cc0cb72d8937f25e61。
- 1.6 prime avoidance lemma、8.11 Krull intersection theorem、10.3 lying-over theorem、10.4 going-up theorem、10.5 incomparability theorem。問12.19および本文内参照も改訂。
- [組版run 48865905875](https://github.com/HaWkoods/tokuron/actions/runs/48865905875) は最新確認時 in_progress（Install TeX）。名称改訂後のPDFの生成成功・検査は未確認。旧第2稿PDFを保持。
- 既存の独立査読・形式検証・数学的意味照合は未完。名称修正のみで検証完了とは扱わない。

## 公開反映

既刊5科目について上記検査済み候補PDFと対応原稿・台帳を同一コミットで main の docs/pdf-revised/ に反映。既存正式版は保持。COMMは再組版・検査待ち。

## COMM 定理名修正版の公開反映

Actions run 48865905875 再実行成功。検査済み39頁PDF f920f6623c60c29227ad2afe6ee4229d7dbfd7ec を docs/pdf-revised/COMM.pdf に掲載。原稿・台帳・旧稿保持。詳細は drafts/COMM-pdf-revision-003.md。
