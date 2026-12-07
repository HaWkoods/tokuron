# 第一次本文改訂確認版の公開記録（2026-12-07 JST）

ユーザーの「pdfの修正を一旦反映」指示により、全7科目の改訂確認版を別ディレクトリ `docs/pdf-revised/` に公開。正式原稿・正式台帳・Lean・旧公開PDFおよび旧A4組版確認版は変更しない。完成版とせず、執筆中・参照照合未完と明示。

全7件のActions artifactを取得し、各PDFのgit blobと候補原稿blobを照合。A4縦、置換文字・ページ外単語なし。CAL2は今回全28頁の縮小画像を確認。他6科目は各改訂記録の全頁検査済みPDFと同一blob。既知のフォントサイズ代替警告、TOPのUnderfull 1件、最終頁の配置課題は維持。数学的査読、先行・後続科目の知識ID参照の完全照合、必要なLean再検証、標準30–60頁は未完了。

[配置用Actions run 47755818469](https://github.com/HaWkoods/tokuron/actions/runs/47755818469) 成功、7PDFの公開パスのblob再取得・一致を確認。再ビルドせず同一バイナリを配置。

|科目|A4頁数|PDF blob|
|---|---:|---|
|CAL1|29|`59ba94d5da083c51a1fb92b81d63180bada67d17`|
|LIN1|28|`19dc0a9162a9c8360698de0888edc18105af1115`|
|SET|24|`b4567ce41316331115e34b7a1aaa541ee2040ccb`|
|CAL2|28|`c33c0f573a5903deb1be9f49dff8a72d84272f61`|
|LIN2|27|`3b6bd9858e625f404aebe3bad1d147fc62d905e6`|
|TOP|23|`aa7877d0a000b5f0b6432b40978d361a924134c9`|
|GRP|21|`9c11fb8b903a835e4ac65e2fc2cc3d1cf28e8f39`|

READMEと閲覧サイトの科目別リンク・実ページ数を同期。正式版は保持。
