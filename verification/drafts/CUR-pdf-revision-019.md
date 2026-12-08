# CUR 検証019後の原稿改訂候補

- 原稿固定コミット 9ab26c6d41d183340609732e6067f4f96ecae7e6。旧原稿 d64c6bcce57a490466b457f89ec46bc18a30abd0、実行成功の開発コード d5734c74f455791b88727929d8e110fb62c0e63b（567監査、終了0）。旧公開PDF be091f8dddfa2f6d500a19b8bb52183308f092ad を維持する。
- 全15回、200項目、30問、既存ID・版面・字級・行間を維持。Leanの内部表現は本文に記さない。
- 第5回: p5_2_interval_linear_exists_unique、linear_compact_unique、linear_glue_intervals と照合し線形系の区間全体への延長・接合を明記。第12回: graphArea_firstVariation_gradient、graphFlux_integrationByParts、t12_12_local_graph_firstVariation、t12_12_local_graph_stationary に基づき法線の向き、近傍の滑らかさ、差商の一様収束、部分積分を明記。第14回: 共形計量公式の誤った参照と縮約説明を訂正（p14_4_conformal_products は代数部分のみ、実際の微分公式は未形式化）。第15回: smoothFamily_firstVariation_local、t15_4_actual_geodesic_stationary、t15_4_actual_chart_stationary_implies_geodesic、p15_9_actual_chart_minimum と比較し、固定端点変分のコンパクト性、混合微分、端点の扱い、再パラメータ化を明確化。単一座標を越えた逆向きは未形式化であり、原稿の一般性を落とさない。
- 参考資料: Google Drive提供 Lee, Introduction to Riemannian Manifolds と Shurman, Calculus and Analysis in Euclidean Space の本文を取得。既存参考文献欄を維持。今回の変更は主に現行原稿と検証019コードの比較および数学的確認に基づく。
- 台帳更新 CUR-P-5.2, CUR-T-12.12, CUR-P-14.4, CUR-T-15.4, CUR-P-15.9。変更対象以外の全項目の独立査読・先行科目参照照合は未完了。形式検証の成功は全105対象の意味一致を意味しない。旧公開版を維持し、既設 Build CUR draft PDF で候補PDFを生成する。正式公開しない。

## PDF生成と組版検査

- GitHub Actions 48030350103 / job 147353459594 は成功。artifact 16153573289 のPDFを取得し、Git blob SHA 9f803f61817d60fe314cd520e76db4b57d565083 が main の候補PDFと一致。A4（595.28×841.89pt）、34頁、全フォント埋め込み。全34頁の縮小一覧および修正箇所10・27・30・32・33頁を140dpiで目視。目次15項目、未解決参照・Overfull・欠落文字・コンパイルエラーなし。従来のフォントサイズ代替警告は残る。
- 全15回の台帳200件について原稿の行範囲から抽出した全文・blobを照合し全件一致、ID重複0、問30件。これは原稿との文字列照合であり、全105形式検証対象の意味照合ではない。
- 候補PDFは verification/pdf-candidates/CUR.pdf に保存済み。旧閲覧サイト掲載PDF be091f8dddfa2f6d500a19b8bb52183308f092ad は不変。数学査読と意味照合の残作業により正式完成・公開判定は保留。

## 改訂確認版の閲覧用公開（2026-12-08）

- ユーザーの明示的な公開指示を受け、検査済み候補PDFと同一のblob 9f803f61817d60fe314cd520e76db4b57d565083 を docs/pdf-revised/CUR.pdf に反映する。A4・34頁・全15回、200項目・30問。旧版はGit履歴に保存する。
- 原稿・PDFの内容を変更せず、README・公開サイト・知識台帳を同期する。正式完成版ではなく執筆中の改訂確認版として公開し、全105対象の意味照合・独立数学査読の未完了を明示する。Lean検証019は旧固定原稿に対する開発版の実行成功であり、新版全体の検証完了とはしない。
