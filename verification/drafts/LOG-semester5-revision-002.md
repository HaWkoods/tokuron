# LOG 横断精査後の第2稿増補記録（2026-12-13）
基点 main ed6647864fe7670b5df5d27b6833d1c7acd807f1。第10–14回に9項目追加：W-10.14,15（全称導出木・仮定解消）、W-11.14（新定数置換と捕獲）、P-12.13（証人公理の保守性）、W-12.14（二段階の証人追加）、P-13.15（閉項を定数で表示）、W-13.16（全称文の反例）、W-14.12（完全性依存図）、Q-14.13（開式の反例と閉文）。旧206 ID維持、全215項目・50問。既存の規則・定理番号・講義順序を維持。原稿 ba9782902a74155ee1b9d8aaaa73426c23f7fccc、台帳4943a5c069fd903183f2f4eaf9437d71c2656716、索引a2375ffaee3eeafc602177944b18916fa1861ec9。全16原稿blobと台帳の一致・ID重複0・追加項目の原稿開始行を読み戻し確認。
## 資料照合
Google Drive の D. Marker, An Invitation to Mathematical Logic (2024, corrected 2025), Ch.3 pp.43–52（有限文脈の推論規則）、Ch.4 pp.53–60（完全性、証人性、定数による標準構造、真理補題、証人公理追加の保守性、反復、極大化）の実本文を再確認。Markerは否定・選言・存在量化を基本とするが本稿は偽・含意・全称量化を基本とする。Markerは定数の商を用いるため、閉項の商を用いる本稿との接続をP-13.15で証明。P-12.13は既存P-12.2とP-11.4から導き、モデル存在・完全性に依存させない。Schütteは既存参考文献だが今回の増補の該当箇所の再照合は未実施。
Mathlib固定版 fc4f59e577feb1a4956671bc04ac18aaaf8cd842：ModelTheory/Semantics.lean（d682194262f2de65285dd46c07e62f8d13eb6617）realize_imp, realize_not, realize_all の定式化、ModelTheory/Satisfiability.lean（c5bcf012098e42fd3bf86b5f0c1d236a8380d1a9）models_iff_not_satisfiable と isSatisfiable_iff_isFinitelySatisfiable の実証明を確認。後者は超積による意味論的コンパクト性であり、構文的Henkin証明とは別。自然演繹の固有変数条件・証明木・証人追加・真理補題・構文的完全性の直接対応は未特定。先行開発コード verification/drafts/LOG-henkin-revision-development.lean（319eb381b967ad2e128f016ece4a38f6027283ec）は意味論的反例モデルとコンパクト性の2宣言のみ、未実行。lean/lakeはPATHにない。全対象形式化・実行・公理監査・独立査読・意味依存監査は未完。
## 組版
隔離候補ビルド 7e5d3203aacafb8083ac9cf3fe341f799850bc2e、run 49064523329 の起動・実行中を確認。公開版を変更しない。候補取得・全頁検査未完。

## PDF検査
run 49064523329 成功、artifact 16655835352、ZIP SHA256 35fc6d5a13301669badc92a5679475285891203dcfe15735252d32f8c0751e69、PDF blob 8746c0a5de8187faaa1e5a2960167218e047fb56（350162 bytes）をZIPから再計算し一致。A4縦35頁、しおり15、空頁0、ページ外文字ブロック0、全フォント埋込、ビルド時Overfull・欠字・未解決参照なし。全35頁縮小概観を目視。最終頁は参考文献のみ、本文欠落なし。逐字査読・形式検証・独立査読・意味依存監査未完。公開は確認版として扱う。
