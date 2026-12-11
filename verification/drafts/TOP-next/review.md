# 位相空間論 第3稿増補確認候補（2026-12-11）

## 範囲・版管理
- README 640b482f70742870ae11de3fe866b94e68f40601、AGENTS e4ade2bc44262010ccd97cb5b0c4a456ce3c7611 を確認。第2稿原稿 850c8e80d9a9277402fbaf20810511242ff303fc、台帳 8ec98420c1d0e811903b7d05f8d91452625ecb80 を基準とする。
- 新候補原稿 `verification/drafts/TOP-next/main.tex` blob 1da2be7b4038b36b52509f6f5a4914435f5d06aa。全15回を維持し、既存145件のID・番号・命題本文を保持、新規81件（定義19、命題27、定理21、系4、例2、問8）を追加し全226件。各講義末尾の発展事項として増補する方式を採用し、相対位相を先に扱うため貼り合わせ等は第6回末尾に配置。候補知識台帳 `knowledge.json` に全番号・名称・本文・証明・原稿blob・行範囲を同期。明示的な内部参照103件の存在と前方参照なしを確認。旧正式版・第2稿公開確認版・正本台帳は変更しない。
- 第1回: 等長・Lipschitz・一様連続・集合までの距離。第4回: 集積点・導集合・孤立点・台の演算。第6回: 貼り合わせ・局所同相・零延長。第7〜8回: 初期位相、終位相、可算積の距離化、直和。第9回: Lindelöf、集積点の点列判定、Gδ/Fσ、ネット。第10回: 正則Lindelöfの正規性、導集合の閉性、開商写像、稠密集合上の一致、Urysohn、Tietze、完全正則性、距離化。第11回: 局所・相対・σコンパクト性、尽大列、コンパクト台の関数、一点コンパクト化、真写像、集積点。第12回: 局所有限、細分、パラコンパクト性、連続な1の分割、閉グラフ。第13回: Lebesgue数、コンパクト集合の一様近傍、Cauchy列保存、延長、完備化、完全距離化可能性。第14回: 道連結成分、局所連結・局所道連結、Euclid空間の連結開集合、局所定数写像。
- 前回監査で確認した MAN1-P-1.4, MAN1-C-1.5, MAN1-P-1.6, MAN1-D-5.1, MAN1-P-5.2, MAN1-T-5.3, MAN1-D-5.5, MAN1-P-5.10, MAN1-P-6.3, CX1-L-6.3, CX1-L-10.4, CX1-T-12.4, CX1-C-12.6, FA1-T-2.7 に対応する一般位相の基盤を整備。後続原稿の改訂と参照差替えは未実施。滑らかな1の分割はMAN1に残す。

## 参考資料と先行形式化
- Google Drive 提供 Rafael López, Point-Set Topology: A Working Textbook, Springer 2024, §2.7.7（初期位相の一写像の場合）、§5.2 Theorem 5.2.5（貼り合わせ）の本文を確認。任意族・有限閉被覆への一般化を採用。
- 同 Glen E. Bredon, Topology and Geometry, Springer 1993, Chapter I §7.12–13（真写像）、§9.10–11（距離化・Lebesgue数）、§9の完備化の演習、§10.4（Tietze）、§12.2–3, 12.7–8（局所有限、パラコンパクト、1の分割）、連結性節の局所連結の演習を確認。一般的構成は原稿の既習事項に合わせて独自に展開。
- Mathlib固定版 fc4f59e577feb1a4956671bc04ac18aaaf8cd842（Lean 4.36.0）。取得したソースのうち特に以下を照合：
  - Mathlib/Topology/UrysohnsLemma.lean (3d8d8414f54e64faf3b4906c6047fe214a5411c8) L158以降, L322以降, L529以降: Urysohnの構成、局所コンパクト空間のコンパクト台関数。
  - Mathlib/Topology/TietzeExtension.lean (03a0e16945b4e49c21af7bbadc13067579fa13c3) L69, L225以降, L518: 残差を2/3に縮める反復・実数値拡張。人間向けには実数のCauchy収束と明示的な誤差評価を使用する。
  - Mathlib/Topology/Defs/Filter.lean (512710f0fce3b832368644339f88babd34c86e82) L313–327: WeaklyLocallyCompactSpace と LocallyCompactSpace。原稿の局所コンパクト性は前者で、Hausdorff下でコンパクト近傍基を証明する。
  - Mathlib/Topology/Compactness/LocallyCompact.lean (49c9368b6696051a22d9fd7dcd838c4d80d0b3db) L62以降、SigmaCompact.lean (31629b1f9b0dbe5787dfb262e16d456d84a7fd59): コンパクト集合を内部に含む拡大・可算コンパクト被覆。
  - Mathlib/Topology/LocallyFinite.lean (36182a56807c81f0961aab94fa27f137420c860d) の LocallyFinite, closure, closure_iUnion, isClosed_iUnion。
  - Mathlib/Topology/Compactness/Paracompact.lean (39aa11c77946f25f09f44abb4fa35a371846e6b0) L62以降, L285–299: 開細分、局所コンパクトσコンパクト空間、正規性。
  - Mathlib/Topology/PartitionOfUnity.lean (c5af943d0bb31ff1f0cd52ac05c57f630a1bbb39) L380–430, L618–629: 二重縮小、隆起関数、従属1の分割。
  - Mathlib/Topology/Connected/LocallyConnected.lean (86df5788a7cf83ff83b75df73b92c4adead41d02) L34–69、PathConnected.lean (770ac1119407292c772007f8e847d9e4531ced9b) L291以降。
  - Mathlib/Topology/MetricSpace/Completion.lean (c52f2bd16e737889eca46cf3b3372f409f99e758) L44–79, L200–207: 距離の延長・等長性。本文ではCauchy列の同値類による自足的構成を採用。
- 先行Lean開発コード `development.lean` blob 8a0c80f39de2dccb26d6896fd9c0b13d66b66588 に対応する9宣言と公理監査コマンドを保存。今回環境では platex/dvipdfmx が実在、lean/lake はPATHにない。全81件の形式化、Lean実行、公理監査、項目ごとの完全な意味照合・独立査読は未完了。Mathlib未調査・404の個別ソースについて照合済みと扱わない。証明を含む確認候補であり検証済み・正式完成版とはしない。
- PDFは候補専用ビルドで作成し、公開PDFとは別領域に保持する。正式公開用ファイルの更新は今回の増補指示のみでは行わない。
