# AT1 制作計画・先行調査（2026-12-12）
第5学期、全15回。前提：TOP、GRP、RING。圏論Ⅰ・多様体論Ⅱ・複素解析学Ⅱ等の同時開講知識を使わない。40–50頁を目標、30頁未満は部分稿として扱う。
1. ホモトピー・変形収縮
2. 道・端点固定ホモトピー
3. 基本群
4. 基点変更・誘導写像・積
5. 被覆写像
6. 道とホモトピーの持ち上げ
7. 円周・回転数
8. 基本群の応用
9. 自由群・自由積・表示
10. van Kampenの定理
11. グラフ・球面
12. 胞体の貼り合わせ・曲面
13. 被覆の持ち上げ判定・モノドロミー
14. 普遍被覆・分類
15. 正規被覆・射影空間・レンズ空間
各回：定義・主要結果・論証・例・問。ホモロジーはAT2に委ねる。

Google Drive実本文：John M. Lee, Introduction to Topological Manifolds, 2nd ed., Springer 2011, Ch.7 Thm.7.11–Cor.7.12（道の積）、Ch.8 Thm.8.3–8.4, Cor.8.6（持ち上げ・円周）、Ch.11 Thm.11.12–11.15（一般の持ち上げ）、Ch.12 Thm.12.4–12.6（被覆変換群）を確認。Ch.10の該当節は追加精読予定。非公開リンク・原本は公開しない。
Mathlib固定版 fc4f59e577feb1a4956671bc04ac18aaaf8cd842（Lean v4.36.0）。
- Topology/Homotopy/Path.lean blob 87b684d06e77c6cea72bdb8634701424a45111f8: Path.Homotopy, refl/symm/trans/hcomp/reparam/map, Path.Homotopic.equivalence（端点固定・貼り合わせ・再パラメータ化）。
- AlgebraicTopology/FundamentalGroupoid/Basic.lean blob 1e485ac8851e5c887184127edf75166ef1b5d4a0: Path.Homotopic.refl_trans/trans_refl/trans_symm/trans_assoc とその構成。
- AlgebraicTopology/FundamentalGroupoid/FundamentalGroup.lean blob 128614b1fde9661d8dda25001e5f3fb84324cdee: fundamentalGroupMulEquivOfPath, map, mul_def（積は本文の道の順と逆、逆元で対応可能）。
- Topology/Covering/Basic.lean blob a9726164484127b14067ba43ac497914845b1848: IsEvenlyCovered, IsCoveringMap, eq_of_comp_eq, isQuotientMap。Mathlibは空ファイバーを許すため本文の全射条件を別途課す。
先行開発Lean 6宣言。実行環境にlean/lakeなし。未実行・未公理監査。全形式化、全依存照合、独立査読は未完。先行台帳の索引ではTOP226、GRP135、RING263項目、個別の参照は今後照合する。
