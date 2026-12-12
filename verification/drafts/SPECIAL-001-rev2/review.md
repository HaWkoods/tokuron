# SPECIAL-001 第2稿 精査・増補記録（2026-12-13）

## 固定版・実作業
- 対象: 旧PDF `docs/pdf-special/Nonlinear_integral_functionals.pdf`（blob `edcc7e7d23cca6fb4509ca17dce8aa7a5664a6b0`）。ローカル原本の hash-object は一致。旧版のTeXソースを使用した。旧版本文・15回の主題・既存の番号付き項目98件を維持し、63件増補。総161件、演習35問。
- 制作規約確認時の main: `0d98953c135d40f18733739c8b511f29221ecdeb`。特別講義は通常の学期別カリキュラムから独立。
- 新版: A4縦11pt、全15回、34ページ。PDF blob `db8fc518e892cecb18b65a6f0e6dc6e58dd5ff5e`、SHA-256 `b3f5ce11e458065bea6f9f1e2a99d4fcbd3975c8224e3f064ff70fca6a132df3`、386350 bytes。旧版を残す。
- 原稿: `verification/drafts/SPECIAL-001-rev2/main.tex`、講義回別15ファイル、参考文献ファイル。再現手順: 当該ディレクトリで `platex -interaction=nonstopmode -halt-on-error main.tex` を参照安定まで3回、`dvipdfmx -f ptex-haranoaji.map -o SPECIAL-001-rev2.pdf main.dvi`。全頁レンダリングの縮小一覧を目視し、目次、章節、数式、改頁を点検。最終ログにTeXエラー・未解決参照・Overfull・missing characterなし。全フォント埋込。非致命的なUnderfull・字体サイズ置換等の警告はあり得る。旧版PDFの差し替え・削除なし。
- 台帳: `registry/knowledge/SPECIAL-001.json`。旧番号・種類・表題の全一致をプログラムで確認。ID重複なし。補題 L、注意 R を追加コードとして区別（通常規約にない項目種別を記録するための特別講義内の暫定コード）。番号付き項目と原稿の対応を記録。証明有無は機械的候補であり完全な意味照合ではない。すべて未独立査読。

## 精査の修正
- 第1回: 問1.5の二つの正測度集合の存在を明記。単一測度によるノルム表示の必要十分条件を有限原子の場合まで確定。測度の等価性と重み付きL1同型を追加。
- 第2–4回: 最適重みの一意性の有限ノルム条件、Hölderの等号条件、正重みへの制限、符号条件、罰則の最小性、Fréchet剰余評価を追加。
- 第5–7回: Mazur写像の有界集合上一様同相と全空間での非一様性の区別。重み族の分離条件から完備性を導出（可算被覆、切断合成重み）。L1双対性と正値順序連続汎関数の積分表示を証明。L^r収束からa.e.収束部分列の選択も明記。
- 第8回: Fenchel–Moreauの分離係数ゼロの場合の論証を補強。定理8.8は単調凸・下から連続な汎関数を有限正測度族と最小罰則によって回復する定理（局所L1上の双対性から証明）。定理名は記述的なものであり独創性・新規性の主張ではない。
- 第9回: 弱下半連続性、重み付き冪の共役、定理9.12（台の加法性と局所有限性を追加した非負凸積分汎関数の局所表現）を増補。各有理数高さの測度のRadon–Nikodym密度を共通零集合の外で凸関数へ延長する。
- 第10回: 双対写像の定量的単調性、Bregman距離の下界と全1<p<∞での一様凸性。
- 第11–12回: Orlicz心・大域的Δ2条件と閉包、相補関数の端点挙動の証明、場所に依存するOrlicz型ノルムの比較と完備性。
- 第13回: 定義13.1から完備性の仮定を外し系13.4で導出する。Fatou性の欠如の反例。p凸化と一般化Mazur写像。
- 第14–15回: 層状積分の記述を「重みなしの高さ積分」に限定し明確化。変分問題の誤差評価と分布関数による表示、正斉次汎関数と罰則ゼロの関係。既存の近年研究は概説のまま保持。新規性・網羅性は主張しない。

## 参照・未完項目
- Google Drive: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), Ch. 4, Theorems 4.6–4.8（実本文のHölder、Minkowski、Fischer–Rieszを確認）。Bauschke–Combettes, Convex Analysis and Monotone Operator Theory in Hilbert Spaces, 2nd ed., Ch. 13 §13.3（共役・下半連続性とアフィン下界の本文を確認）。Hilbert空間での参照をBanach空間の定理の直接の証明とみなさず、原稿の分離定理による証明を維持。非公開ファイル・共有リンクは掲載しない。
- Mathlib 固定参照: v4.19.0 commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`。`Mathlib/Analysis/MeanInequalities.lean` の `Real.young_inequality_of_nonneg`（HolderConjugate、幾何平均と算術平均の不等式を使用）、`Mathlib/MeasureTheory/Function/LpSeminorm/CompareExp.lean` の `MemLp.mul`（HolderTriple、MemLp.smulを使用）、`Mathlib/MeasureTheory/Function/LpSeminorm/TriangleInequality.lean` の `eLpNorm_add_le`（AEStronglyMeasurable、1≤p、有限指数eLpNorm'の評価と無限指数の場合分け）、`Mathlib/MeasureTheory/Function/LpSpace/Complete.lean` の `ae_tendsto_of_cauchy_eLpNorm`、`cauchy_complete_eLpNorm`（CompleteSpace、Cauchy列とa.e.極限の構成）をソース確認。本文の重み族からの別証明や新規一般化に対する形式的対応の証明ではない。固定版は今回参照用に選択したもので、ユーザー環境での実行版一致は未確認。
- 現行参考文献の2024年文献（Lorist–Nieraeth, Bùi–Combettes）および2026年Evgeniev arXiv:2612.11621の書誌・要旨を再確認。近年の論文の全定理・全文照合は未完。
- Lean実行環境: `which lean` に結果なし。全項目の先行形式化・実行・公理監査は未完。独立数学査読・知識IDごとの全依存監査・全Mathlib対応・参考文献全精読も未完。今回の確認版は正式完成版ではない。追加定理は数学的な自己点検を行ったが、機械検証済みと表示しない。
- 次工程: 個別定理のMathlib照合・Leanコード構成と実行、独立査読、台帳の意味・依存照合。
