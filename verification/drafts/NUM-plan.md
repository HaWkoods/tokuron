# NUM 数値解析学 — 制作計画（応用・Mathematica実習重視）
学部3年次前期・全15回。前提科目 CAL2, LIN2, ODE2, ANA1（カリキュラム）。CAL2, LIN2, ODE2の実台帳を取得、ANA1台帳は404・索引にも未登録。従ってANA1固有の未確立知識を前提とせず、必要な結果を先行科目で確認するか本文内で導入する。先行知識：CAL2-D-1.3, CAL2-D-1.6, CAL2-T-1.7（Riemann和）；CAL2-D-6.1, CAL2-P-6.2（作用素ノルム）；CAL2-T-7.5, CAL2-T-8.3（平均値評価、Taylor）；CAL2-P-9.2（縮小写像）；LIN2-D-4.1, LIN2-T-10.6, LIN2-C-10.7（固有値、Gram–Schmidt、直交座標）；ODE2-C-1.4（有限時間Lipschitz依存性）。CAL1の微分法はCAL2の前提。
## 講義
1 Mathematica入門・浮動小数点・桁落ち
2 誤差・条件数・残差・安定性
3 二分法と不動点反復
4 Newton法・連立非線形方程式
5 線形系・Gauss消去・ピボット選択
6 反復法・Jacobi法・Gauss–Seidel法
7 最小二乗法・QR分解・データ近似
8 固有値の数値計算・べき乗法
9 多項式補間・Lagrange補間・誤差
10 区分補間・Chebyshev節点・Runge現象
11 数値微分・丸め誤差と打切り誤差
12 数値積分・台形則・Simpson則・誤差制御
13 Euler法・収束と刻み幅
14 Runge–Kutta法・安定性・硬い方程式
15 総合応用：境界値問題の差分化・誤差評価
各回に「応用問題→定式化→アルゴリズム→誤差評価→Mathematica自作実装→組込み関数との比較→実習課題」。PDFにコードと記法の説明、別途同一コードの .wl ファイルを保存。正確な実数演算での定理と有限精度の実験を明確に区別。WorkingPrecisionを設定するだけで機械精度入力が高精度にならない。N[exact,p]を先に使う。組込み関数の結果は厳密誤差保証ではない。実行不能時は未実行と記載し、数値結果を実測と偽らない。Mathematicaライセンスなしでも数学部分を学べる構成。
## 実資料
Google Drive: J. Nocedal and S. J. Wright, Numerical Optimization, Springer 1999, §2.2（Q収束次数の説明）、§10.1（線形最小二乗と正規方程式・QR・条件数）の本文を取得。専用数値解析教科書の検索では適切な資料を特定できなかったため、公開教科書 T. A. Driscoll and R. J. Braun, Fundamentals of Numerical Computation, https://fncbook.com/ の conditioning, newton, euler の本文も確認。新規例・Mathematicaコードは独自作成。
Wolfram公式ドキュメント: DoingComputationsInNotebooks, NumericalCalculations, WorkingPrecision, FindRoot, LinearSolve, LeastSquares, QRDecomposition, Interpolation, NDSolveValue。Shift+Enterで評価、記号計算と数値計算、精度設定、組込み関数の入出力を確認。
## 固定Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
- Analysis/Calculus/MeanValue.lean 0dccf1ae8a45c38532612014cb7ba6fa7ff088ff: norm_image_sub_le_of_norm_deriv_le_segment, Convex.norm_image_sub_le_of_norm_fderiv_le（誤差・Lipschitz）
- Analysis/Calculus/Taylor.lean c91c06ba6c5236f71db8930757e013748983b760: taylor_mean_remainder_lagrange, taylor_mean_remainder_bound（Newton・差分・積分・Eulerの誤差の基礎）
- Analysis/Calculus/Deriv/MeanValue.lean b6d4e325c07c622589dda35dea943edd4b5e8f19: exists_deriv_eq_slope
- Topology/MetricSpace/Contracting.lean ed463bfd9509f8efe7ceb31ecfb0d3d5b3cedea6: ContractingWith, exists_fixedPoint', apriori_edist_iterate_efixedPoint_le', tendsto_iterate_efixedPoint'
- LinearAlgebra/Lagrange.lean 6f11df7290501d52e737b6dc09f8d4313bc64864: Lagrange.interpolate, eval_interpolate_at_node, degree_interpolate_lt, eq_interpolate_of_eval_eq
- LinearAlgebra/Matrix/NonsingularInverse.lean 5185256c736d1145d6b20f2fcab00a2a70fd8177: Matrix.nonsing_inv_eq_ringInverse, mulVec_surjective_iff_exists_right_inverse
- MeasureTheory/Integral/IntervalIntegral/Basic.lean 5e5d05fe510fb5e6cd2fdf466caa6ae2b98d44d3: intervalIntegral.norm_integral_le_of_norm_le_const（Lebesgue版のため本文ではRiemann積分の先行知識を利用）
- Analysis/ODE/PicardLindelof.lean 7008112a2647d5106878a5e61368e47094068ad5: IsPicardLindelof, exists_eq_forall_mem_Icc_eq_picard（解の存在の背景。数値解法の直接検証ではない）
上記は基礎補題・対応候補。浮動小数点モデル、各具体アルゴリズム、丸め誤差・収束次数の全体に直接対応する宣言はまだ特定していない。Lean先行補助コードは未実行（lean/lakeなし）、Wolframカーネルも現環境になし。全項目意味照合・実行検証は未完。
