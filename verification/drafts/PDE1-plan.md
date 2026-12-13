# PDE1 偏微分方程式論Ⅰ 制作計画
全15回。CURRICULUM.mdの古典解・変数分離・Fourier級数による熱・波動・Laplace方程式に従う。前提 CAL2, ODE2, ANA1（ANA1台帳は索引に未登録、固有の未確認知識は前提としない）。Riemann積分・常微分方程式・多変数微分を用い、Fourier級数は第4–6回で導入する。Fourier変換、Lebesgue積分、Sobolev空間、分布解は用いない。
1 PDEの分類・古典解・初期境界条件
2 一階線形方程式と特性曲線
3 二階方程式の標準形と波動方程式
4 Fourier係数と直交性
5 Fejer核とFourier級数の一意性
6 区間の正弦・余弦展開と項別微分
7 熱方程式の導出と変数分離
8 熱方程式の最大値原理・一意性
9 周期熱方程式と平滑化・非斉次問題
10 全直線の波動方程式・伝播
11 有限区間の波動方程式・振動モード
12 エネルギー法・非斉次波動方程式
13 Laplace方程式・最大値原理・平均値性
14 円板のDirichlet問題・Poisson核
15 長方形のDirichlet問題・Poisson方程式・総括
## 実資料
Stein–Shakarchi, Fourier Analysis: An Introduction, Princeton 2003, 第1章§1（弦・変数分離）§2（熱・円板Dirichlet）、第2章§2 Cor.2.4（部分積分、絶対一様収束）、§5 Thm.5.2/Cor.5.3–4（Fejer平均・一意性）、§1 Example 5（Poisson核）、第4章§4（周期熱方程式）の本文をDriveから取得。Taylor PDE IIは上級巻であるため主資料にしない。Brezis第10章の目次は確認したが弱解理論を本科目に導入しない。
## 固定Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
- Analysis/Fourier/AddCircle.lean 4476cb403d6c75d0c325163dcedf3ffa551cf2f5: fourier_coe_apply, orthonormal_fourier, fourierCoeff_eq_intervalIntegral, fourierCoeff.add（Haar/Lebesgue積分の型のため古典Riemann版は本文内で直接証明）
- Analysis/Calculus/UniformLimitsDeriv.lean 7512df9710a3cffc384e1aadf1a527275e932fc7: hasFDerivAt_of_tendstoLocallyUniformlyOn, hasFDerivAt_of_tendstoUniformlyOn（局所一様導関数収束、本文は一変数断面で積分を用いる）
- Analysis/Calculus/Deriv/Comp.lean 3d6cb1a2031a8745b122acae3c3b9b7ddcb4a73f: HasDerivWithinAt.scomp（特性曲線・合成微分）
- Analysis/Calculus/LocalExtr/Basic.lean 41e30c219d37fe183e148609a101b8d9692a18d6: IsLocalMaxOn.hasFDerivWithinAt_nonpos, IsLocalMax.hasDerivAt_eq_zero（極値での一方向微分）
- Analysis/Calculus/Deriv/MeanValue.lean b6d4e325c07c622589dda35dea943edd4b5e8f19: exists_deriv_eq_slope, monotoneOn_of_deriv_nonneg
- MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean 259ac3c838379787b30d98dad0cc276cb1d04752: integral_mul_deriv_eq_deriv_mul_of_hasDerivAt（部分積分、形式版はLebesgue）
直接対応は基礎補題まで。PDE全体の定理の直接対応は未特定。古典解の独自証明を使用。先行補助Leanは未実行。全項目形式化・意味照合・独立査読は未完。

## 追加の実ソース照合・前提知識
Mathlib AddCircle.lean の hasSum_sq_fourierCoeffOn, tsum_sq_fourierCoeffOn（L²・Lebesgue版のParseval）、fourierCoeff_tsum_fourier_smul（絶対収束級数の係数抽出）を実本文で取得。第5回はFejérの定理と有限次元直交性からRiemann版を証明するため、L²の定理を読者の前提としない。Stein–Shakarchi 第4章§4 pp.119–120 の周期熱核と畳み込みの本文を追加確認。CAL2実台帳の CAL2-T-3.1（置換積分と部分積分）、CAL2-T-7.2（連鎖律）、CAL2-T-8.5（極値の必要条件と二次判定）、CAL2-P-8.12（二階連鎖律）を確認し、回別参照候補を登録した。全項目の仮定・依存監査は未完。初回組版は題名のU+2160により失敗し、ASCII Iへ変更。第11回の速度項収束証明を整理、修正版原稿4a1805dfcb45111dae56cec462e24dc35c68fa6f、run 48997881474。
