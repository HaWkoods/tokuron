# 確率論Ⅱ PRO2 — 制作計画 2026-12-13
確率論Ⅰは公開済み35頁236項目のため、続編の新規制作として扱う。開講は3年次前期（semester 5）、前提 PRO1・ANA2。全15回・A4 40〜55頁目安。測度・積分・RNの再証明を避け確率固有の議論を中心に置く。
1. 確率空間・事象の極限・ほとんど確実
2. 確率変数・分布・分布関数・分位点構成
3. 期待値と分布・モーメント・尾積分
4. 独立な事象・σ代数・確率変数（π–λ）
5. 積測度と独立な列・積分布・畳み込み（可算積の構成は必要範囲）
6. 条件付き期待値（RNによる存在・一意性）
7. 条件付き期待値の演算、塔の性質、Jensen、L²射影（Hilbert一般論を仮定せず）
8. 確率収束・概収束・L^p収束（p=1,2を中心）
9. 一様可積分性とL¹収束
10. Borel–Cantelliの補題・独立列
11. 弱大数法則・切断
12. Kolmogorov最大不等式・強大数法則（有限一次モーメントまで）
13. 分布収束・Portmanteau（実直線）・Slutsky
14. 特性関数・一意性・Lévy連続性定理（必要なFourier論を自足的に整備）
15. 中心極限定理・標準化・応用
各回例題1以上・問2以上。確率過程・martingaleの一般理論はPROCへ。特性関数の証明は同学期の他科目を前提としない。
## 第1単位の実資料
Durrett, Probability: Theory and Examples, Version 5 (2019), §1.1 pp.1–3 Theorem 1.1.1、§1.2 pp.10–12 Theorems 1.2.1–1.2.2、§1.3 pp.15–16 Theorems 1.3.1,1.3.4の実本文をGoogle Driveから取得。確率空間、離散モデル、分布関数の逆変換、可測性の生成族判定を照合。
Mathlib固定fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Lean4.36.0) の MeasureTheory/Measure/ProbabilityMeasure.lean, Measure/Typeclasses/Probability.lean (IsProbabilityMeasure, prob_compl_eq_one_sub, Measure.isProbabilityMeasure_map_iff), Measure/Map.lean (map_apply, map_map), Integral/Bochner/Basic.lean (integral_map_of_stronglyMeasurable, integral_map) の実定義・証明を確認。確率の値はMathlibでENNReal、人間向けは有限なので実数。Bochner積分の非可積分時0の規約を本文に持ち込まず可積分仮定を明記する。
ANA2実台帳と01,02,06,11.texの該当本文を照合（π–λ、有限測度一意性、測度の連続性、可測性判定、像測度と積分変換）。形式候補は第1単位に限定、lean,lakeはPATH上にないため未実行、platex,dvipdfmxはPATH上に存在。正式版ではない。
