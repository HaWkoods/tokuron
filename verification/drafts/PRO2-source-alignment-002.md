# 第2制作単位以降の先行調査（2026-12-13）
Mathlib固定 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。実ソース確認：
- Probability/Independence/Basic.lean: iIndepSets, indepFun_iff_measure_inter_preimage_eq_mul, iIndepFun_iff_measure_inter_preimage_eq_mul（Kernelの特殊化）。
- MeasureTheory/Measure/Prod.lean: prod_apply, prod_prod（積測度）。
- MeasureTheory/Function/ConditionalExpectation/Basic.lean: setIntegral_condExp, integral_condExp（condExpL1から移送）。
- MeasureTheory/Function/ConvergenceInMeasure.lean: TendstoInMeasure, tendstoInMeasure_of_tendsto_Lp。
- MeasureTheory/Function/UniformIntegrable.lean: unifIntegrable_iff_tendsto（小集合上のノルムによる表現）。
- Probability/BorelCantelli.lean: measure_limsup_eq_one（条件付き期待値を介する証明。本稿は有限積による初等証明）。
- Probability/StrongLaw.lean: strong_law_ae（対独立も許す一般結果。本稿は独立列に対する最大不等式・切断の証明）。
- Probability/CentralLimitTheorem.lean: charFun_inv_sqrt_mul_sum, tendsto_charFun_inv_sqrt_mul_pow, tendstoInDistribution_inv_sqrt_mul_sum（Taylor展開とLévy連続性）。
Google Driveの Durrett, Probability: Theory and Examples, Version 5, 2019 の本文を再取得。§2.1 Theorem 2.1.1、§2.2 Theorems 2.2.1, 2.2.12、§2.3 Borel–Cantelliと必要条件、§2.4 Theorem 2.4.1 と切断補題、§3.3 特性関数の導入、§3.4 Theorems 3.4.1–2、§4.1 条件付き期待値の定義と一意性、§4.6 Theorem 4.6.3 を確認。
ANA2台帳の第7–15回（単調収束・優収束・測度収束・L1・Vitali・積測度・Fubini・RN）を取得。個別本文との再照合は未完。
ローカル platex, dvipdfmx はPATH上に存在、lean,lake は見つからず、git直接通信はDNS失敗。先行コードの追加は未実行、#checkは形式的証明ではなく候補照合用。独立査読・全項目形式化は未完。
追加調査：Durrett §2.5 Theorem 2.5.3 の末尾σ代数の零一法則、§3.4.2 Theorem 3.4.10 のLindeberg条件・特性関数の積の証明をDrive本文から確認し、補足を執筆。追加定理のMathlib個別対応は未完。
