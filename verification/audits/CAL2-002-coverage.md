# CAL2-002 全定理対応監査

- 原稿 blob: `9bfafbad0d2d2a8cfc733a5d8adcfc2237df99da`
- Lean blob: `81290ba385bd87935bef804a3899deac557ac284`
- 原稿の全64定理・命題・系を原稿順に照合。110検査対象（未実行）。
- 対応候補の割当は完全な定理文や証明の検証を意味しない。部分・Lebesgue版・定義だけの帰結は明示する。
- 第1回は40/41成功、1エラー・1警告。第2回で名前空間と不要仮定を修正。

| 番号 | 原稿の主張 | 検査候補 | 対応・残課題 |
|---|---|---|---|
| 1 | 細分による単調性 | `refinement_lower_bound`, `refinement_upper_bound`, `tagged_sum_bounds` | 部分：細分に伴う幅の加法性・共通細分の構成は未完 |
| 2 | Darbouxの判定条件 | `darboux_gap_criterion` | 抽象上下和の近似を仮定。実際の分割から仮定を導く部分未完 |
| 3 | 連続関数・単調関数の可積分性 | `continuous_interval_integrable`, `monotone_interval_integrable` | Lebesgue版。Darboux可積分性は未完 |
| 4 | Riemann和による特徴づけ | `tagged_sum_bounds`, `tagged_error_from_gap` | 部分：刻み幅の一様評価と逆方向は未完 |
| 5 | 積分の線形性と順序 | `integral_linear_integrable`, `integral_order` | Lebesgue版 |
| 6 | 積・絶対値の可積分性 | `integral_abs_integrable`, `integral_product_continuous`, `integral_absolute_bound` | 部分：積の可積分性は片方連続の場合。一般有界可積分の場合未完 |
| 7 | 区間加法性 | `integral_split_iff`, `integral_interval_add` | Lebesgue版 |
| 8 | 積分の評価 | `integral_two_sided_bound`, `integral_norm_bound` | Lebesgue版 |
| 9 | 微分積分学の基本定理 I | `primitive_lipschitz_estimate`, `fundamental_theorem_one` | Lebesgue版。端点片側微分未完 |
| 10 | 微分積分学の基本定理 II | `fundamental_theorem_two` | Lebesgue版 |
| 11 | 積分の平均値定理 | `integral_mean_value_from_intermediate` | 中間値性と上下界を仮定。連続性からの導出未完 |
| 12 | 置換積分と部分積分 | `substitution_integral`, `integration_by_parts` | Lebesgue版 |
| 13 | 対数と指数関数 | `log_inverse`, `log_increasing`, `log_product`, `log_derivative`, `exp_add_derivative`, `real_power_derivative` | 積分によるlog定義との橋渡し未完 |
| 14 | 広義積分のCauchy判定 | `primitive_cauchy_criterion`, `integral_interval_add` | 部分：整数列でのCauchy性。実数端点の両方向未完 |
| 15 | 比較判定と絶対収束 | `improper_comparison`, `improper_absolute_convergence` | Lebesgue版。片側広義積分との対応未完 |
| 16 | 複素数の完備性 | `complex_cauchy_complete`, `complex_components_tendsto` | 部分：成分からの逆方向・Cauchy成分判定未完 |
| 17 | 級数のCauchy判定 | `series_partial_cauchy`, `series_terms_zero` | 部分：Cauchy性の逆方向と有限尾和の同一視未完 |
| 18 | 正項級数と比較判定 | `series_positive_criterion`, `comparison_series` | 部分：有界性との同値と十分大きいnへの一般化未完 |
| 19 | 絶対収束と並べ替え | `absolute_series`, `rearrangement`, `series_rearrangement_summable` | 絶対収束・並べ替え |
| 20 | 比判定法と根判定法 | `series_ratio_converges`, `series_ratio_diverges`, `series_geometric_majorant` | 部分：limsup/liminfからの評価、根判定の発散方向未完 |
| 21 | 積分判定法 | `integral_test_bounded_equivalence` | 部分：単調関数の矩形比較と収束との同値未完 |
| 22 | $p$ 級数 | `p_series` | 0始まり。1始まりとの対応未監査 |
| 23 | 交代級数 | `alternating_remainder_bound` | 部分：収束と挟み撃ちの構成未完 |
| 24 | Euclid空間の完備性と部分列定理 | `euclidean_complete`, `euclidean_bounded_subsequence` | 部分：成分判定未完 |
| 25 | 閉集合の点列判定 | `closed_sequence_direction`, `closure_frontier_closed` | 部分：閉性への逆方向未完 |
| 26 | 閉有界集合の特徴づけ | `euclidean_sequential_compact`, `euclidean_compact` | 対応 |
| 27 | 有限被覆性 | `compact_finite_subcover` | 対応 |
| 28 | 連続性の点列判定と演算 | `continuous_composition`, `continuous_preimage_open`, `continuous_linear_continuous` | 部分：点列・成分判定、相対連続性未完 |
| 29 | 閉有界集合上の連続写像 | `compact_image`, `compact_uniform_continuity`, `compact_extrema` | 対応 |
| 30 | 作用素ノルムの評価 | `operator_bound`, `operator_composition_bound`, `operator_sum_bound` | 部分：成分収束未完 |
| 31 | 全微分の一意性と連続性 | `derivative_unique`, `derivative_continuity` | 対応 |
| 32 | 全微分の行列表示 | `direction_derivative` | 部分：座標方向とJacobian表示の対応未完 |
| 33 | $C^1$ 級写像の微分可能性 | `c1_characterization` | 部分：C1と偏微分の連続性の対応未完 |
| 34 | 全微分の線形性と積の微分 | `derivative_add`, `derivative_scalar`, `derivative_product` | 部分：商の微分未完 |
| 35 | 連鎖律 | `derivative_chain` | 対応 |
| 36 | 方向微分の表現 | `direction_derivative`, `operator_bound` | 部分：勾配との内積表示・最大方向未完 |
| 37 | 線分上の平均値評価 | `convex_mean_value_bound` | 凸集合に一般化 |
| 38 | 凸集合上のLipschitz評価 | `convex_mean_value_bound` | Lipschitz不等式 |
| 39 | 混合偏導関数の交換 | `second_derivative_symmetry` | 全微分版。混合偏微分への対応未完 |
| 40 | 多変数Taylor公式 | `taylor_line_remainder` | 部分：高階方向微分の多重和・Peano余項未完 |
| 41 | 極値の必要条件と二次判定 | `local_min_stationary`, `local_max_stationary`, `quadratic_positive_remainder`, `quadratic_negative_remainder` | 部分：Hessian判定の全体と必要条件未完 |
| 42 | 二変数の正定値判定 | `positive_definite_two` | 対応 |
| 43 | 反復による不動点 | `contraction_fixedpoint` | 閉球の完備・非空への適用未監査 |
| 44 | 逆関数定理 | `inverse_local_smooth`, `inverse_local_two_sided` | 部分：近傍全体のC1性と導関数の公式未完 |
| 45 | 局所微分同相と開写像 | `everywhere_invertible_open` | 部分：単射の場合の逆写像のC1性未完 |
| 46 | 陰関数定理 | `implicit_local_equations`, `implicit_derivative_algebra` | 部分：原稿の積空間設定から構成・近傍全体のC1性未完 |
| 47 | 接方向の特徴づけ | `constraint_curve_tangent`, `implicit_tangent_derivative` | 部分：核の任意の元を曲線で実現する橋渡し未完 |
| 48 | Lagrangeの未定乗数法 | `lagrange_general_multipliers` | 部分：正則性からc≠0、正規化と勾配表示未完 |
| 49 | 矩形積分の基本性質 | `tagged_sum_bounds`, `darboux_gap_criterion`, `box_continuous_measure_integrable` | 部分：矩形のDarboux積分の全体系未完 |
| 50 | Jordan零集合の性質 | `jordan_null_subset`, `jordan_null_closed_cover`, `jordan_coordinate_flat_box` | 部分：有限和と有限立方体被覆への変換未完 |
| 51 | Jordan可測性の境界判定 | `jordan_boundary_null_from_indicator_oscillation` | 定義上の帰結のみ。指示関数のDarboux可積分性との同値・代数・体積未完 |
| 52 | Jordan集合上の連続関数 | `box_continuous_measure_integrable` | 部分：Jordan集合上の有界連続関数の零拡張未完 |
| 53 | 矩形上のFubini型定理 | `fubini_measure`, `fubini_slice_squeeze` | Lebesgue版とDarboux比較補題。各切片からの可積分性未完 |
| 54 | Jordan集合上の累次積分 | `fubini_indicator_measure` | 部分：切片のJordan積分と零拡張の対応未完 |
| 55 | 二つのグラフに挟まれた領域 | `graph_region_closed`, `fubini_indicator_measure` | 部分：境界のJordan零性と上下限付き累次積分未完 |
| 56 | Jordan零集合のLipschitz像 | `differentiable_null_image_measure` | Lebesgue版。Lipschitz有限被覆評価未完 |
| 57 | 微分同相によるJordan可測性の保存 | `differentiable_null_image_measure`, `jordan_null_closed_cover` | 部分：境界の像・有界性・Jordan有限被覆の保存未完 |
| 58 | 線形写像とJordan体積 | `linear_measure_volume` | Lebesgue版。Jordan体積・幾何体積への同一視未完 |
| 59 | 局所線形近似による上からの体積評価 | `local_volume_measure_estimate`, `convex_mean_value_bound` | 部分：原稿の明示定数(1+√nη)^nは未完 |
| 60 | 微分同相による体積公式 | `volume_change_measure` | Lebesgue版。Jordan/Riemannとの対応未完 |
| 61 | 変数変換公式 | `change_variables_measure` | Lebesgue版。Jordan/Riemannとの対応未完 |
| 62 | 円板における極座標公式 | `polar_measure_formula` | 全平面のLebesgue版。円板制限と角度区間の対応未完 |
| 63 | 円板の面積と動径関数 | `disk_area_radial_calculation`, `polar_measure_formula` | 部分：動径関数・円板領域への適用未完 |
| 64 | Gauss積分 | `gaussian_integrable`, `gaussian_value`, `gaussian_improper_value` | Lebesgue版と両端が無限に向かう列の極限。原稿の広義Riemann積分との対応未完 |

## 重要な留保

Darboux の実際の分割・上下和・標本和の定義を追加したが、可積分性の体系を完成していない。JordanMeasurable は境界零性による補助定義であり、原稿の指示関数による定義との同値を証明していない。第11–15回の主要積分公式は測度論版が中心で、原稿の定義と証明の直接形式化は未完。次の実行でエラーを修正し、残る主張をまとめて補完する。原稿の statement_verified / proof_verified を一括付与しない。

## CAL2-003 修正

- CAL2-002: 110対象、107公理報告、99正常報告、8 sorryAx、3報告なし、25エラー、4警告。詳細は [実行記録](../results/CAL2-002.json)。
- CAL2-003 source commit: `6c8413f73c45cd86fb320fe639302a99e9a10c00`、blob: `ba29258c7affad83e7fd497de07b94e7a5370d8c`。
- 検査宣言110件を同じ順で維持。Fin の引数、部分列の定理名、合成時の点の一致、minSmoothness、階乗記法、Haar測度の名前空間、積分公式の適用、不要な仮定を修正。
- 未実行。原稿との対応に関する上記の留保はすべて継続する。特に Darboux/Jordan と Lebesgue の橋渡しおよび原稿証明は未完。

## CAL2-004 対応補完

CAL2-003 は全110宣言が成功（エラー・警告・sorryAx なし）。実行記録は [CAL2-003.json](../results/CAL2-003.json)。

CAL2-004: commit `f59145f652db734f26bf87c1f5001facee8cb811`、blob `67e08a07f5d1f3abe4fbbb7446654a71cd104132`、122宣言（未実行）。前回の110件を保持した。

| 項目 | 追加候補 | 留保 |
|---|---|---|
| 1–4 | darboux_actual_criterion, darboux_value_identification, partition_cell_integral_bounds | 実際の分割の共通細分と上下和の有界性、全区間の積分の挟み撃ちはまだ仮定。セル単位の評価を追加。 |
| 13 | log_integral_definition | Lebesgue 区間積分による対数の定義。Riemann 積分との一般の同一視は未完。 |
| 20 | series_root_divergence_from_frequent_lower_bound | 根の上極限から頻繁な下界を導く部分未完。 |
| 23 | alternating_convergence_and_error | 交代級数の収束と各部分和の誤差を一括形式化。自然数は0始まり。 |
| 48 | lagrange_regular_multipliers | 全射な制約微分に対する乗数の正規化。有限次元の座標・勾配表示は未完。 |
| 50–51 | box_volume_measure_agreement, jordan_null_measure_bound, jordan_null_is_measure_zero, jordan_null_compact_measure_zero, jordan_measurable_frontier_measure_zero | 矩形体積の一致、有限被覆によるJordan零集合からLebesgue零集合への一方向。境界判定の逆方向・指示関数のDarboux可積分性の同値は未完。 |

この補完によって原稿の64件が完全に形式化されたとはしない。特にJordan積分の構成、変数変換公式のJordan版、偏微分と高階微分の対応、原稿証明の依存関係は未完。

## CAL2-005 修正

- CAL2-004: 122公理報告、121正常報告、1 sorryAx、1エラー、4警告。詳細は [CAL2-004.json](../results/CAL2-004.json)。Darbouxの条件付き補題、Jordan零集合からLebesgue零集合への一方向、交代級数、正則な制約微分に対する乗数正規化は実行成功。
- CAL2-005 commit: `adace31c957da5d80a17e5bd1af2f9e0b9bde01c`、blob: `8872b62d8d747cc85d820eb4c44074a08e6d270f`。
- 122件の検査対象を保持。頻繁に成立する下界と零への収束の矛盾を Filter.Eventually の直接証明に修正し、letI と未使用変数の警告を修正。未実行。
- 全64件の完全な定理文対応、共通細分、Jordan境界判定、原稿証明・依存関係監査は未完。公開原稿は変更しない。

## CAL2-005 成功と A5 改訂稿

- CAL2-005 は122件すべて正常な公理出力を得た。エラー・警告・sorryAx なし、終了コード0。 [記録](../results/CAL2-005.json)。
- A5 改訂稿 [CAL2-a5.tex](../drafts/CAL2-a5.tex)、commit `09ecc55af4cbe9b62594a38314b6bdd35491b2fc`、blob `67cd676178c596ae43794ff9b1f129fff6f92687`。15回・64定理等を保持、参照ラベルの静的確認済み。24箇所の修訂（判型・余白・目次・数式整形含む）。
- 原稿の数学的修訂：共通細分と上下積分の存在、基本定理Iの端点での片側連続性の仮定、Lipschitz連続と広義極限・開閉球・内部・相対開集合の定義、有限被覆の中心の選び方、Taylor公式の帰納的展開、閉球の非負半径、指示関数・Jordan零集合の体積と集合演算、Jordan集合上の連続関数の証明のコンパクト部分、平行体の幾何体積との一致（特異の場合を含む）。
- 独立試験ビルドを追加（commit `bcf87a407e976023864409932285d3d2be056503`）。ページ数と版面は未確認。正式原稿と公開PDFは未変更。
- Lean の実行成功は原稿の全定理文と証明の完全な形式化ではない。第1・11–15回のDarboux/Jordan構成の厳密な機械検証、その他上表の部分対応、既習事項の番号照合および講義順の依存関係の完全査読は未完。本文にLebesgue積分を前提として追加していない。

## A5正式版への切替

- 初回試験ビルド [47481704063](https://github.com/HaWkoods/tokuron/actions/runs/47481704063) 成功。A5（419.53 × 595.28 pt）、37ページ、未解決参照なし。5箇所の overfull hbox を検出。
- 比・根判定法、級数の積の演習、商の微分、積の積分の演習、球面のグラフ表示を改行し修正。
- 改訂稿と正式原稿を同一 blob `d41af1d2f78b7b4b4c2fa325443ca2089f3b8391` に更新。正式原稿 commit `06c3b603035f3d60705ddd2553e3f54051549fca`。
- 再試験 [47481961128](https://github.com/HaWkoods/tokuron/actions/runs/47481961128) と公開用ビルド [47481966331](https://github.com/HaWkoods/tokuron/actions/runs/47481966331) を開始。最終ページ数、警告、PDF保存とPages反映は別途確認が必要。
