# LIN2-002 全63項目の対応監査

原稿 blob `9eadb97ee487cfa2a5af886cbd4936ec7a50e48e`、検証コード commit `d0202f5c7283a93220d35927400be43812476227`、blob `017177fc0b12161920a5478667e70a3e95c25eb4`。121宣言・未実行。全63項目に候補を割り当てたが、部分補題を全主張の検証として数えない。

| 番号 | 原稿の主張 | Lean宣言 | 対応・不足 |
|---|---|---|---|
| 1 | 商空間の線形性 | `quotient_dimension`, `quotient_kernel`, `quotient_surjective` | 演算の代表元独立性は商の構成に依存 |
| 2 | 商写像の普遍性 | `quotient_universal` | 同値・一意性 |
| 3 | 線形写像の準同型定理 | `first_isomorphism` | 同型の存在。自然性は別途 |
| 4 | 双対基底 | `dual_coordinate_unique`, `dual_coordinate_delta`, `dual_basis_exists`, `dual_dimension` | 基底の存在と座標の対応を照合 |
| 5 | 双対の演算法則 | `dual_identity`, `dual_composition`, `dual_linearity` | 対応 |
| 6 | 双対写像の行列 | `dual_transpose_entries` | 成分対応。行列等式への橋渡し |
| 7 | 零化空間と次元 | `annihilator_dimension`, `double_annihilator`, `quotient_dual` | 同型存在。自然な引き戻しとの一致未完 |
| 8 | 核・像の双対関係 | `dual_kernel`, `dual_range`, `dual_rank` | 対応 |
| 9 | 双対による単射・全射の交換 | `dual_injective_of_surjective`, `dual_surjective_of_injective` | 逆方向未完 |
| 10 | 二重双対 | `bidual_equivalence`, `bidual_naturality` | 評価写像との一致を監査 |
| 11 | 多項式の基本演算 | `polynomial_ring_laws`, `polynomial_degree_mul` | 対応 |
| 12 | 多項式の除法 | `polynomial_division` | 存在。一意性未完 |
| 13 | 因数定理 | `polynomial_factor`, `polynomial_root_count` | 根の重複度込み上界 |
| 14 | 代入の演算法則 | `polynomial_evaluation`, `polynomial_evaluation_commutes` | 対応 |
| 15 | 多項式による不変部分空間 | `polynomial_kernel_invariant`, `polynomial_image_invariant` | 任意の不変部分空間への作用未完 |
| 16 | 最小多項式 | `minpoly_annihilates`, `minpoly_divisibility`, `minpoly_minimal`, `minpoly_monic` | 最小性・整除。明示的一意性未完 |
| 17 | 特性多項式の基本性質 | `characteristic_polynomial`, `characteristic_basis_independence`, `eigenvalue_characteristic_root` | 対応 |
| 18 | 多項式と固有ベクトル | `eigenvector_polynomial`, `eigenvalue_minpoly_root` | 対応 |
| 19 | 異なる固有空間の直和 | `eigenspaces_independent` | 対応 |
| 20 | 幾何重複度の評価 | `diagonal_charpoly`, `eigenspaces_independent` | 部分：一般の幾何重複度上界未完 |
| 21 | 複素数の冪根 | `complex_nth_root` | 対応 |
| 22 | 多項式の絶対値の最小点 | `complex_polynomial_minimum` | 後続の代数学の基本定理を利用。原稿順序の証明未検証 |
| 23 | 代数学の基本定理 | `complex_polynomial_root`, `complex_polynomial_splits`, `complex_roots_count` | 対応 |
| 24 | 複素作用素の固有値存在 | `eigenvalue_exists_complex` | 非零有限次元 |
| 25 | 不変旗の特徴づけ | `upper_triangular_coordinate` | 部分：不変旗との同値未完 |
| 26 | 複素作用素の三角化 | `complex_primary_decomposition`, `eigenvalue_exists_complex`, `upper_triangular_coordinate` | 部分：三角化の存在未完 |
| 27 | Cayley--Hamiltonの定理 | `cayley_hamilton` | 対応 |
| 28 | 最小多項式と特性多項式 | `minimal_divides_characteristic`, `minpoly_degree_bound` | 対応 |
| 29 | 対角化の判定 | `eigenbasis_spans_eigenspaces`, `eigenspaces_independent`, `diagonalization_minpoly_dvd` | 部分：相異なる一次因子・逆方向未完 |
| 30 | スペクトル射影の多項式表示 | `spectral_sum_on_components`, `spectral_polynomial_on_components` | 部分：Lagrange射影の構成・冪等性未完 |
| 31 | Bézout恒等式 | `bezout_gcd`, `bezout_coprime` | 部分：モニック最大公約多項式の一意性未完 |
| 32 | 互いに素な因子による核の分解 | `coprime_kernel_decomposition`, `coprime_kernel_disjoint`, `coprime_kernel_sup` | 対応 |
| 33 | 一次分解 | `complex_primary_decomposition`, `generalized_eigenspaces_independent`, `nilpotent_shift` | 複素版。一般分解体・制限作用素の冪零性未完 |
| 34 | 一般固有空間の安定化 | `generalized_eigenspace_stabilizes` | 対応 |
| 35 | 冪零作用素の鎖基底 | `nilpotent_chain_power` | 部分：鎖基底の存在未完 |
| 36 | Jordan標準形 | `jordan_chain_eigenvector`, `jordan_block_count_step`, `nilpotent_chain_power` | 部分：標準形の存在・一意性未完 |
| 37 | 標準形と二つの多項式 | `diagonal_charpoly`, `jordan_block_count_step` | 部分：特性・最小多項式のブロック公式未完 |
| 38 | Cauchy--Schwarzの不等式 | `cauchy_schwarz`, `cauchy_schwarz_equality` | 等号は非零の場合。零ベクトルを含む線形従属との対応未完 |
| 39 | ノルムと三角不等式 | `norm_homogeneous`, `triangle`, `pythagoras` | 対応 |
| 40 | Gram--Schmidtの直交化 | `gram_schmidt_orthonormal`, `gram_schmidt_normalized_prefix`, `orthonormal_basis_exists` | 対応 |
| 41 | 正規直交座標 | `orthonormal_expansion`, `parseval` | 引数の逆転 |
| 42 | 直交分解 | `orthogonal_decomposition`, `projection_residual`, `orthonormal_expansion` | 射影の基底表示は未完 |
| 43 | 直交射影の基本性質 | `projection_idempotent`, `projection_contraction`, `projection_kernel` | 像・核を同一空間の射影で照合する必要あり |
| 44 | 最良近似 | `projection_best` | 最小性。唯一性未完 |
| 45 | 有限次元Riesz表現 | `riesz_representation_continuous` | 連続双対版。代数的双対との橋渡し未完 |
| 46 | 随伴の存在・行列表示 | `adjoint_relation`, `adjoint_matrix` | 存在はMathlib定義を利用。一意性未完 |
| 47 | 随伴の演算法則 | `adjoint_involutive`, `adjoint_composition` | 共役線形性未完 |
| 48 | 随伴の核と像 | `adjoint_kernel_range`, `adjoint_range_kernel`, `adjoint_square_kernel` | 対応 |
| 49 | ユニタリ作用素の特徴づけ | `isometry_adjoint` | 部分：全射性・基底写像との同値未完 |
| 50 | 正規作用素のノルム等式 | `normal_norm` | 部分：シフトの正規性、核の等式未完 |
| 51 | 一般の基底における随伴 | `gram_adjoint_equation` | 条件付き代数計算。内積から行列等式の導出未完 |
| 52 | 複素正規作用素のスペクトル定理 | `normal_norm`, `selfadjoint_orthonormal_eigenbasis` | 部分：複素正規作用素一般の固有基底の存在・逆方向未完 |
| 53 | 実自己随伴作用素のスペクトル定理 | `selfadjoint_orthonormal_eigenbasis` | 実自己随伴の対角化。逆方向未完 |
| 54 | 直交スペクトル分解 | `selfadjoint_eigenspaces_orthogonal`, `spectral_sum_on_components` | 自己随伴版。複素正規一般と射影表示未完 |
| 55 | 正作用素の固有値判定 | `gram_positive`, `positive_eigenvalues` | 正の固有値判定の逆方向と正定値版未完 |
| 56 | 正作用素の平方根 | `positive_square_root_diagonal` | 部分：一般作用素の正平方根の存在・一意性未完 |
| 57 | 特異値分解 | `singular_values_nonnegative`, `singular_values_sorted`, `singular_values_rank`, `singular_values_gram`, `svd_right_basis`, `singular_left_vector_norm_real` | 部分：左右の完全な基底・分解行列未完 |
| 58 | 作用素ノルム | `diagonal_operator_bound`, `singular_values_sorted` | 部分：一般作用素の最大特異値との一致未完 |
| 59 | 極分解 | `polar_isometry_on_range` | 部分：極分解の構成・一意性・ユニタリ性未完 |
| 60 | 主軸変換 | `selfadjoint_orthonormal_eigenbasis`, `principal_axis_diagonal`, `positive_eigenvalues` | 部分：座標変換と正定値の同値未完 |
| 61 | 最小二乗法 | `normal_equation_iff`, `normal_equation_exists`, `normal_equation_minimizers` | 最小二乗解の存在と特徴づけ。ノルム最小解とSVD表示未完 |
| 62 | Frobeniusノルムの不変性 | `frobenius_diagonal`, `singular_values_gram` | 部分：基底不変性・ノルム公理未完 |
| 63 | 最良低階数近似 | `low_rank_operator_lower_bound`, `weighted_tail_bound` | 部分：次元によるベクトル選択・Frobeniusの評価と最適性未完 |

## 留保

全63件の完全形式化は未達。特にJordan標準形の存在・一意性、複素正規作用素のスペクトル定理、SVD・極分解の存在、Eckart–Young定理は補助命題段階。複素内積の引数の順序は原稿とMathlibで逆。初回参照のAxler第4版は LIN2-001-plan.md に記録。初回ログの修正は未実行。原稿は変更しない。

## LIN2-003 修正

- LIN2-002: 121対象、120公理報告、107正常報告、13 sorryAx、1報告なし、26エラー、20警告。初回51対象のうち50正常。 [実行記録](../results/LIN2-002.json)。
- LIN2-003 commit `954e245d18a6e49dee767c34484add344d6f0562`、blob `5fc50cac5b2032d7bca860348377070ced9d4ba6`。既存121の検査名を維持し、`count_initial_segment` を追加（122対象、未実行）。
- 行列転置・積の記法、Euclid除法の積の順序、Bézoutの決定可能等号、行列の可逆性から行列式の可逆性への移行、Pythagorasの平方、固有空間の名前空間、特異値のスカラー型、連続線形写像の完備性仮定を修正。有限次元の内積空間で完備性が成立するため、連続線形版の明示的な完備性仮定は適用時に満たせる。
- 低階数近似の有限和評価では個数補題を独立させ、探索を局所的な不等式に分割した。局所heartbeat上限を引き上げた。Bézoutには決定可能等号の引数を明示した（古典論で供給可能）。
- 上記の63項目対応および未完の存在・一意性の留保は継続する。原稿・公開PDFは未変更。

## LIN2-004 修正

- LIN2-003: 122件の公理報告、121正常報告、1 sorryAx、1エラー、2警告、終了コード1。詳細は [LIN2-003.json](../results/LIN2-003.json)。
- LIN2-004 commit `f6138925c2578e109adae4a1f0bd4640178dd5c5`、blob `4301687e106ff65998481369b3035a0b55d0f641`。検査対象122件を維持。
- Mathlib の apply_eigenvectorBasis は simp 補題であるため、無制限の simpa が証明項の型を True に簡約していた。LinearMap.comp_apply のみに簡約を限定して対応させる。自己随伴作用素に関する不要な有限次元性仮定2件を omit で除去。
- 修正版未実行。全63項目の定理文・証明への完全対応は未達で、Jordan 標準形・一般の正規作用素・SVD・極分解・Eckart–Young の存在や最適性等の残存課題を引き続き保持する。原稿・公開PDFは未変更。

## LIN2-004 成功・LIN2-005 統合版

- [LIN2-004 実行記録](../results/LIN2-004.json)：122/122、エラー・警告・sorryAx なし。実行ログの SHA256 を原本から計算。
- LIN2-005: commit `2f0a7ca1cdfcd461fcac370eb7a89935a7e11a8d`、blob `1e175817eef7bc5bb528e8577a694792c4f7b5b6`。122検査を順序も含め保持し、21証明候補を追加（143宣言、未実行）。別途36個の命題型を #check により型検査する。#check は証明ではない。

| 原稿項目 | 補完する宣言・明示的な証明目標 |
|---|---|
| 4,6,7,9,10 | dual_basis_evaluation, dual_transpose_matrix, quotient_dual_natural_range, dual_injectivity_equivalence, dual_surjectivity_equivalence, bidual_evaluation_isomorphism |
| 12,15,16,20,25,26,29,30,31,33 | Pending.DivisionUniqueGoal, InvariantPolynomialGoal, MinimalPolynomialUniqueGoal, GeometricMultiplicityGoal, FlagEquivalenceGoal, ComplexTriangularizationGoal, DiagonalizationCriterionGoal, SpectralProjectionGoal, MonicGCDGoal, PrimaryDecompositionGoal |
| 23,32,34 | complex_monic_factorization, coprime_kernel_isCompl_on_top, generalized_eigenspace_kernel |
| 35–37 | Pending.NilpotentChainBasisGoal, ComplexJordanGoal, JordanPolynomialGoal。鎖基底・Jordan標準形の存在と一意性を命題として明記、証明未完成 |
| 38,42–47 | Pending.CSFullEqualityGoal, projection_range_kernel, projection_unique_minimizer, projection_basis_formula, riesz_algebraic, adjoint_unique, adjoint_conjugate_linear |
| 49–55 | Pending.UnitaryCriterionGoal, UnitaryBasisGoal, NormalShiftGoal, GramMatrixGoal, ComplexNormalSpectralGoal, RealSpectralConverseGoal, OrthogonalSpectralSumGoal, PositiveEigenvaluesGoal |
| 56 | positive_matrix_square_root（行列版、未実行）、Pending.PositiveRootGoal（作用素版との橋渡し未証明） |
| 57 | FullSVDGoal, singular_right_zero, svd_left_orthonormal_family, svd_full_basis（左右の完全な基底の存在の証明候補、未実行）。ユニタリ行列による表示との対応は別途確認 |
| 58–60 | Pending.OperatorNormGoal, PolarGoal, PolarUnitaryGoal, PrincipalAxesGoal |
| 61 | normal_solution_difference, least_squares_unique_minimum_norm（未実行）、Pending.LeastSquaresSVDFormulaGoal |
| 62–63 | Pending.FrobeniusGoal, FrobeniusNormAxiomsGoal, EckartYoungGoal。基底不変性・最適性・等号を含む命題として明記、証明未完成 |

### 状態の区別

`Pending` は定理文を表す Prop の定義であり、仮定として他の定理を証明するものでも、証明済みの theorem でもない。既存の `#print axioms` はすべて維持。追加の21件は実行ログで確認が必要。35個の Pending 目標のうち LeastSquaresMinNormGoal は証明候補あり、残りは未証明。全63項目の完全証明を達成したとはしない。原稿の厳密な逐条対応（特に双対の自然同型、Rieszの共役線形性、Gram行列・スペクトル射影・SVDの行列表示等）もなお未完。既存のGoogle Drive参照記録は LIN2-001-plan.md に保持。原稿・公開PDFは未変更。

## LIN2-006 修正・証明補完

- [LIN2-005 実行記録](../results/LIN2-005.json)：143公理報告、140標準公理のみ、3 sorryAx、6エラー、6警告、終了コード1。既存122件は正常。36件の #check 出力はあるが TriangularBasisGoal の構文エラーを含む。
- LIN2-006 commit `828fb69d455c9d99d1fac63f607480a87dd06d6a`、blob `8335fb377792b0eb43950650ba5870dcde5cb792`。全143検査の順序を維持し7宣言追加、計150検査。36の命題型検査を維持。未実行。
- 射影の基底展開では部分空間からの持ち上げと係数の置換を分離。SVDの左基底拡張で部分集合の所属を数値不等式として明示。正行列の平方根では ComplexOrder スコープと非負性の同値を明示。不等号の構文、報告された不要 simp 引数と非推奨記法を修正。
- 項目15,16: invariant_polynomial_full, minimal_polynomial_unique を追加。項目53: selfadjoint_spectral_equivalence を追加。項目62: frobenius_adjoint_sum, frobenius_basis_independent, frobenius_singular_values, frobenius_full を追加。最後の2件は svd_full_basis に依存するのでその成功が必要。
- 005で least_squares_unique_minimum_norm は正常。006の追加候補は未実行。Frobeniusノルム公理、一般の複素正規作用素のスペクトル定理、Jordan標準形、極分解、Eckart–Youngなどは引き続き証明未完。Pending の型出力は証明と区別する。原稿・公開PDFは変更しない。

## LIN2-007 修正と証明補完

- [LIN2-006 実行記録](../results/LIN2-006.json)：150公理報告、149標準公理のみ、1 sorryAx、1エラー、0警告。svd_full_basis、projection_basis_formula、最小多項式の一意性、不変部分空間、自己随伴スペクトルの逆方向、Frobeniusの基底不変性・特異値表示が成功。36個の型検査も出力あり。
- LIN2-007 commit `e1d180abd259caf25ec7f05576e9831e7656fd98`、blob `b920aacb53a737f40ba855e7f414abe1349323d0`。150検査を維持し4件追加（154宣言、未実行）。正行列の平方根の一意性で pow_two による積表示を明示。
- 項目12: polynomial_division_unique_full。項目49: unitary_criterion_full。項目58: singular_weighted_norm, operator_norm_max_singular。証明候補であり実行成功を未確認。
- Jordan標準形、一般の複素正規スペクトル定理、作用素の正平方根への橋渡し、極分解、Eckart–Young、その他の Pending 目標の未完了部分は引き続き残る。原稿の証明・依存関係の監査未完。原稿・公開PDFは変更しない。

## LIN2-008 修正と補完

- [LIN2-007 実行記録](../results/LIN2-007.json)：154公理報告（重複なし）、152標準公理のみ、2 sorryAx、5エラー、11警告、終了コード1。正行列の平方根の存在・一意性、多項式除法の一意性、ユニタリ作用素の判定は正常。失敗は singular_weighted_norm とそれに依存する operator_norm_max_singular。
- LIN2-008 commit `1ede248994b6021addd66f36bb6dc44929dd42cc`、blob `bd4499042d784f13c394f0035f29dbf52ae0f7d8`。既存154検査の順序を保持し3宣言を追加、計157。36の命題型検査も保持。未実行。
- 特異値を含む有限和の添字 Fin (finrank 𝕜 E) を明示し、RCLike.ofReal_pow、ofReal_mul によるスカラー変換を明示。haveI に関する警告を修正。派生する未実行 tactic 警告の解消は次回ログで確認する。
- 項目55: symmetric_quadratic_form, positive_eigenvalues_equivalence（正作用素・正定値の固有値判定）。項目59: polar_unitary_full（全空間で等長であることを仮定したユニタリ性。極分解の存在・一意性の証明ではない）。追加証明は未実行。
- Jordan 標準形、複素正規作用素一般のスペクトル定理、極分解、Eckart–Young 等は未完。正行列の平方根の成功と作用素版への橋渡しも区別する。原稿・公開PDFは未変更。

## LIN2-009 修正と極分解の補完

- [LIN2-008 実行記録](../results/LIN2-008.json)：157公理報告、153標準公理のみ、4 sorryAx、2エラー、0警告、終了コード1。polar_unitary_full は正常。失敗は singular_weighted_norm、symmetric_quadratic_form とそれぞれの従属宣言。
- LIN2-009 commit `61f0551ac21bdfcc3749a2617c13d5e3380f6b6d`、blob `cdfd9f7dc6f3868f6e74886ae49a2d9ad706f972`。既存157検査の順序を維持し3宣言追加、計160。未実行。
- RCLike.star_def と ofReal_pow / re_ofReal_pow を明示し、2箇所の共役・埋め込みの rewrite 失敗を修正。
- 項目59: polar_square_kernel, polar_square_norm, polar_decomposition_given_root。正平方根 S が与えられた場合の核・ノルム一致、商空間の同型と直交射影を利用した部分等長写像の構成・一意性の証明候補。作用素版の正平方根の存在・一意性は別途必要で、今回の命題はその存在を仮定している。新規証明は未実行。
- Jordan 標準形、複素正規作用素一般のスペクトル定理、作用素版正平方根、Eckart–Young 等の未完を維持。原稿の証明・依存関係の監査未完。原稿・公開PDFは未変更。

## LIN2-009 成功・LIN2-010 補完

- [LIN2-009 実行記録](../results/LIN2-009.json)：160/160標準公理のみ、0エラー、0警告、0 sorryAx、終了コード0。実際のアップロードファイルから集計しSHA256を算出。最大特異値による作用素ノルム、正作用素・正定値の固有値判定、正平方根を与えた極分解が成功。
- LIN2-010 commit `5713c9fa2d5cbce9b3fad41d1e3c072ad2f47741`、blob `00d2b12b606ef51a620a067f98c376f6b2a693d4`。160検査を順序も含め維持し3件追加、163検査。未実行。
- 項目56: positive_operator_square_root。有限次元の正規直交座標による代数同型と LinearMap.posSemidef_toMatrix_iff を用いて既に成功した正半定値行列の平方根定理を移す。項目59: polar_decomposition_full, polar_bijective_unitary。正平方根と部分等長写像の組の存在・一意性及び全単射の場合のユニタリ性の証明候補。Mathlib の行列平方根定理の利用は原稿内の証明を形式化したことにはならない。
- Jordan 標準形、複素正規作用素のスペクトル定理、Eckart–Young、その他 Pending の未証明主張は残る。全63項目の逐条対応と原稿証明・依存関係の監査は未完。日本語原稿・公開PDFは未変更。

## LIN2-011 修正・正規作用素の補完

- [LIN2-010 実行記録](../results/LIN2-010.json)：163公理報告、161標準公理のみ、2 sorryAx、1エラー、0警告、終了コード1。positive_operator_square_root の PartialOrder インスタンス不足とその従属宣言 polar_decomposition_full が未成功。polar_bijective_unitary は成功。
- LIN2-011 commit `0a37145a76768939122df6613f65f61b2040de8a`、blob `f0d831e676a03e6c48e2acaa1ae3f266e56cd732`。163検査を順序も含め維持、4件追加、計167。未実行。
- 項目56,59：RootCompletion010 に既存の行列平方根と同じ ComplexOrder MatrixOrder スコープを追加。数学的仮定は変更しない。
- 項目50,52,54：normal_kernel_adjoint、normal_shift_full、normal_eigenvector_adjoint、normal_distinct_eigenvectors_orthogonal を追加。正規作用素と随伴の核の一致、スカラーシフトの正規性、随伴の固有ベクトル、異なる固有値の直交性を示す証明候補。正規作用素の完全な正規直交固有基底の存在は未証明。
- Jordan 標準形、複素正規スペクトル定理、Eckart–Young、その他の逐条対応は未完。追加証明と修正は実行未確認。日本語原稿・公開PDFは変更しない。

## LIN2-011 成功・LIN2-012 補完

- [LIN2-011 実行記録](../results/LIN2-011.json)：167/167 標準公理のみ、0エラー、4警告、0 sorryAx、終了コード0。正作用素の平方根、極分解の存在・一意性、正規作用素のシフトと固有ベクトルの直交性が成功。
- LIN2-012 commit `043d09f396c9adfe48dd722373e6a32cdbae58f5`、blob `497bd88496a95b7f47c3359fc6e872b22461df17`。167検査を維持、7件追加、174検査。未実行。letI を let に変更し、不要 simp 引数2件を削除。
- 項目52,54：normal_orthogonal_eigenspaces、normal_orthogonal_complement_invariant、complex_normal_eigenspaces_span、complex_normal_eigenbasis_exists、orthonormal_eigenbasis_adjoint、orthonormal_eigenbasis_implies_normal、complex_normal_spectral_full を追加。固有空間の直交補空間を制限し、代数的閉体上の固有値存在から矛盾を導き、直和に従属する正規直交基底を構成する。逆方向も定理文として証明候補を追加。Mathlib Spectrum.lean の構成を参考にした旨をコードに明記。実行未確認。
- Jordan 標準形、Eckart–Young、スペクトル射影の具体表示等の未証明部分を維持。全63項目への完全対応、原稿内の証明・依存関係の監査は未完。日本語原稿・公開PDFは未変更。

## LIN2-013 修正

- [LIN2-012 実行記録](../results/LIN2-012.json)：174対象、172公理報告、167標準公理のみ、5 sorryAx、2報告なし、18エラー、0警告、終了コード1。既存167件は正常。追加7件は名前空間の不一致と存在しない補題の影響により未成功。
- LIN2-013 commit `df59f67465f087bba21cc2ac4070eb7caace029c`、blob `34b4d0094e3d2eb68b0138ac8a7992b0afba753e`。174検査を順序も含め保持。未実行。
- 項目52,54：Module.End.eigenspace の完全修飾名を使用し、直交補空間の不変性は Submodule.mem_iInf を介して証明。随伴の固有基底に対する作用は正規直交基底の座標写像の単射性と内積表示を利用する。定理文の数学的内容は変更しない。追加の定理はなし。
- Jordan 標準形、Eckart–Young、スペクトル射影の具体表示等の未証明部分を維持。全63項目への完全対応、原稿内の証明・依存関係の監査は未完。日本語原稿・公開PDFは未変更。

## LIN2-014 修正

- [LIN2-013 実行記録](../results/LIN2-013.json)：174公理報告、171標準公理のみ、3 sorryAx、2エラー、0警告、終了コード1。normal_orthogonal_eigenspaces、normal_orthogonal_complement_invariant、orthonormal_eigenbasis_adjoint、orthonormal_eigenbasis_implies_normal は成功。直接の失敗は complex_normal_eigenspaces_span の Submodule.mem_iInf.mpr。
- LIN2-014 commit `1da8e8578f65594e8711fccbfb581f9b04ef301d`、blob `893a5ebe046358a41fc4e308a2ed9b895f16d19b`。全174検査を同一順序で維持。Mathlib 固定版 Algebra/Module/Submodule/Lattice.lean で mem_iInf の部分空間族が明示引数であることを確認し、`rw [Submodule.mem_iInf] at hx ⊢` に置換。未実行。数学的主張に変更なし。
- Jordan 標準形、Eckart–Young、スペクトル射影等の未証明部分は残る。原稿全63項目の完全な対応・原稿の証明と依存関係の監査は未完。原稿・公開PDFは変更しない。

## LIN2-014 成功・LIN2-015 低階数近似の補完

- [LIN2-014 実行記録](../results/LIN2-014.json)：174/174 標準公理のみ、0エラー、0警告、0 sorryAx、終了コード0。複素正規作用素のスペクトル定理の両方向が成功。アップロード原本を読み取りハッシュを計算。
- LIN2-015 commit `73325cff12c6b9c0dc8566397263a2982b732074`、blob `bbf5eaf575e99d6033c2bdbac22a6139add3a695`。既存174検査を順序も含め維持し10宣言追加、184検査。未実行。
- 項目63：truncateOperator を基底から構成し、truncate_on_basis, truncate_formula, truncate_rank_bound, singular_basis_vector_norm, truncate_frobenius_error, truncate_exact_of_rank_le を追加。打切りの階数上界、Frobenius平方誤差の末尾和、階数が k 以下なら元の作用素に一致することの証明候補。
- low_rank_kernel_on_subspace, prefix_subspace_dimension, prefix_subspace_support, eckart_young_operator_lower を追加。階数・退化次数定理によって上位 k+1 個の右特異ベクトルの張る空間内に競合近似の核の非零元を取り、作用素ノルム誤差の下界を示す候補。作用素ノルムの打切り上界と Frobenius 最適性の下界は未証明で、Pending.EckartYoungGoal 全体の証明には未到達。
- Jordan 標準形、その他の Pending の未対応主張、原稿全63項目の逐条対応と原稿証明・依存関係の監査は未完。日本語原稿・公開PDFは変更しない。

## LIN2-016 修正・作用素ノルムでの最良近似

- [LIN2-015 実行記録](../results/LIN2-015.json)：184公理報告、180標準公理のみ、4 sorryAx、6エラー、2警告、終了コード1。打切り作用素の基底への作用・具体表示・階数評価・特異基底の像のノルム・Frobenius平方誤差・部分空間上の核の非零元の存在は成功。
- LIN2-016 commit `94c90bf31b4bb93dd6aec1e43f470e4263f64291`、blob `e8495efb0ea82dc1728966caa936f3b1bf6290c1`。既存184検査を順序も含め維持し6件追加（190検査、未実行）。4失敗宣言について基底の強制型変換、Fin の添字の型と等式、正数による不等式の約分を修正し、2警告について不要な有限次元インスタンスを omit する。
- 項目63：tailProjection, tail_projection_basis, tail_projection_coordinate, truncate_residual_factor, truncate_operator_upper, truncate_operator_error, eckart_young_operator_optimal を追加。補座標射影と特異値による二乗ノルム表示から作用素ノルム誤差の上界、正確な値、任意の低階数競合に対する最適性を示す証明候補。前回の下界の修正成功にも依存する。
- Frobeniusノルムの最適性の下界は未証明。Jordan標準形、その他 Pending の未対応主張、全63項目の逐条対応・原稿証明および依存関係の監査は未完。今回は追加証明を作用素ノルム側に限定した。日本語原稿・公開PDFは変更しない。
