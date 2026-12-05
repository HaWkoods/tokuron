# LIN2-038 制作・原稿照合記録（暫定）

- コード固定コミット: `8ff1a38f491ddc5c3b922c6b26e32c2391031ce1`
- コードblob: `0d165c6dccbd96fcbc6c58e62f14fc2fec6ec002`
- 原稿blob: `9eadb97ee487cfa2a5af886cbd4936ec7a50e48e`
- 台帳blob: `95c21a6204f27490b350dbbfd6416879bc1fa563`
- 公理依存性監査: 281件（重複なし281件）。v029の233件は実行検証済みの履歴、新規48件は未実行。
- 未対応の明示的Pending目標（名前照合）: 0件。FullSVDGoalは svd_full_basis で証明済み。
- 行頭に sorry/admit/axiom を置いた宣言・タクティクの検出: 0件。これは静的検査にすぎず、実行監査を代替しない。
- 原稿は変更していない。

## 定義24件の対応

| 知識ID | 名称 | Lean上の対応・補足 |
|---|---|---|
| LIN2-D-1.1 | 商空間 | Mathlib `V ⧸ U`, `Submodule.mkQ`; `quotient_kernel`, `quotient_universal`。商の演算と同値関係の構成はライブラリ。 |
| LIN2-D-1.6 | 双対空間 | `Module.Dual K V`。 |
| LIN2-D-2.1 | 双対写像 | `LinearMap.dualMap`; `dual_identity`, `dual_composition`。 |
| LIN2-D-2.4 | 零化空間 | `Submodule.dualAnnihilator`, `Submodule.dualCoannihilator`。 |
| LIN2-D-3.1 | 多項式と次数 | `Polynomial K`, `Polynomial.degree`, `Polynomial.Monic`。 |
| LIN2-D-3.5 | 線形作用素と多項式の代入 | `Module.End K V`, `aeval T`, `polynomial_evaluation`。 |
| LIN2-D-3.7 | 不変部分空間 | `U ≤ U.comap T`, `LinearMap.restrict`, `Submodule.mapQ`; 商による帰納法で使用。 |
| LIN2-D-4.1 | 固有値と固有空間 | `Module.End.HasEigenvalue`, `HasEigenvector`, `eigenspace`; `eigenspace_kernel_shift`。 |
| LIN2-D-4.2 | 特性多項式 | `LinearMap.charpoly`, `Matrix.charpoly`; `characteristic_basis_independence`。 |
| LIN2-D-6.1 | 不変旗と三角化 | `Pending.InvariantFlagGoal`, `Pending.TriangularBasisGoal`; `complete_flag_endpoints`, `flag_equivalence_full`。 |
| LIN2-D-7.1 | 対角化 | `Pending.DiagonalizableGoal`; `diagonalizable_matrix_iff`。 |
| LIN2-D-8.1 | 最大公約多項式 | `Pending.MonicGCDGoal` のモニック・約数条件、Mathlib `IsCoprime`。 |
| LIN2-D-8.4 | 一般固有空間と冪零作用素 | `Module.End.genEigenspace`, `IsNilpotent`, `LinearMap.ker`; `generalized_eigenspace_kernel`, `primary_restriction_nilpotent`。 |
| LIN2-D-9.1 | 冪零鎖 | `Pending.JordanData` の基底作用、`jordan_chain_exact_length`。鎖長と基底作用は対応。個別の行列 J_s の明示的な定義と成分公式は要追加。 |
| LIN2-D-10.1 | 内積空間 | `InnerProductSpace`, `inner`, `norm`。Mathlibは第二変数線形、原稿は第一変数線形なので引数を交換。 |
| LIN2-D-10.5 | 直交と正規直交基底 | `Orthonormal`, `OrthonormalBasis`、`inner 𝕜 x y = 0`。 |
| LIN2-D-11.1 | 直交補空間 | `Submodule.orthogonal`。 |
| LIN2-D-11.3 | 直交射影 | `Submodule.starProjection`; `projection_basis_formula`。 |
| LIN2-D-12.1 | 随伴写像 | `LinearMap.adjoint`; `adjoint_relation`, `adjoint_unique`。 |
| LIN2-D-12.5 | 自己随伴・正規・ユニタリ | `LinearMap.IsSymmetric`, `IsStarNormal`、`T.adjoint.comp T=1 ∧ T.comp T.adjoint=1`。 |
| LIN2-D-13.4 | 正作用素 | `LinearMap.IsPositive`、厳密正値は `∀ x, x ≠ 0 → 0 < RCLike.re (inner 𝕜 (T x) x)`。 |
| LIN2-D-14.2 | 特異値 | `LinearMap.singularValues`; `singular_values_gram`, `singular_values_sorted`, `singular_values_rank`。 |
| LIN2-D-15.1 | 二次形式 | `dotProduct x (Matrix.mulVec A x)` と `symmetric_quadratic_form`, `principal_axis_diagonal`。一般の対称双線形形式からの構成と対称行列表示の対応を補足する必要あり。 |
| LIN2-D-15.6 | Frobeniusノルム | `Pending.FrobeniusSq`; `frobenius_matrix_entries`, `frobenius_norm_axioms_full`。ノルムは二乗の平方根。 |

## 命題・定理・系63件の対応候補

宣言名と監査指定の存在を確認した対応表。原稿の証明との完全な一致を認定しない。

| 知識ID | 名称 | Lean宣言 | 状態 |
|---|---|---|---|
| LIN2-P-1.2 | 商空間の線形性 | `quotient_dimension`, `quotient_kernel`, `quotient_surjective` | v029監査済みの対応候補 |
| LIN2-T-1.3 | 商写像の普遍性 | `quotient_universal` | v029監査済みの対応候補 |
| LIN2-C-1.4 | 線形写像の準同型定理 | `first_isomorphism` | v029監査済みの対応候補 |
| LIN2-T-1.7 | 双対基底 | `dual_coordinate_unique`, `dual_coordinate_delta`, `dual_basis_exists`, `dual_dimension` | v029監査済みの対応候補 |
| LIN2-P-2.2 | 双対の演算法則 | `dual_identity`, `dual_composition`, `dual_linearity` | v029監査済みの対応候補 |
| LIN2-T-2.3 | 双対写像の行列 | `dual_transpose_matrix`, `dual_transpose_entries` | v029監査済みの対応候補 |
| LIN2-T-2.5 | 零化空間と次元 | `annihilator_dimension`, `quotient_dual`, `quotient_dual_natural_range`, `double_annihilator` | v029監査済みの対応候補 |
| LIN2-T-2.6 | 核・像の双対関係 | `dual_kernel`, `dual_range`, `dual_rank` | v029監査済みの対応候補 |
| LIN2-C-2.7 | 双対による単射・全射の交換 | `dual_injectivity_equivalence`, `dual_surjectivity_equivalence` | v029監査済みの対応候補 |
| LIN2-T-2.8 | 二重双対 | `bidual_evaluation_isomorphism`, `bidual_naturality` | v029監査済みの対応候補 |
| LIN2-P-3.2 | 多項式の基本演算 | `polynomial_ring_laws`, `polynomial_degree_mul` | v029監査済みの対応候補 |
| LIN2-T-3.3 | 多項式の除法 | `polynomial_division_unique_full` | v029監査済みの対応候補 |
| LIN2-C-3.4 | 因数定理 | `polynomial_factor`, `polynomial_root_count` | v029監査済みの対応候補 |
| LIN2-P-3.6 | 代入の演算法則 | `polynomial_evaluation`, `polynomial_evaluation_commutes` | v029監査済みの対応候補 |
| LIN2-P-3.8 | 多項式による不変部分空間 | `polynomial_kernel_invariant`, `polynomial_image_invariant`, `invariant_polynomial_full` | v029監査済みの対応候補 |
| LIN2-T-3.9 | 最小多項式 | `minimal_polynomial_unique`, `minpoly_divisibility` | v029監査済みの対応候補 |
| LIN2-P-4.3 | 特性多項式の基本性質 | `characteristic_polynomial`, `characteristic_basis_independence`, `eigenvalue_characteristic_root` | v029監査済みの対応候補 |
| LIN2-P-4.4 | 多項式と固有ベクトル | `eigenvector_polynomial`, `eigenvalue_minpoly_root` | v029監査済みの対応候補 |
| LIN2-T-4.5 | 異なる固有空間の直和 | `eigenspaces_independent` | v029監査済みの対応候補 |
| LIN2-C-4.6 | 幾何重複度の評価 | `geometric_multiplicity_full` | v029監査済みの対応候補 |
| LIN2-P-5.1 | 複素数の冪根 | `complex_nth_root`, `complex_nth_root_from_log` | 新規コードを含む・未検証 |
| LIN2-P-5.2 | 多項式の絶対値の最小点 | `complex_polynomial_minimum`, `complex_polynomial_minimum_from_growth` | 新規コードを含む・未検証 |
| LIN2-T-5.3 | 代数学の基本定理 | `complex_polynomial_root`, `complex_monic_factorization` | v029監査済みの対応候補 |
| LIN2-C-5.4 | 複素作用素の固有値存在 | `eigenvalue_exists_complex` | v029監査済みの対応候補 |
| LIN2-P-6.2 | 不変旗の特徴づけ | `flag_equivalence_full`, `complete_flag_endpoints` | 新規コードを含む・未検証 |
| LIN2-T-6.3 | 複素作用素の三角化 | `complex_triangularization_full`, `complex_flag_by_quotient_induction`, `complex_triangularization_printed_proof` | 新規コードを含む・未検証 |
| LIN2-T-6.4 | Cayley–Hamiltonの定理 | `cayley_hamilton` | v029監査済みの対応候補 |
| LIN2-C-6.5 | 最小多項式と特性多項式 | `minimal_divides_characteristic`, `minpoly_degree_bound` | v029監査済みの対応候補 |
| LIN2-T-7.2 | 対角化の判定 | `diagonalization_criterion_full`, `diagonalizable_matrix_iff` | 新規コードを含む・未検証 |
| LIN2-C-7.3 | スペクトル射影の多項式表示 | `spectral_projection_full` | 新規コードを含む・未検証 |
| LIN2-T-8.2 | Bézout恒等式 | `monic_gcd_full` | v029監査済みの対応候補 |
| LIN2-T-8.3 | 互いに素な因子による核の分解 | `coprime_kernel_sup`, `coprime_kernel_disjoint`, `coprime_kernel_direct_sum` | 新規コードを含む・未検証 |
| LIN2-T-8.5 | 一次分解 | `primary_decomposition_full`, `primary_restriction_nilpotent` | 新規コードを含む・未検証 |
| LIN2-C-8.6 | 一般固有空間の安定化 | `primary_factor_kernel_stabilization` | 新規コードを含む・未検証 |
| LIN2-T-9.2 | 冪零作用素の鎖基底 | `nilpotent_chain_basis_full`, `jordan_chain_exact_length` | 新規コードを含む・未検証 |
| LIN2-T-9.3 | Jordan標準形 | `complex_jordan_full` | v029監査済みの対応候補 |
| LIN2-C-9.4 | 標準形と二つの多項式 | `jordan_polynomial_full` | 新規コードを含む・未検証 |
| LIN2-T-10.3 | Cauchy–Schwarzの不等式 | `cauchy_schwarz`, `cauchy_schwarz_equality_full` | v029監査済みの対応候補 |
| LIN2-C-10.4 | ノルムと三角不等式 | `norm_homogeneous`, `triangle`, `pythagoras` | v029監査済みの対応候補 |
| LIN2-T-10.6 | Gram–Schmidtの直交化 | `gram_schmidt_orthonormal`, `gram_schmidt_normalized_prefix`, `orthonormal_basis_exists` | v029監査済みの対応候補 |
| LIN2-C-10.7 | 正規直交座標 | `orthonormal_expansion`, `parseval` | v029監査済みの対応候補 |
| LIN2-T-11.2 | 直交分解 | `orthogonal_decomposition`, `projection_basis_formula`, `projection_residual` | v029監査済みの対応候補 |
| LIN2-P-11.4 | 直交射影の基本性質 | `projection_idempotent`, `projection_range_kernel`, `projection_contraction` | v029監査済みの対応候補 |
| LIN2-T-11.5 | 最良近似 | `projection_unique_minimizer` | v029監査済みの対応候補 |
| LIN2-T-11.6 | 有限次元Riesz表現 | `riesz_algebraic`, `algebraic_riesz_conjugate_bijection`, `riesz_basis_formula` | 新規コードを含む・未検証 |
| LIN2-T-12.2 | 随伴の存在・行列表示 | `adjoint_unique`, `adjoint_relation`, `adjoint_matrix` | v029監査済みの対応候補 |
| LIN2-P-12.3 | 随伴の演算法則 | `adjoint_involutive`, `adjoint_composition`, `adjoint_conjugate_linear` | v029監査済みの対応候補 |
| LIN2-T-12.4 | 随伴の核と像 | `adjoint_kernel_range`, `adjoint_range_kernel`, `adjoint_square_kernel` | v029監査済みの対応候補 |
| LIN2-P-12.6 | ユニタリ作用素の特徴づけ | `unitary_criterion_full`, `unitary_basis_full` | v029監査済みの対応候補 |
| LIN2-P-12.7 | 正規作用素のノルム等式 | `normal_norm`, `normal_shift_full`, `normal_kernel_adjoint` | v029監査済みの対応候補 |
| LIN2-P-12.9 | 一般の基底における随伴 | `gram_matrix_adjoint_full` | 新規コードを含む・未検証 |
| LIN2-T-13.1 | 複素正規作用素のスペクトル定理 | `complex_normal_spectral_full` | v029監査済みの対応候補 |
| LIN2-T-13.2 | 実自己随伴作用素のスペクトル定理 | `selfadjoint_spectral_equivalence` | v029監査済みの対応候補 |
| LIN2-C-13.3 | 直交スペクトル分解 | `orthogonal_spectral_sum_full`, `orthogonal_projection_eq_lagrange`, `orthogonal_spectral_polynomial_full` | 新規コードを含む・未検証 |
| LIN2-P-13.5 | 正作用素の固有値判定 | `positive_eigenvalues_equivalence`, `gram_positive` | v029監査済みの対応候補 |
| LIN2-T-14.1 | 正作用素の平方根 | `positive_operator_square_root` | v029監査済みの対応候補 |
| LIN2-T-14.3 | 特異値分解 | `svd_full_basis`, `svd_rectangular_matrix`, `svd_with_gram_basis`, `svd_in_fixed_orthonormal_coordinates` | 新規コードを含む・未検証 |
| LIN2-C-14.4 | 作用素ノルム | `operator_norm_max_singular` | v029監査済みの対応候補 |
| LIN2-T-14.5 | 極分解 | `polar_decomposition_full`, `polar_bijective_unitary` | v029監査済みの対応候補 |
| LIN2-T-15.2 | 主軸変換 | `principal_axes_full` | 新規コードを含む・未検証 |
| LIN2-T-15.4 | 最小二乗法 | `normal_equation_minimizers`, `least_squares_unique_minimum_norm`, `least_squares_svd_formula_full` | v029監査済みの対応候補 |
| LIN2-P-15.7 | Frobeniusノルムの不変性 | `frobenius_full`, `frobenius_norm_axioms_full`, `frobenius_matrix_entries` | 新規コードを含む・未検証 |
| LIN2-T-15.8 | 最良低階数近似 | `eckart_young_full`, `eckart_young_exists`, `eckart_young_in_singular_bases` | 新規コードを含む・未検証 |

## 今回補完した事項

- 原稿の三角化証明（商空間による次元帰納法）を追加。Jordan標準形を利用する別証明も保持。
- 一次分解の制限作用素の冪零性、互いに素な因子の核の直和、旗の端点と狭義包含、対角行列と固有基底の同値を追加。
- Riesz表現の具体的基底公式、共役線形全単射、任意の正規直交座標でのSVD、同じ固有値による直交射影の多項式表示、左右特異基底による最良低階数近似を追加。
- 複素数の冪根を対数・指数関数で構成し、多項式の絶対値の最小点を無限遠での増大とコンパクト性から示す証明を追加。従来のライブラリ依存の宣言も残す。

## 証明方法の相違と残作業

- 5.3: 現行の代数学の基本定理は Mathlib の Complex.exists_root を用いる。確認した上流実装はLiouvilleの定理を用いており、原稿の最小点における摂動による証明ではない。新規5.1/5.2を用いた原稿の証明の形式化が残る。
- 3.9: 既存 minpoly_monic はCayley–Hamiltonを利用しており、原稿のEnd(V)の次元による線形従属からの存在証明とは異なる。
- 6.4: MathlibのCayley–Hamiltonを利用。上流実装は余因子行列から出発するが、原稿の係数比較による望遠鏡和をこのファイルに再現したものではない。
- 8.2: EuclideanDomain.gcd の正規化とBézout恒等式を利用する。原稿の最小次数の線形結合の選択とは区別。
- 9.4: 特性多項式の重複度は一般固有空間の次元公式を利用し、最小多項式は互いに素な因子による核分解で証明する。原稿の有限等比和による可逆性の手順と異なる。
- 13.1: 全固有空間の直交補空間が零であることを示す別証明。13.2はMathlibの自己随伴スペクトル定理を利用。14.1はMathlibの連続汎関数計算による平方根を利用。これらの原稿記載の帰納法・構成を同一手順で形式化したとは扱わない。
- 定義9.1のJordanブロックの成分定義、定義15.1の一般対称双線形形式から行列への対応に補足の余地がある。
- 全63件の証明手順の一致・仮定と結論の厳密照合を完了扱いしない。例・例題・問は今回の63命題の件数に含めていない。
- Mathlib上流ファイルの参照はユーザー環境の固定リビジョンでの実行検証とは異なる。v038の実行は未実施。制作途中版として保存し、検証コマンドは発行しない。
