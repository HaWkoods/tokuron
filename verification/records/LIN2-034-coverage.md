# LIN2-034 制作・対応照合記録（暫定）

固定コードコミット: `67d983929dd02c0b480626bc3c62cd69744aa449`  
コードblob: `9a556cdb9375da01e5c67968580dd1c36ab58273`  
原稿blob: `9eadb97ee487cfa2a5af886cbd4936ec7a50e48e`  
知識台帳blob: `95c21a6204f27490b350dbbfd6416879bc1fa563`

v029の233件の公理監査成功は履歴として保持する。v030–034で30件の監査対象を追加（合計263）。新規コードは未実行。既存原稿は変更していない。

明示的な11の未証明目標には対応する証明宣言を追加済み。不変旗と三角化の定義自体は単独の普遍的定理ではなく、同値性・複素作用素の三角化を証明対象とする。

## 命題・定理・系63件の対応候補

この表は宣言名と監査対象の存在を確認した索引であり、各命題の仮定・結論の同値性や原稿の証明手順との完全一致を認定するものではない。定義24件の対応照合、補足的な結論の精査は別途必要。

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
| LIN2-P-5.1 | 複素数の冪根 | `complex_nth_root` | v029監査済みの対応候補 |
| LIN2-P-5.2 | 多項式の絶対値の最小点 | `complex_polynomial_minimum` | v029監査済みの対応候補 |
| LIN2-T-5.3 | 代数学の基本定理 | `complex_polynomial_root`, `complex_monic_factorization` | v029監査済みの対応候補 |
| LIN2-C-5.4 | 複素作用素の固有値存在 | `eigenvalue_exists_complex` | v029監査済みの対応候補 |
| LIN2-P-6.2 | 不変旗の特徴づけ | `flag_equivalence_full` | 新規コードを含む・未検証 |
| LIN2-T-6.3 | 複素作用素の三角化 | `complex_triangularization_full` | 新規コードを含む・未検証 |
| LIN2-T-6.4 | Cayley–Hamiltonの定理 | `cayley_hamilton` | v029監査済みの対応候補 |
| LIN2-C-6.5 | 最小多項式と特性多項式 | `minimal_divides_characteristic`, `minpoly_degree_bound` | v029監査済みの対応候補 |
| LIN2-T-7.2 | 対角化の判定 | `diagonalization_criterion_full` | 新規コードを含む・未検証 |
| LIN2-C-7.3 | スペクトル射影の多項式表示 | `spectral_projection_full` | 新規コードを含む・未検証 |
| LIN2-T-8.2 | Bézout恒等式 | `monic_gcd_full` | v029監査済みの対応候補 |
| LIN2-T-8.3 | 互いに素な因子による核の分解 | `coprime_kernel_sup`, `coprime_kernel_disjoint` | v029監査済みの対応候補 |
| LIN2-T-8.5 | 一次分解 | `primary_decomposition_full` | 新規コードを含む・未検証 |
| LIN2-C-8.6 | 一般固有空間の安定化 | `primary_factor_kernel_stabilization` | 新規コードを含む・未検証 |
| LIN2-T-9.2 | 冪零作用素の鎖基底 | `nilpotent_chain_basis_full` | v029監査済みの対応候補 |
| LIN2-T-9.3 | Jordan標準形 | `complex_jordan_full` | v029監査済みの対応候補 |
| LIN2-C-9.4 | 標準形と二つの多項式 | `jordan_polynomial_full` | 新規コードを含む・未検証 |
| LIN2-T-10.3 | Cauchy–Schwarzの不等式 | `cauchy_schwarz`, `cauchy_schwarz_equality_full` | v029監査済みの対応候補 |
| LIN2-C-10.4 | ノルムと三角不等式 | `norm_homogeneous`, `triangle`, `pythagoras` | v029監査済みの対応候補 |
| LIN2-T-10.6 | Gram–Schmidtの直交化 | `gram_schmidt_orthonormal`, `gram_schmidt_normalized_prefix`, `orthonormal_basis_exists` | v029監査済みの対応候補 |
| LIN2-C-10.7 | 正規直交座標 | `orthonormal_expansion`, `parseval` | v029監査済みの対応候補 |
| LIN2-T-11.2 | 直交分解 | `orthogonal_decomposition`, `projection_basis_formula`, `projection_residual` | v029監査済みの対応候補 |
| LIN2-P-11.4 | 直交射影の基本性質 | `projection_idempotent`, `projection_range_kernel`, `projection_contraction` | v029監査済みの対応候補 |
| LIN2-T-11.5 | 最良近似 | `projection_unique_minimizer` | v029監査済みの対応候補 |
| LIN2-T-11.6 | 有限次元Riesz表現 | `riesz_algebraic` | v029監査済みの対応候補 |
| LIN2-T-12.2 | 随伴の存在・行列表示 | `adjoint_unique`, `adjoint_relation`, `adjoint_matrix` | v029監査済みの対応候補 |
| LIN2-P-12.3 | 随伴の演算法則 | `adjoint_involutive`, `adjoint_composition`, `adjoint_conjugate_linear` | v029監査済みの対応候補 |
| LIN2-T-12.4 | 随伴の核と像 | `adjoint_kernel_range`, `adjoint_range_kernel`, `adjoint_square_kernel` | v029監査済みの対応候補 |
| LIN2-P-12.6 | ユニタリ作用素の特徴づけ | `unitary_criterion_full`, `unitary_basis_full` | v029監査済みの対応候補 |
| LIN2-P-12.7 | 正規作用素のノルム等式 | `normal_norm`, `normal_shift_full`, `normal_kernel_adjoint` | v029監査済みの対応候補 |
| LIN2-P-12.9 | 一般の基底における随伴 | `gram_matrix_adjoint_full` | 新規コードを含む・未検証 |
| LIN2-T-13.1 | 複素正規作用素のスペクトル定理 | `complex_normal_spectral_full` | v029監査済みの対応候補 |
| LIN2-T-13.2 | 実自己随伴作用素のスペクトル定理 | `selfadjoint_spectral_equivalence` | v029監査済みの対応候補 |
| LIN2-C-13.3 | 直交スペクトル分解 | `orthogonal_spectral_sum_full`, `orthogonal_projection_eq_lagrange` | 新規コードを含む・未検証 |
| LIN2-P-13.5 | 正作用素の固有値判定 | `positive_eigenvalues_equivalence`, `gram_positive` | v029監査済みの対応候補 |
| LIN2-T-14.1 | 正作用素の平方根 | `positive_operator_square_root` | v029監査済みの対応候補 |
| LIN2-T-14.3 | 特異値分解 | `svd_full_basis`, `svd_rectangular_matrix` | 新規コードを含む・未検証 |
| LIN2-C-14.4 | 作用素ノルム | `operator_norm_max_singular` | v029監査済みの対応候補 |
| LIN2-T-14.5 | 極分解 | `polar_decomposition_full`, `polar_bijective_unitary` | v029監査済みの対応候補 |
| LIN2-T-15.2 | 主軸変換 | `principal_axes_full` | 新規コードを含む・未検証 |
| LIN2-T-15.4 | 最小二乗法 | `normal_equation_minimizers`, `least_squares_unique_minimum_norm`, `least_squares_svd_formula_full` | v029監査済みの対応候補 |
| LIN2-P-15.7 | Frobeniusノルムの不変性 | `frobenius_full`, `frobenius_norm_axioms_full`, `frobenius_matrix_entries` | 新規コードを含む・未検証 |
| LIN2-T-15.8 | 最良低階数近似 | `eckart_young_full` | v029監査済みの対応候補 |

## 要精査事項

- 6.3: Jordan標準形から三角化する別証明。原稿の商空間を用いた次元帰納法とは異なる。
- 8.5: 制限作用素の冪零性を明示する補足を確認する。
- 11.6: 複素の場合の共役線形全単射を明示的に形式化する。
- 13.3: 直交射影の多項式表示とスペクトル分解の仮定・結論の接続を確認する。
- 14.3: 特異基底での長方形対角表示と任意の正規直交座標での UΣV† 表示を区別する。
- 15.8: 固有基底を用いた最適性とSVDの存在の接続を確認する。
- Mathlib定理を用いた検証と原稿の証明そのものの形式化は区別する。全63件の証明手順と全24定義の厳密照合を完了としない。
- v034の実行結果は未受領。制作途中版のため提出コマンドは発行しない。
