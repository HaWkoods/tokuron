# LIN2-051 最終点検記録（静的点検・完成認定保留）

- 固定コミット: `25439b4ed3c15dc3f76370d52fbd75a4c83b78a5`
- コードblob: `d8cfb38b5c9bc805469048a63deffe5f2a65aba5`
- 原稿blob: `9eadb97ee487cfa2a5af886cbd4936ec7a50e48e`
- 台帳blob: `95c21a6204f27490b350dbbfd6416879bc1fa563`
- README blob: `a65735b3de83cc23fbf8decebc9da70bdf52da8e`
- AGENTS blob: `a60c854f04fa36dda6305df4eb30cc6f067710dd`
- 公開PDF blob: `1b31e04cb46038c60df557ffd3137f765ab31efd`（GitHubからbase64取得済み。ページの視覚的な確認は未実施。本文照合はTeX正本による。）
- 24定義、17命題、33定理、13系の全87項目に対応候補がある。例・例題・問52件は今回の提出単位の対象外。
- 公理監査指定329件、重複なし。対応する宣言名の存在を確認。未監査の内部Jordan補助定理8件は主定理の依存性監査に含まれるものとして扱うが、個別の監査指定はない。
- v029の既存証明部分の同一性: true。233件は旧版で実行成功、新規96件は未実行。
- sorry/admit/独自axiom等の静的検出は0件。コメント内の語を除く。公理依存性の実行監査を代替しない。
- 原稿・台帳は変更しない。

## 点検で行った修正

- v050: 第7回の対角化判定の逆向きにおける、第8回の primary_decomposition_full への直接依存を除去。Lagrange.sum_basis と一次因子の積を用い、零次元の場合も区別した。
- v051: eckart_young_in_singular_bases を修正。固有基底条件を前件に持つ別のGoalだけを最後に返す形を改め、同じ特異基底の truncateOperator の階数、任意の低階数写像に対する上下の評価、二つの誤差の等号、階数以上での完全一致を直接結論にした。
- いずれも新規部分の修正であり、実行は未実施。

## 全24定義の対応

| 知識ID | 名称 | Lean上の対応 |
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
| LIN2-D-9.1 | 冪零鎖 | `Pending.JordanData` の基底作用、`jordan_chain_exact_length`。鎖長と基底作用は対応。`jordanBlock` および成分公式をv040で追加。 |
| LIN2-D-10.1 | 内積空間 | `InnerProductSpace`, `inner`, `norm`。Mathlibは第二変数線形、原稿は第一変数線形なので引数を交換。 |
| LIN2-D-10.5 | 直交と正規直交基底 | `Orthonormal`, `OrthonormalBasis`、`inner 𝕜 x y = 0`。 |
| LIN2-D-11.1 | 直交補空間 | `Submodule.orthogonal`。 |
| LIN2-D-11.3 | 直交射影 | `Submodule.starProjection`; `projection_basis_formula`。 |
| LIN2-D-12.1 | 随伴写像 | `LinearMap.adjoint`; `adjoint_relation`, `adjoint_unique`。 |
| LIN2-D-12.5 | 自己随伴・正規・ユニタリ | `LinearMap.IsSymmetric`, `IsStarNormal`、`T.adjoint.comp T=1 ∧ T.comp T.adjoint=1`。 |
| LIN2-D-13.4 | 正作用素 | `LinearMap.IsPositive`、厳密正値は `∀ x, x ≠ 0 → 0 < RCLike.re (inner 𝕜 (T x) x)`。 |
| LIN2-D-14.2 | 特異値 | `LinearMap.singularValues`; `singular_values_gram`, `singular_values_sorted`, `singular_values_rank`。 |
| LIN2-D-15.1 | 二次形式 | `dotProduct x (Matrix.mulVec A x)` と `symmetric_quadratic_form`, `principal_axis_diagonal`。`quadraticFromBilinear`, `quadratic_form_matrix` をv040で追加。 |
| LIN2-D-15.6 | Frobeniusノルム | `Pending.FrobeniusSq`; `frobenius_matrix_entries`, `frobenius_norm_axioms_full`。ノルムは二乗の平方根。 |

## 全63命題・定理・系の対応

台帳の全命題の本文と対応宣言の型を読み合わせた索引。複数宣言を合わせて結論に対応するもの、およびMathlibの定義・定理に依存するものを含む。型の実際の elaboration や原稿証明との完全一致を認定するものではない。旧版監査済みの対応候補は v029 のログに基づく履歴。

| 知識ID | 名称 | Lean宣言 | 状態 |
|---|---|---|---|
| LIN2-P-1.2 | 商空間の線形性 | `quotient_dimension`, `quotient_kernel`, `quotient_surjective` | v029監査済みの対応候補 |
| LIN2-T-1.3 | 商写像の普遍性 | `quotient_universal` | v029監査済みの対応候補 |
| LIN2-C-1.4 | 線形写像の準同型定理 | `first_isomorphism` | v029監査済みの対応候補 |
| LIN2-T-1.7 | 双対基底 | `dual_coordinate_unique`, `dual_coordinate_delta`, `dual_basis_exists`, `dual_dimension`, `dual_basis_delta_full` | 新規コードを含む・未検証 |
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
| LIN2-T-3.9 | 最小多項式 | `minimal_polynomial_unique`, `minpoly_divisibility`, `minimal_polynomial_by_least_degree`, `minimal_polynomial_printed_proof` | 新規コードを含む・未検証 |
| LIN2-P-4.3 | 特性多項式の基本性質 | `characteristic_polynomial`, `characteristic_basis_independence`, `eigenvalue_characteristic_root` | v029監査済みの対応候補 |
| LIN2-P-4.4 | 多項式と固有ベクトル | `eigenvector_polynomial`, `eigenvalue_minpoly_root` | v029監査済みの対応候補 |
| LIN2-T-4.5 | 異なる固有空間の直和 | `eigenspaces_independent` | v029監査済みの対応候補 |
| LIN2-C-4.6 | 幾何重複度の評価 | `geometric_multiplicity_full` | v029監査済みの対応候補 |
| LIN2-P-5.1 | 複素数の冪根 | `complex_nth_root`, `complex_nth_root_from_log` | 新規コードを含む・未検証 |
| LIN2-P-5.2 | 多項式の絶対値の最小点 | `complex_polynomial_minimum`, `complex_polynomial_minimum_from_growth` | 新規コードを含む・未検証 |
| LIN2-T-5.3 | 代数学の基本定理 | `complex_polynomial_root`, `complex_monic_factorization`, `complex_polynomial_root_from_minimum`, `complex_monic_factorization_by_induction` | 新規コードを含む・未検証 |
| LIN2-C-5.4 | 複素作用素の固有値存在 | `eigenvalue_exists_complex` | v029監査済みの対応候補 |
| LIN2-P-6.2 | 不変旗の特徴づけ | `flag_equivalence_full`, `complete_flag_endpoints` | 新規コードを含む・未検証 |
| LIN2-T-6.3 | 複素作用素の三角化 | `complex_triangularization_full`, `complex_flag_by_quotient_induction`, `complex_triangularization_printed_proof` | 新規コードを含む・未検証 |
| LIN2-T-6.4 | Cayley–Hamiltonの定理 | `cayley_hamilton`, `cayley_hamilton_printed_proof` | 新規コードを含む・未検証 |
| LIN2-C-6.5 | 最小多項式と特性多項式 | `minimal_divides_characteristic`, `minpoly_degree_bound` | v029監査済みの対応候補 |
| LIN2-T-7.2 | 対角化の判定 | `diagonalization_criterion_full`, `diagonalizable_matrix_iff`, `split_distinct_eigenspaces_span` | 新規コードを含む・未検証 |
| LIN2-C-7.3 | スペクトル射影の多項式表示 | `spectral_projection_full` | 新規コードを含む・未検証 |
| LIN2-T-8.2 | Bézout恒等式 | `monic_gcd_full`, `monic_gcd_by_least_degree` | 新規コードを含む・未検証 |
| LIN2-T-8.3 | 互いに素な因子による核の分解 | `coprime_kernel_sup`, `coprime_kernel_disjoint`, `coprime_kernel_direct_sum` | 新規コードを含む・未検証 |
| LIN2-T-8.5 | 一次分解 | `primary_decomposition_full`, `primary_restriction_nilpotent` | 新規コードを含む・未検証 |
| LIN2-C-8.6 | 一般固有空間の安定化 | `primary_factor_kernel_stabilization`, `primary_factor_kernel_stabilization_geometric` | 新規コードを含む・未検証 |
| LIN2-T-9.2 | 冪零作用素の鎖基底 | `nilpotent_chain_basis_full`, `jordan_chain_exact_length` | 新規コードを含む・未検証 |
| LIN2-T-9.3 | Jordan標準形 | `complex_jordan_full`, `complex_jordan_matrix_exists` | 新規コードを含む・未検証 |
| LIN2-C-9.4 | 標準形と二つの多項式 | `jordan_polynomial_full`, `jordan_polynomial_geometric` | 新規コードを含む・未検証 |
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
| LIN2-T-13.1 | 複素正規作用素のスペクトル定理 | `complex_normal_spectral_full`, `complex_normal_spectral_by_induction` | 新規コードを含む・未検証 |
| LIN2-T-13.2 | 実自己随伴作用素のスペクトル定理 | `selfadjoint_spectral_equivalence`, `real_selfadjoint_spectral_complexification_induction` | 新規コードを含む・未検証 |
| LIN2-C-13.3 | 直交スペクトル分解 | `orthogonal_spectral_sum_full`, `orthogonal_projection_eq_lagrange`, `orthogonal_spectral_polynomial_full` | 新規コードを含む・未検証 |
| LIN2-P-13.5 | 正作用素の固有値判定 | `positive_eigenvalues_equivalence`, `gram_positive` | v029監査済みの対応候補 |
| LIN2-T-14.1 | 正作用素の平方根 | `positive_operator_square_root`, `positive_operator_square_root_by_spectrum` | 新規コードを含む・未検証 |
| LIN2-T-14.3 | 特異値分解 | `svd_full_basis`, `svd_rectangular_matrix`, `svd_with_gram_basis`, `svd_in_fixed_orthonormal_coordinates` | 新規コードを含む・未検証 |
| LIN2-C-14.4 | 作用素ノルム | `operator_norm_max_singular`, `operator_norm_attained_on_unit_sphere`, `operator_norm_zero_dimensional_domain` | 新規コードを含む・未検証 |
| LIN2-T-14.5 | 極分解 | `polar_decomposition_full`, `polar_bijective_unitary` | v029監査済みの対応候補 |
| LIN2-T-15.2 | 主軸変換 | `principal_axes_full` | 新規コードを含む・未検証 |
| LIN2-T-15.4 | 最小二乗法 | `normal_equation_minimizers`, `least_squares_unique_minimum_norm`, `least_squares_svd_formula_full` | v029監査済みの対応候補 |
| LIN2-P-15.7 | Frobeniusノルムの不変性 | `frobenius_full`, `frobenius_norm_axioms_full`, `frobenius_matrix_entries` | 新規コードを含む・未検証 |
| LIN2-T-15.8 | 最良低階数近似 | `eckart_young_full`, `eckart_young_exists`, `eckart_young_in_singular_bases` | 新規コードを含む・未検証 |

## 完成認定を保留する具体的理由

1. 5.1–5.2: 原稿の極形式と実部・虚部へのBolzano–Weierstrassの適用を、対数・指数関数とコンパクト性による証明に置き換えている。主張は同じだが、既習知識の制約に従った原稿の証明そのものとは区別する。5.3は最小点摂動のコードを追加済みだが、有限係数和の評価を連続性で置換している。
2. 5.4: eigenvalue_exists_complex は Mathlib の T.exists_eigenvalue を直接使用する。新規の complex_polynomial_root_from_minimum と characteristic_basis_independence / eigenvalue_characteristic_root からの独立な証明へ接続していない。6.3・9.3・13.1等への依存経路も区別する。
3. 3.9・6.5: 最小次数の独立証明を追加済みだが、旧版の minpoly_monic は T.aeval_self_charpoly を利用する。旧版を保持しつつ、原稿準拠の経路を明示的に接続する必要がある。
4. 7.2: 一次分解への直接依存は修正したが、積が最小多項式を割る方向に Fintype.prod_dvd_of_coprime を使う。原稿の先行知識に基づく因子除去での証明とは区別する。
5. 9.4: 特性多項式の重複度は、原稿の三角行列の行列式ではなく一般固有空間の次元公式で検証している。最小多項式の部分の有限等比和への接続は追加済み。
6. 13.1–13.2: 固有空間全体の直交補を用いた次元帰納法であり、原稿の一次元固有ベクトルの直交補とは異なる。14.1の一意性も別の正平方根の固有基底上での比較を用いる。
7. その他の既存Mathlib定理を用いた宣言（例えば 3.3 の除法、4.6 の幾何重複度、10.6 のGram–Schmidt、12.2 の随伴）について、原稿の証明手順とライブラリ内部の証明の同一性は認定しない。すべての間接ライブラリ依存を静的に列挙したわけではない。
8. 今回は固定原稿のコード照合であり、Google Drive上の教科書の該当章の再査読は行っていない。ユーザーのVSCode固定環境での新規96件の実行は未実施。

結論: 主張の対応候補は87/87で、明示的な未着手目標はないが、原稿の証明経路の完全性を認定できないためREADMEの提出条件を保守的に適用し、途中版の実行コマンドは発行しない。数学的主張の検証と原稿の証明自体の形式化を分ける。
