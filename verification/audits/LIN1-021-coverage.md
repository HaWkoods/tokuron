# LIN1 原稿・形式化対応監査（第1版）

- 原稿 blob: `90735d030c4bfde2056b601942712826f9323e51`
- 形式化 blob: `d61c6e7e24b27993e1253790520c267a60583d8e`（LIN1-021）
- 実行・公理検査: 122/122, error 0, warning 0, sorryAx 0
- 原稿の定理・命題・系 62 件を講義順に照合。定義、例、演習は件数外。
- 状態は内容の対応に関する一次監査であり、個々の証明の形式化や先行講義のみからの導出を認定しない。対応欄の空白は未検査。Mathlib の型クラスに含まれる公理と原稿の具体的構成を区別する。

## 第1回 数ベクトルとスカラー

| 原稿の主張 | LIN1-021 の検査対象 | 対応・留保 |
|---|---|---|
| 体の基本法則 | `scalar_laws` | 概ね対応 |
| 数ベクトルの演算法則 | — | 型クラスの公理として暗黙に成立するが座標表示との対応は未検査 |
| 直線の媒介変数の単射性 | `line_parameter_injective` | 対応 |

## 第2回 行列と行列演算

| 原稿の主張 | LIN1-021 の検査対象 | 対応・留保 |
|---|---|---|
| 行列演算の法則 | `matrix_assoc`, `matrix_distrib`, `matrix_remaining_distrib`, `matrix_scalar_product`, `matrix_identity_product` | 対応 |
| 転置の法則 | `transpose_product`, `transpose_add_involution` | 対応 |
| 逆行列の一意性と積 | `inverse_unique`, `inverse_product` | 対応 |

## 第3回 連立一次方程式

| 原稿の主張 | LIN1-021 の検査対象 | 対応・留保 |
|---|---|---|
| 行基本変形と解集合 | `swap_equations`, `row_add_preserves_equations`, `row_scale_preserves_equation`, `rectangular_row_operation` | 方程式単位と可逆左積を検査。拡大係数行列での具体的な変形との橋渡しは未検査 |
| 階段形への変形 | `echelon_exists`, `invertible_row_factorization` | 可逆左積と有限因子分解を検査。対角因子を個別行の拡大に分解する部分と消去の手続きの形式化は未完 |
| 解の存在判定と自由変数 | `solution_iff_augmented_rank`, `matrix_rank_nullity`, `echelon_pivot_count` | 階数による判定と核の次元を検査。後退代入の存在・一意性の直接形式化は未完 |

## 第4回 Gauss消去法

| 原稿の主張 | LIN1-021 の検査対象 | 対応・留保 |
|---|---|---|
| 簡約階段形への変形 | `reduced_echelon_exists`, `RREFSource.exists_isReducedRowEchelon_rowEquivalent`, `invertible_row_factorization` | 座標基底による別証明。有限行基本変形と消去過程の対応は未完 |
| 基本行列の表現と可逆性 | `rectangular_row_operation`, `invertible_row_factorization` | 行操作ごとの具体的な行列表示・逆行列は未検査 |
| 逆行列の計算 | `right_inverse_is_left_inverse`, `nonzero_det_iff_unit`, `inverse_unique`, `reduced_echelon_exists` | 同値条件の直接形式化と拡大行列の計算は未完 |
| 片側逆行列 | `right_inverse_is_left_inverse` | 対応 |
| 非斉次方程式の解 | `affine_solution` | 対応 |

## 第5回 線形空間

| 原稿の主張 | LIN1-021 の検査対象 | 対応・留保 |
|---|---|---|
| 零元・逆元の一意性とスカラー法則 | `zero_smul_vector`, `vector_zero_scalar`, `vector_neg_one`, `vector_smul_zero_iff` | 零元・逆元の一意性の独立した検査なし |
| 部分空間の判定 | — | 具体的な集合を Submodule に構成する同値は未検査 |

## 第6回 生成と線形独立

| 原稿の主張 | LIN1-021 の検査対象 | 対応・留保 |
|---|---|---|
| 生成部分空間の最小性 | `span_minimal`, `span_contains` | 対応 |
| 線形従属の特徴づけ | — | 未検査 |
| 独立列への追加条件 | — | 未検査 |
| 交換補題 | `exchange_card_bound`, `exchange_basis_from_generators`, `basis_extension_inside_span` | 個数の不等式と基底抽出を検査。重複を許す生成列での厳密な置換の主張は未検査 |

## 第7回 基底と次元

| 原稿の主張 | LIN1-021 の検査対象 | 対応・留保 |
|---|---|---|
| 基底と座標表示の一意性 | `basis_coordinates` | 基底から座標の復元を検査。逆方向と一意性の全体は未検査 |
| 基底の存在と拡張 | `finite_basis_exists`, `basis_extension_inside_span` | 有限次元の型クラスを前提とする。有限生成との定義対応が必要 |
| 次元の一意性 | `finite_basis_card`, `basis_card_equality` | 対応 |
| 部分空間の次元と基底の判定 | `subspace_dimension_bound`, `subspace_equal_of_same_dim`, `independent_full_span`, `spanning_card_bound` | 生成列が基底となる方向等を直接には検査していない |

## 第8回 部分空間の和

| 原稿の主張 | LIN1-021 の検査対象 | 対応・留保 |
|---|---|---|
| 和・共通部分の部分空間性と最小性 | `span_union_eq`, `span_minimal` | Submodule の演算との対応を別途明示する |
| 次元公式 | `sum_intersection_dimension` | 加法形で検査。原稿の仮定は U,W の有限次元であり ambient 有限次元より弱い |
| 直和の特徴づけ | `direct_decomposition_unique` | 分解の一意性の十分方向のみ検査 |
| 補空間の存在 | `subspace_complement` | 対応 |

## 第9回 線形写像

| 原稿の主張 | LIN1-021 の検査対象 | 対応・留保 |
|---|---|---|
| 零元と有限線形結合の保存 | `map_finite_sum` | 有限和のみ。スカラー付きの結論と零の明示的な検査なし |
| 核・像と単射・全射 | `kernel_injective`, `map_surjective` | 核・像の部分空間性は型として表現 |
| 合成と線形写像の空間 | `linear_composition` | 合成の線形性の一部。点ごとの演算の確認は未検査 |
| 逆写像の線形性 | — | 未検査 |
| 基底による線形写像の決定 | `basis_map_exists`, `basis_map_unique` | 対応 |

## 第10回 次元定理

| 原稿の主張 | LIN1-021 の検査対象 | 対応・留保 |
|---|---|---|
| 次元定理 | `rank_nullity` | 対応。有限次元性は型クラス推論により使用 |
| 同次元での単射・全射・同型 | `equal_dimension_injective_surjective` | 単射と全射の同値を検査。同型への橋渡しは未検査 |
| 階段形・行階数と列階数 | `echelon_pivot_count`, `row_column_rank`, `row_rank_of_spanning_rows`, `rank_preserved_left` | 主要帰結は対応。原稿の後退代入による証明とは異なる |
| 解の存在と階数・自由変数 | `solution_iff_augmented_rank`, `matrix_rank_nullity`, `echelon_pivot_count` | 拡大列の生成空間の次元で検査。自由変数の全パラメータ化は未完 |

## 第11回 行列表示

| 原稿の主張 | LIN1-021 の検査対象 | 対応・留保 |
|---|---|---|
| 座標写像の同型と次元による分類 | `basis_coordinates`, `finite_basis_card` | 復元と次元のみ。座標同型および分類の iff を直接検査していない |
| 行列表示の基本公式 | `matrix_representation_coordinates`, `matrix_representation_composition` | 対応 |
| 線形写像空間の次元と階数 | `linear_map_space_dimension`, `matrix_representation_rank` | 対応 |
| 基底変換 | `change_basis_inverse`, `change_basis_representation`, `matrix_representation_coordinates` | 主要公式を検査。逆行列記号への同一視の明示は残る |

## 第12回 Euclid内積

| 原稿の主張 | LIN1-021 の検査対象 | 対応・留保 |
|---|---|---|
| 標準内積の性質 | — | 一般内積空間の構造を前提とする。座標の和からの公理検証なし |
| Cauchy–Schwarzと等号 | `inner_cauchy_schwarz`, `cauchy_schwarz_equality` | 等号は零またはスカラー倍で表現。二元の線形従属との明示的な同値は未検査 |
| 三角不等式 | `norm_triangle`, `norm_reverse_triangle` | 対応 |
| 行列によるノルム評価 | — | Frobenius 型の評価は未検査 |
| 直交系の独立性と係数 | `orthogonal_family_independent`, `orthonormal_coefficient` | 対応。実内積の対称性で原稿の順序と一致 |
| Gram–Schmidt | `gram_schmidt_orthogonal`, `gram_schmidt_nonzero`, `gram_schmidt_prefix_span`, `normalized_gram_schmidt`, `normalized_gram_schmidt_prefix`, `orthogonalization_step` | 主要帰結を検査。原稿の正規化付き再帰式との直接照合は未完 |
| 直交射影 | `pythagorean`, `nearest_orthogonal_point`, `nearest_orthogonal_unique`, `orthonormal_coefficient` | 最小性・一意性は直交性を仮定して検査。射影の存在と公式から直交性を導く部分は未検査 |

## 第13回 行列式の定義

| 原稿の主張 | LIN1-021 の検査対象 | 対応・留保 |
|---|---|---|
| 交代形式の変数交換 | `alternating_swap` | 対応 |
| 置換の符号 | `determinant_leibniz` | 転倒数による符号と Mathlib の符号との対応・逆置換の符号は未検査 |
| 行列式の存在・一意性・Leibniz公式 | `alternating_determinant_normalized`, `alternating_determinant_unique`, `determinant_basis_matrix`, `determinant_leibniz` | 対応。ただし符号の定義の橋渡しが必要 |
| 任意の交代形式の特徴づけ | `alternating_determinant_multiple`, `determinant_basis_matrix` | 対応 |
| 三角行列の行列式 | `det_upper_triangular`, `det_lower_triangular` | 対応 |

## 第14回 行列式の性質

| 原稿の主張 | LIN1-021 の検査対象 | 対応・留保 |
|---|---|---|
| 積公式 | `determinant_product` | 対応 |
| 転置公式 | `determinant_transpose` | 対応 |
| 可逆性の判定 | `nonzero_det_iff_unit`, `det_inverse_formula` | 対応 |
| 余因子展開 | `row_cofactor_expansion`, `column_cofactor_expansion` | 対応。添字 Fin の0始まりから1始まりへの対応を明示 |
| 余因子行列と逆行列 | `adjugate_product`, `adjugate_product_other`, `cramer_adjugate_solution` | 両積は検査。逆行列の表示の直接宣言なし |

## 第15回 行列式の応用

| 原稿の主張 | LIN1-021 の検査対象 | 対応・留保 |
|---|---|---|
| Cramerの公式 | `cramer_column_formula`, `nonzero_det_iff_unit` | 解の公式を検査。存在・一意性は可逆性から従うが直接宣言なし |
| 階数と小行列式 | `nonzero_minor_rank_lower_bound`, `exists_nonzero_minor_of_rank` | 両方向対応 |
| 平行体の体積 | `parallelepiped_volume`, `singular_parallelepiped_volume_zero`, `unit_cube_volume` | Lean は Lebesgue 測度。原稿は底面×高さによる再帰的幾何体積。定義同値の検査は未完 |
| 線形変換による体積変換 | `matrix_volume_image`, `invertible_matrix_volume_pushforward` | 測度の結論を検査。幾何体積との橋渡しが未完 |

## 原稿の修訂事項（優先順位順）

1. 第1回: 二項演算、結合律、交換律、単位元、逆元、差、商、有限和・積、直積、合成、恒等写像、逆写像などの記号と用語を初出前に定義する。体の単位元・逆元の一意性を述べる。有限体の例は剰余演算の公理と素数による消去の根拠を補う。
2. 第3–4回: Gauss 消去法の帰納法を明確化し、行基本変形を適用する対象、空行列、階段形の定義、後退代入の一意性を明示する。後続の基底や行列式を証明に用いない。
3. 第5–9回: 有限列と集合の生成・独立の違い、任意の集合の基底、空列、写像の点ごとの演算を明確化。交換補題の r=0 の場合を含める。第7回の対称行列の演習の前に対称行列を定義する。
4. 第10–11回: 行の生成空間が行基本変形で不変な理由と後退代入の線形性を補う。線形写像 T_A の定義を確認。階数・退化次数は定義域の有限次元性を明示。座標写像による次元の保存を証明する。
5. 第12回: ノルム・長さ、正規直交基底、直交射影の用語を定義し、等号条件の逆方向と射影の直交性を明示する。
6. 第13–14回: 上・下三角行列、対角成分、Leibniz公式という名称を初出前に定義する。行基本変形と行列式の関係は可逆性の判定で用いる前に証明し、余因子行列から逆行列を得る最後の式も明示する。
7. 第15回: 幾何体積の再帰的定義は測度と同一視せず、直交射影で高さを定義する。Gram–Schmidt による原稿の証明はこの定義で完結させる。測度版の形式検証は別の主張として管理する。
8. 全体: A5 判への変更、数式の折返し、見出し・本文・数学者名の立体表記、図版・参照の検査。原稿を変更した場合はこの対応表の版も更新する。

## 判定

LIN1-021 の実行成功は記録済み。原稿全体の statement_verified / proof_verified を一括付与しない。未照合項目を残したまま公開用原稿の証明検証完了と表示してはならない。
