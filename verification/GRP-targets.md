# GRP 現行形式化対応表 012（再検証候補・未実行）

固定原稿 blob `4d03664b0a2353e86e99dfd0d84c8af1e418d7ad`、知識台帳 blob `54438c15ede377ad83f4093e29489e79767e2cfd`、Lean blob `22d6f9e7d6d9f72a051b7d152cee47b05a29a47e`。

対象81件。下表は原稿の仮定・結論と候補宣言の対応を静的に整理したもの。全宣言は未実行。宣言名があることは完全な定式化・証明の成功を意味しない。未解答の問15件は対象外。別証明の相違は GRP-coverage.md を参照。原稿・台帳は変更していない。

| ID | 原稿の名称 | 対応宣言（候補） | 残余の確認事項 |
|---|---|---|---|
| GRP-D-1.1 | 群 | `LectureGroup`、`LectureAbelian`、`groupOrder` | 型検査・仮定と結論の再確認 |
| GRP-P-1.2 | 単位元・逆元と消去律 | `unit_unique`、`inverse_unique`、`inverse_product`、`cancellation` | 型検査・仮定と結論の再確認 |
| GRP-P-1.3 | 整数冪 | `integer_powers`、`power_recursion` | 型検査・仮定と結論の再確認 |
| GRP-P-1.4 | 加法群・乗法群・置換群・一般線形群 | `integer_group`、`vector_group`、`field_units_group`、`permutation_group`、`matrix_group`、`linear_automorphism_group` | 型検査・仮定と結論の再確認 |
| GRP-W-1.5 | 非可換群の例 | `real_matrix_noncommute`、`real_gl2_noncommutative` | 型検査・仮定と結論の再確認 |
| GRP-D-2.1 | 部分群 | `LectureSubgroup` | 型検査・仮定と結論の再確認 |
| GRP-T-2.2 | 部分群判定法 | `subgroup_criterion` | 型検査・仮定と結論の再確認 |
| GRP-D-2.3 | 生成部分群 | `generated`、`generated_le_iff` | 型検査・仮定と結論の再確認 |
| GRP-P-2.4 | 生成部分群の具体形 | `subgroup_intersection`、`generated_as_intersection`、`generated_signed_words` | 型検査・仮定と結論の再確認 |
| GRP-D-2.5 | 中心と中心化群 | `centerOf`、`centralizerOf` | 型検査・仮定と結論の再確認 |
| GRP-P-2.6 | 中心化群は部分群 | `center_commutative`、`centralizer_membership` | 型検査・仮定と結論の再確認 |
| GRP-D-3.1 | 巡回群・元の位数 | `generatedBy`、`elementOrder`、`LectureCyclic`、`powers_membership` | 型検査・仮定と結論の再確認 |
| GRP-P-3.2 | 整数の部分群と Bézout の等式 | `integer_subgroup_cyclic`、`bezout_integer`、`integer_subgroup_nonnegative_generator` | 型検査・仮定と結論の再確認 |
| GRP-T-3.3 | 冪の一致条件 | `zpow_eq_iff_order_dvd`、`cyclic_order`、`infinite_order_powers` | 型検査・仮定と結論の再確認 |
| GRP-T-3.4 | 巡回群の部分群 | `cyclic_subgroup`、`cyclic_subgroup_unique`、`cyclic_subgroup_exists`、`cyclic_subgroup_exists_unique` | 型検査・仮定と結論の再確認 |
| GRP-C-3.5 | 冪の位数 | `order_of_power`、`order_of_integer_power` | 型検査・仮定と結論の再確認 |
| GRP-D-4.1 | 剰余類と指数 | `leftCosetSet`、`rightCosetSet`、`cosetIndex` | 型検査・仮定と結論の再確認 |
| GRP-P-4.2 | 剰余類分解 | `coset_membership_equiv`、`coset_equal_iff`、`coset_equiv`、`left_cosets_cover`、`left_cosets_disjoint_or_equal` | 型検査・仮定と結論の再確認 |
| GRP-T-4.3 | Lagrange の定理 | `lagrange` | 型検査・仮定と結論の再確認 |
| GRP-C-4.4 | 有限群の元の位数 | `element_order_divides`、`prime_order_cyclic` | 型検査・仮定と結論の再確認 |
| GRP-P-4.5 | 指数の乗法性 | `index_multiplicative` | 型検査・仮定と結論の再確認 |
| GRP-D-5.1 | 正規部分群 | `LectureNormal` | 型検査・仮定と結論の再確認 |
| GRP-P-5.2 | 正規性の判定 | `normal_conjugation`、`normal_index_two`、`normal_iff_cosets` | 型検査・仮定と結論の再確認 |
| GRP-T-5.3 | 商群の構成 | `quotient_group`、`quotient_operations` | 型検査・仮定と結論の再確認 |
| GRP-P-5.4 | 中心による商 | `center_normal`、`cyclic_center_quotient_comm` | 型検査・仮定と結論の再確認 |
| GRP-W-5.5 | 整数の合同類 | `zmod_cyclic`、`zmod_card`、`integer_quotient_zmod`、`integer_quotient_one_generates` | 型検査・仮定と結論の再確認 |
| GRP-D-6.1 | 準同型・核・像 | `LectureHom`、`LectureIso`、`homKernel`、`homImage` | 型検査・仮定と結論の再確認 |
| GRP-P-6.2 | 準同型の基本性質 | `hom_one_inv`、`hom_kernel_normal`、`hom_injective_iff`、`inverse_iso_mul` | 型検査・仮定と結論の再確認 |
| GRP-T-6.3 | 商群の普遍性 | `quotient_universal` | 型検査・仮定と結論の再確認 |
| GRP-T-6.4 | 第一準同型定理 | `first_isomorphism` | 型検査・仮定と結論の再確認 |
| GRP-W-6.5 | 行列式準同型 | `determinant_multiplicative`、`determinant_surjective`、`gl_det_quotient_equiv`、`determinant_kernel_description` | 型検査・仮定と結論の再確認 |
| GRP-C-6.6 | 巡回群の同型分類 | `finite_cyclic_model`、`infinite_cyclic_model` | 型検査・仮定と結論の再確認 |
| GRP-T-7.1 | 部分群対応定理 | `quotient_subgroup_correspondence`、`correspondence_map_comap`、`correspondence_comap_map`、`correspondence_normal`、`correspondence_inclusion` | 型検査・仮定と結論の再確認 |
| GRP-T-7.2 | 第二・第三準同型定理 | `second_isomorphism`、`third_isomorphism`、`subgroup_product_membership` | 型検査・仮定と結論の再確認 |
| GRP-D-7.3 | 直積 | `product_group`、`product_projection` | 型検査・仮定と結論の再確認 |
| GRP-T-7.4 | 内部直積 | `internal_direct_product` | 型検査・仮定と結論の再確認 |
| GRP-W-7.5 | 中国剰余型の同型 | `chinese_remainder` | 型検査・仮定と結論の再確認 |
| GRP-D-8.1 | 対称群と巡回置換 | `Symmetric`、`transposition`、`cyclicPermutation`、`orderedCycle`、`ordered_cycle_apply`、`ordered_cycle_fixes_outside`、`ordered_cycle_is_cycle` | 型検査未実行。 |
| GRP-T-8.2 | 互いに素な巡回置換への分解 | `cycle_factor_unique`、`permutation_order_lcm`、`cycle_factor_exists`、`ordered_cycle_rotate`、`ordered_cycle_equality` | 型検査・仮定と結論の再確認 |
| GRP-P-8.3 | 互換による生成 | `swaps_generate` | 型検査・仮定と結論の再確認 |
| GRP-D-8.4 | 符号と交代群 | `permSign`、`Alternating`、`alternating_kernel`、`lecturePermMatrix`、`lecture_perm_matrix_basis`、`lecture_perm_matrix_sign` | 原稿の向きに合わせた置換行列の候補を追加したが、基底への作用と符号の型検査を要する。 |
| GRP-P-8.5 | 符号と三巡回置換 | `alternating_card`、`three_cycles_generate`、`sign_surjective` | 型検査・仮定と結論の再確認 |
| GRP-W-8.6 | 二面体群 | `dihedral_card`、`dihedralPermHom`、`dihedralPerm_injective`、`dihedral_generated`、`dihedral_polygon_order` | 型検査・仮定と結論の再確認 |
| GRP-D-9.1 | 群作用 | `LectureAction` | 型検査・仮定と結論の再確認 |
| GRP-P-9.2 | 作用と置換準同型 | `action_to_hom`、`action_of_hom`、`action_of_hom_apply`、`action_hom_roundtrip`、`action_roundtrip_apply` | 型検査・仮定と結論の再確認 |
| GRP-T-9.3 | Cayley の定理 | `regular_perm_hom`、`regular_perm_injective`、`cayley_embedding` | 型検査・仮定と結論の再確認 |
| GRP-D-9.4 | 軌道・固定部分群 | `orbitOf`、`stabilizerOf`、`LectureTransitive` | 型検査・仮定と結論の再確認 |
| GRP-T-9.5 | 軌道・固定部分群定理 | `orbit_stabilizer`、`orbit_card_index`、`orbits_partition`、`orbit_representative`、`orbits_cover` | 型検査未実行。 |
| GRP-W-9.6 | 剰余類への作用 | `coset_action`、`coset_stabilizer` | 型検査・仮定と結論の再確認 |
| GRP-D-10.1 | 共役と正規化群 | `conjugationAction`、`normalizerOf`、`conjugacyClasses`、`conjugation_action_formula` | 型検査・仮定と結論の再確認 |
| GRP-P-10.2 | 共役作用の固定部分群 | `normalizer_contains`、`normal_in_normalizer`、`conjugation_stabilizer`、`subgroupConjugationAction`、`subgroup_action_stabilizer` | 型検査・仮定と結論の再確認 |
| GRP-T-10.3 | 類等式 | `orbit_partition_equiv`、`class_equation`、`conjugacy_card_centralizer_index` | 型検査・仮定と結論の再確認 |
| GRP-P-10.4 | 共役による置換の巡回型 | `permutation_conjugacy`、`fullCycleLengths`、`full_cycle_lengths_conjugacy`、`full_cycle_lengths_partition` | 型検査・仮定と結論の再確認 |
| GRP-W-10.5 | 非可換群の共役類 | `s3_group_card`、`s3_representative_unique`、`s3_representative_sizes`、`s3_center_trivial` | 代表元の有限計算が Lean で実行可能か未確認。 |
| GRP-D-11.1 | $p$ 群 | `LecturePGroup`、`fixedPointsOf`、`pgroup_card_iff` | 型検査・仮定と結論の再確認 |
| GRP-T-11.2 | 固定点の合同式 | `fixed_point_congruence` | 型検査・仮定と結論の再確認 |
| GRP-C-11.3 | $p$ 群の中心 | `pgroup_center_card`、`nontrivial_pgroup_center` | 型検査・仮定と結論の再確認 |
| GRP-T-11.4 | Cauchy の定理 | `cauchy` | 型検査・仮定と結論の再確認 |
| GRP-T-11.5 | 軌道数公式 | `burnside_count`、`burnside_quotient` | 型検査・仮定と結論の再確認 |
| GRP-D-12.1 | Sylow 部分群 | `LectureSylow`、`sylow_card`、`sylow_of_card` | 型検査・仮定と結論の再確認 |
| GRP-T-12.2 | Sylow の第一定理 | `sylow_exists`、`sylow_prime_power_exists` | 型検査・仮定と結論の再確認 |
| GRP-T-12.3 | Sylow の第二定理 | `p_subgroup_contained`、`sylow_conjugate` | 型検査・仮定と結論の再確認 |
| GRP-T-12.4 | Sylow の第三定理 | `sylow_count`、`sylow_unique_iff_normal`、`sylow_index_remainder`、`sylow_count_remainder` | 型検査未実行。 |
| GRP-W-12.5 | 位数15の群 | `sylow_count_15_five`、`sylow_count_15_three`、`group_order_fifteen_cyclic` | 型検査・仮定と結論の再確認 |
| GRP-P-13.1 | 互いに素な指数への分解 | `coprime_exponent_components`、`coprime_exponent_intersection`、`annihilatorSubgroup`、`coprime_exponent_direct_product` | 型検査・仮定と結論の再確認 |
| GRP-C-13.2 | 素数ごとの分解 | `primary_decomposition`、`chosen_sylow`、`primary_decomposition_chosen` | 型検査未実行。 |
| GRP-T-13.3 | 有限 Abel $p$ 群の巡回分解 | `abelian_prime_power_decomposition_with_trivial_factors`、`finite_abelian_p_decomposition` | 型検査・仮定と結論の再確認 |
| GRP-T-13.4 | 巡回分解の一意性 | `torsionPart`、`torsionPartEquiv`、`torsion_count_invariant`、`min_difference`、`finite_abelian_p_exponents_unique` | 型検査・仮定と結論の再確認 |
| GRP-C-13.5 | 有限 Abel 群の基本定理 | `finite_abelian_cyclic_product`、`finite_abelian_classification`、`prime_power_factor_uniqueness` | 型検査・仮定と結論の再確認 |
| GRP-W-13.6 | 位数72の Abel 群 | `order72_model_card`、`order72_models_pairwise_nonisomorphic`、`order72_classification` | 代表群の有限計算、因子添字の全単射、直積同型の型検査を要する。 |
| GRP-D-14.1 | 交換子と交換子群 | `commutatorElement`、`derivedSubgroup`、`derived_closure` | 型検査・仮定と結論の再確認 |
| GRP-T-14.2 | Abel 化 | `derived_normal`、`abelian_quotient_iff`、`abelianization_universal`、`abelianization_commutative` | 型検査・仮定と結論の再確認 |
| GRP-D-14.3 | 導来列と可解群 | `LectureDerivedSeries`、`LectureSolvable`、`solvable_iff_series` | 型検査・仮定と結論の再確認 |
| GRP-P-14.4 | 可解性と部分群・商・拡大 | `solvable_subgroup`、`solvable_image`、`solvable_extension`、`solvable_range` | 型検査・仮定と結論の再確認 |
| GRP-C-14.5 | 有限 $p$ 群の可解性 | `pgroup_solvable` | 型検査・仮定と結論の再確認 |
| GRP-W-14.6 | 対称群の導来列 | `s3_solvable`、`s3_derived_group`、`s3_second_derived_group`、`s3_derived_series_start` | 型検査・仮定と結論の再確認 |
| GRP-D-15.1 | 単純群 | `LectureSimple` | 型検査・仮定と結論の再確認 |
| GRP-P-15.2 | 有限単純 Abel 群 | `simple_abelian_iff_prime`、`simple_abelian_iff_prime_cyclic` | 型検査・仮定と結論の再確認 |
| GRP-T-15.3 | 位数 $p^2$ の群 | `prime_square_commutative`、`prime_square_group_classification`、`zmod_rank_two_add_equiv` | 可換群構造の型クラス推論と線形空間を用いた別証明の型検査を要する。 |
| GRP-T-15.4 | $A_5$ の単純性 | `a5_simple`、`a5_noncommutative` | 型検査・仮定と結論の再確認 |
| GRP-C-15.5 | 非可解群の存在 | `alternating_not_solvable`、`symmetric_not_solvable` | 型検査・仮定と結論の再確認 |

## 初回検証の条件

- 全81件の候補宣言を記述。検証成功・完成認定ではない。
- 公理依存性監査 279 件、未実行。Leanの実行ログを受領して修正・判定する。
- 固定コミット `df81e47eafe2391856d03cef96fa156541c57215`。原稿・台帳は不変。
