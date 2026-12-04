# SET-002 全定理対応表

原稿 blob `f84562622f71d1f386693a42723d57f966f84634`。Lean blob `345daf56ec1a12b817d029af69340f2c74937b64`。全54定理・命題・系に検証候補を割り当てた。121宣言、未実行。公理・定義・例・演習は別枠。対応表は証明完了を意味しない。

| 回 | 原稿の主張 | Lean宣言 |
|---|---|---|
| 1 | 論理結合子の基本法則 | `double_negation`, `logic_demorgan_and`, `logic_demorgan_or`, `implication_forms`, `iff_forms` |
| 1 | 量化記号の否定 | `quantifier_negation`, `exists_negation` |
| 2 | 直接証明・対偶・背理法 | `implication_forms`, `proof_by_contradiction` |
| 2 | 自然数の整列性 | `natural_least_element` |
| 2 | 強い帰納法 | `natural_strong_induction` |
| 3 | 集合の等式の判定 | `set_equality`, `subset_reflexive_transitive` |
| 3 | 空集合の存在と一意性 | `empty_set_exists_unique`, `empty_subset` |
| 3 | Russellのパラドックス | `russell_no_universal_set` |
| 4 | 集合演算の法則 | `set_lattice_laws`, `set_distributive`, `set_complement_laws`, `subset_inter_union` |
| 4 | 冪集合と包含 | `powerset_subset`, `powerset_inter` |
| 5 | 順序対の相等 | `kuratowski_pair_equality`, `pair_equality` |
| 5 | 直積の演算 | `product_union`, `product_inter`, `product_empty` |
| 5 | 関係の合成の結合律 | `relation_composition_assoc`, `relation_inverse_composition` |
| 6 | 写像の等しさ | `map_extensionality` |
| 6 | 単射と全射のファイバーによる判定 | `injective_fibers`, `surjective_fibers` |
| 7 | 合成の基本性質 | `composition_assoc_identity`, `composition_injective`, `composition_surjective`, `composition_injective_left`, `composition_surjective_right` |
| 7 | 逆写像の存在と一意性 | `inverse_exists_iff`, `inverse_unique` |
| 7 | 片側逆の性質 | `left_inverse_injective`, `right_inverse_surjective`, `injection_left_inverse` |
| 7 | 像と逆像の演算法則 | `image_union`, `image_inter_subset`, `image_inter_injective`, `preimage_laws`, `image_preimage`, `preimage_image`, `preimage_image_injective` |
| 8 | 任意のDe Morganの法則 | `family_demorgan_union`, `family_demorgan_inter` |
| 8 | 逆像と任意の集合演算 | `family_preimage_union`, `family_preimage_inter` |
| 8 | 直積への写像の特徴づけ | `product_universal` |
| 9 | 同値類の基本性質 | `equivalence_class_self`, `equivalence_class_eq`, `equivalence_class_inter` |
| 9 | 同値関係と分割の対応 | `classes_partition`, `partition_relation_equivalence`, `partition_recovered`, `relation_recovered` |
| 9 | 商写像の普遍性 | `quotient_universal` |
| 9 | 写像の標準分解 | `standard_factorization` |
| 10 | 最大元と極大元 | `greatest_unique`, `greatest_is_maximal`, `maximal_total_is_greatest` |
| 10 | 包含順序の上限と下限 | `union_is_supremum`, `inter_is_infimum` |
| 10 | 整列集合の基本性質 | `wellorder_subset`, `wellorder_initial_segment` |
| 11 | 濃度比較の基本性質 | `equinumerosity_laws`, `embedding_laws` |
| 11 | Schröder–Bernsteinの定理 | `schroeder_bernstein` |
| 11 | 鳩の巣原理 | `finite_pigeonhole` |
| 11 | 有限集合の部分集合 | `finite_subset`, `finite_strict_subset` |
| 11 | 有限集合の和と直積 | `finite_union`, `finite_product`, `finite_disjoint_card_sum`, `product_cardinality` |
| 12 | 高々可算性の判定 | `countable_finite_or_denumerable`, `countable_injection`, `countable_surjection` |
| 12 | 自然数の直積の可算性 | `nat_product_denumerable`, `countable_product`, `finite_countable_product` |
| 12 | 整数と有理数の可算性 | `int_denumerable`, `rat_denumerable` |
| 12 | 列挙が指定された可算和 | `specified_countable_union` |
| 12 | Cantorの定理 | `cantor_powerset`, `cantor_no_surjection` |
| 12 | 二進無限列の非可算性 | `binary_sequences_uncountable` |
| 13 | 選択公理の同値な表現 | `choice_right_inverse_equiv`, `choice_product` |
| 13 | 高々可算集合の可算和 | `countable_union_nat` |
| 13 | 無限集合と可算無限部分集合 | `infinite_nat_embedding`, `infinite_iff_proper_equinumerous_subset` |
| 14 | 整列順序の整合的な合併 | `wellorder_chain_union` |
| 14 | 整列定理 | `wellordering_statement` |
| 14 | Zornの補題 | `zorn_statement` |
| 14 | 選択公理・整列定理・Zornの補題の同値性 | `choice_wellorder_zorn_classical` |
| 15 | 濃度の比較可能性 | `cardinal_comparable` |
| 15 | 濃度演算の整合性 | `cardinal_arithmetic_congruence`, `cardinal_multiplication_comm`, `cardinal_power_product` |
| 15 | 可算濃度の演算 | `countable_cardinal_sum`, `countable_cardinal_product`, `continuum_cardinal_laws` |
| 15 | 可算列の集合の濃度 | `nat_sequence_cardinality` |
| 15 | 超フィルターの存在 | `filter_extension` |
| 15 | 有限交叉性とフィルター | `filter_finite_intersection` |
| 15 | 超フィルターの特徴づけ | `ultrafilter_dichotomy`, `filter_dichotomy_ultrafilter` |

## 要注意の対応・残存監査

- 第3回：Russell と Kuratowski 順序対は ZFSet を採用。存在公理は型理論と同一視しない。
- 第11回：有限和・有限直積の一般の添字族については二項版からの帰納法または別宣言が必要。鳩の巣原理から有限基数の一意性も明示的に照合する。
- 第12回：列挙指定の可算和は現コードでは Countable.iUnion を利用するため、選択公理を不要とする原稿証明の検査にはならない。空な全体集合の場合も照合する。
- 第14回：整列順序の合併では共通関係への整合的な貼り合わせを前提とする。関係の構成・一致を別途監査する。選択公理・整列定理・Zorn の補題の同値は古典 Lean 内での主張の確認のみであり、三原理間の公理非依存な導出や原稿の証明の検証ではない。
- 全般：自然数の始点は 0 に移す。宇宙レベル、濃度・フィルターの順序の向き、型理論と集合論の定義対応を確認する。Mathlib に依存した定理文検査を原稿の証明検査と区別する。

## SET-003 更新

形式化 blob `e9bca514e590221db21ff8d09e051be1f3dcb02b`（126検査対象）。SET-002 から全54件の対応を維持し、次の項目を補完した。

| 原稿の項目 | 追加宣言 |
|---|---|
| 第11回 鳩の巣原理 | `finite_size_unique` |
| 第11回 有限集合の和と直積 | `finite_indexed_union`, `finite_indexed_product` |
| 第12回 列挙が指定された可算和 | `specified_countable_union_dependent`（非空な各集合に対してのみ列挙を仮定） |
| 第13回 高々可算集合の可算和 | `countable_union_general` |

SET-003 は未実行。選択公理・整列定理・Zorn の補題の同値性は依然として古典 Lean 内での成立確認にとどまり、各原理からの公理独立な導出の検査ではない。列挙が指定された可算和も一般の可算和の定理を利用しているため、選択公理を避ける原稿の証明とは区別する。
