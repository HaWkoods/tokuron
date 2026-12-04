# LIN1-023 原稿改訂・検査記録

- Lean source commit: `3b36a71d73c56063da8e07c6dba9779c7fe92aa5`
- Lean blob: `7c74e0d37019f029b2b0a4ece54406a4018798d9`
- 実行記録: [LIN1-023.json](../results/LIN1-023.json)
- A5 改訂稿 blob: `546765e0a338991ead22b45cd321622b71d9c471`
- 改訂稿: [LIN1-a5.tex](../drafts/LIN1-a5.tex)
- 第一次監査表: [LIN1-021-coverage.md](LIN1-021-coverage.md)

## 補完された項目

| 講義 | 追加の実行確認済み宣言 | 対応と留保 |
|---|---|---|
| 1 | coordinate_vector_laws | スカラー倍の四公理を座標空間で検査 |
| 4 | elementary_scale_representation, elementary_add_representation, elementary_scale_invertible, invertible_iff_trivial_kernel | 行の拡大・加算の表現と拡大の可逆性、可逆性と自明な核 |
| 5 | subspace_criterion | 部分集合の部分空間性の必要十分条件 |
| 6 | independent_insert_criterion, dependence_from_span_of_others | 集合版の追加条件（追加する元が集合外）、他の元の生成空間への所属から従属性。一方向の補完 |
| 7 | basis_coordinate_unique | 基底による座標表示の存在・一意性 |
| 8 | direct_decomposition_disjoint | 分解の一意性から共通部分が零 |
| 9 | linear_map_zero_and_combination, inverse_map_linearity | 線形結合の保存と同型の逆写像の線形性 |
| 11 | finite_dimensional_coordinate_equiv | 有限次元空間から座標空間への線形同型の存在 |
| 12 | orthonormal_projection_residual, orthonormal_projection_in_span, matrix_euclidean_bound_squared | 射影候補の所属と各基底ベクトルに対する残差の直交性、座標和による二乗ノルムの評価 |
| 13 | permutation_inverse_sign, permutation_swap_sign | Mathlib の置換符号についての逆置換・交換の性質 |
| 14 | adjugate_inverse_explicit | 余因子行列による逆行列の式 |
| 15 | orthogonal_matrix_abs_det, geometric_volume_from_qr | QR 分解・非負対角成分を仮定して行列式絶対値と対角成分の積が一致 |

## 改訂と残存課題

改訂稿に二項演算等の用語定義、行数による帰納法、後退代入の式、幾何体積の再帰的定義、A5 の数式折返しを追加した。現段階では正式原稿を置換せず、独立ビルドで検査する。

形式化には、後退代入と自由変数のパラメータ化、交換補題の列版、線形従属の特徴づけの逆方向、転倒数と置換符号の同一視、Gram–Schmidt からの QR 構成と再帰的体積との同一視などが残る。143件の実行成功はこれらや講義順に制限した証明の検証を意味しない。原稿全体の proof_verified は付与しない。

## 試験ビルド

[GitHub Actions run 47403284383](https://github.com/HaWkoods/tokuron/actions/runs/47403284383) を開始した。PDF のページ数・ログ・描画結果は完了後に確認する必要がある。このワークフローは公開用 PDF を変更しない。
