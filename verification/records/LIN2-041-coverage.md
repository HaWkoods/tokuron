# LIN2-041 制作記録（未実行・途中版）

- コード固定コミット: `4999ffbca1ed5057aab3711ed404ca2ffe8bf48e`
- コードblob: `cf3e93c7787481a525865efaf0273ae2855760b0`
- 原稿blob: `9eadb97ee487cfa2a5af886cbd4936ec7a50e48e`（変更なし）
- 知識台帳blob: `95c21a6204f27490b350dbbfd6416879bc1fa563`（変更なし）
- README / AGENTS.md 最新版を確認済み。
- 監査指定: 298件（重複なし）。v029の233件は実行検証成功の履歴。v030–041の65件は未実行。
- 行頭の sorry/admit/axiom 検出0件。静的検査であり実行監査ではない。

## 追加宣言の対応

| 原稿番号 | 追加した監査対象 | 方法・状態 |
|---|---|---|
| 3.9 | annihilator_exists_from_dependent_powers, monic_annihilator_from_dependent_powers, minimal_polynomial_by_least_degree, minimal_polynomial_printed_proof | End(V)の次元を超える冪の線形従属、モニック化、Nat.findによる最小次数、除法、唯一性。証明コード作成・未検証 |
| 8.2 | monic_gcd_by_least_degree | 線形結合の最小次数、除法の余り、共通約数条件と一意性。証明コード作成・未検証 |
| 9.1, 9.3 | jordan_block_diagonal, jordan_block_superdiagonal, jordan_block_other_entries, jordan_block_matrix_entries, jordan_off_block_zero, complex_jordan_matrix_exists | Jordanブロックの成分定義、ブロック間の零成分、既存の存在・一意性との結合。未検証 |
| 15.1 | quadratic_form_matrix | 一般の実対称双線形形式から二次形式を定義し、任意基底で対称行列と座標表示を得る。未検証 |
| 8.6, 9.4 | geometric_sum_right_telescope, geometric_sum_left_telescope, one_sub_nilpotent_explicit_inverse, nilpotent_scalar_shift_inverse | 原稿の有限等比和による逆作用素の公式を明示。既存主定理の別証明への接続は未完。未検証 |
| 6.4 | cayley_hamilton_coefficient_telescope | 係数比較後の望遠鏡和を一般の環で実装。余因子多項式の係数との接続および主定理への結合は未完。未検証 |

## 残る課題

- 5.3 最小点の摂動による代数学の基本定理の証明。
- 6.4 余因子行列の係数から望遠鏡和へ接続するCayley–Hamiltonの主証明。
- 8.6, 9.4 有限等比和の新規補助定理を用いた原稿の証明手順への接続。
- 13.1–13.2 固有ベクトルの直交補空間への制限による次元帰納法（複素正規・実自己随伴）。
- 14.1 正作用素の平方根をスペクトル分解から構成する原稿の証明。
- 24定義と63結果の仮定・結論および証明手順の最終照合。対応表は LIN2-038-coverage.md と本記録を合わせて参照。
- ライブラリの既存結果で命題を検証するコードは保持。原稿の証明そのものを再現していない箇所は区別する。
- 追加コードはユーザーのVSCode環境で未実行。途中版につき実行コマンドは未発行。
