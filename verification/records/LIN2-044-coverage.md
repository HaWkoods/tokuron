# LIN2-044 制作記録（未実行・途中版）

- コード固定コミット: `19933efa43251557077e104d459b889331b8d7fe`
- コードblob: `24f71bef488190154d43c4c11468b502cde1ff4f`
- 原稿blob: `9eadb97ee487cfa2a5af886cbd4936ec7a50e48e`（変更なし）
- 台帳blob: `95c21a6204f27490b350dbbfd6416879bc1fa563`（変更なし）
- README / AGENTS.md 最新版を取得し確認。
- 公理監査指定307件、重複なし。v029の233件は実行検証成功の履歴。新規74件は未実行。
- 行頭の sorry/admit/axiom の静的検出0件。実行監査の成功とは区別する。

## 追加した9件の監査対象

| 原稿番号 | 宣言 | 証明方法 |
|---|---|---|
| 6.4 | matrix_cayley_hamilton_by_coefficients, cayley_hamilton_printed_proof | 左からの特性行列と余因子行列の積、係数比較、望遠鏡和、作用素への移送。補助定理だけでなく主定理のコードを追加。次数境界は余因子の厳密な n-1 評価の代わりに十分大きい上界を選択。 |
| 14.1 | real_spectral_multiplier_on_basis, real_spectral_multiplier_coordinate, real_spectral_multiplier_positive, positive_square_root_spectral_formula, positive_operator_square_root_by_spectrum | 固有基底に平方根を割り当てる構成、正性、二乗、任意の固有空間上の作用、一意性。正性は Gram 作用素として示し、一意性は別の正平方根の固有基底上で比較する。原稿の各固有空間への制限による方法と数学的に対応するが、実装手順は完全同一ではない。 |
| 5.3 | complex_polynomial_root_from_minimum, complex_monic_factorization_by_induction | 最小点における平行移動差の根の重複度から最低次項を抽出し、複素冪根で減少方向を選択。剰余因子の連続性で誤差を評価して矛盾を導く。モニック多項式は一次因子を除いて次数帰納法。原稿の有限係数和による剰余評価を連続性による評価に置き換えた。 |

上記は証明コードの執筆・保存を表すもので、Leanのコンパイル成功を意味しない。ライブラリによる既存証明も保持している。

## 残作業

- 8.6・9.4: 有限等比和による逆作用素を原稿の主証明へ接続。
- 13.1・13.2: 固有ベクトルの直交補空間への制限を用いる次元帰納法。
- 全24定義・63命題等の仮定・結論・証明手順の最終照合。v038・v041記録と合わせて確認する。
- v030–044の実行結果は未受領。Mathlibの参照は上流のファイルで、ユーザー環境の固定版でのコンパイルを保証しない。
- 途中版のため、READMEに従いターミナル用コマンドを発行しない。
