# LIN2-049 制作記録（未実行・途中版）

- コード固定コミット: `e9581e0b8d71226e519add22b3d7862de02c5d13`
- コードblob: `a422bc435932e96893803a87191112826fe257aa`
- 原稿blob: `9eadb97ee487cfa2a5af886cbd4936ec7a50e48e`（変更なし）
- 台帳blob: `95c21a6204f27490b350dbbfd6416879bc1fa563`（変更なし）
- README / AGENTS.md 最新版を取得し確認。
- 公理監査指定329件、重複なし。v029の233件は実行検証成功の履歴。新規96件は未実行。
- 行頭の sorry/admit/axiom の静的検出0件。実行監査とは別。
- 固定コミットから再取得したコードは保存内容と一致。

## 追加した22件の監査対象

| 原稿番号 | 宣言 | 内容 |
|---|---|---|
| 13.1, 13.2 | normal_restriction_adjoint, normal_restriction, normal_orthogonal_complement_adjoint_invariant, eigenspaces_span_lift_from_complement, eigenspace_complement_finrank_lt, normal_span_by_dimension_induction, normal_spanning_eigenspaces_basis, symmetric_is_normal, complex_normal_spectral_by_induction, real_selfadjoint_spectral_by_induction | 直交補空間への制限、次元降下、固有空間の生成と正規直交基底への接続。一次元固有ベクトルではなく固有空間全体の直交補を用いる。実の場合の中間版はRayleigh商による固有値存在を用いる。 |
| 8.6, 9.4 | polynomial_nilpotent_perturbation_inverse, polynomial_restrict_intertwines, polynomial_injective_on_generalized_vectors, wrong_generalized_eigenspace_kernel | 多項式の定数項を分離し、冪零部分の有限等比和で逆作用素を構成する。 |
| 8.6, 9.4 | primary_factor_kernel_stabilization_geometric, jordan_minpoly_multiplicity_geometric, jordan_polynomial_geometric | 上記の逆作用素を安定化および最小多項式の根の重複度の主定理へ接続。特性多項式部分は一般固有空間の次元による既存証明を使用。 |
| 13.2 | real_symmetric_has_eigenvalue_by_complexification, real_selfadjoint_spectral_complexification_induction | 実対称行列の複素化、複素固有値が実数であること、固有ベクトルの実部・虚部からの実固有ベクトル構成を次元帰納法へ接続。 |
| 1.7 | dual_basis_delta_full | 双対基底自体のデルタ評価と一意性を同一宣言で表す。 |
| 14.4 | operator_norm_attained_on_unit_sphere, operator_norm_zero_dimensional_domain | 単位球面での最大値と零次元の場合を明示する。 |

前回の主要4項目には主定理を含む証明コードを追加した。原稿の証明と完全に同じ手順であるとは認定しない。既存の別証明も保持。

## 照合・提出条件

台帳の63件の命題・定理・系の本文を再取得し、対応宣言の一部の型を再照合した。双対基底と作用素ノルムについて不足していた明示的な結論を追加した。全項目の対応索引は LIN2-038-coverage.md と、その後の制作記録を併せて参照する。全87件の厳密な型・仮定・証明手順の照合を完了したとは扱わない。新規コードはユーザーのVSCode環境で未実行であり、実行検証の成功を意味しない。

制作途中版として保存し、提出コマンドは発行しない。
