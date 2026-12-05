# LIN2 Lean検証結果の原稿への還元（第1次改訂）

検証済みの LIN2-057 の宣言と原稿を対照し、次の箇所を改訂した。原稿の全87項目の再査読を完了したとは扱わない。原稿の数学的主張を変えずに証明を補う場合と、検証済みの付加的な結論を本文で明示する場合を区別する。

| 知識ID | 対応するLean宣言 | 改訂 |
|---|---|---|
| LIN2-T-7.2 | diagonalization_criterion_full, split_distinct_eigenspaces_span | 空積・零次元の場合と相異なる一次因子の積の可除性を明示。後続のBézout恒等式は使わず因数定理で導く。 |
| LIN2-T-9.3 | jordan_nilpotent_power_on_basis, jordan_nilpotent_kernel_coordinate | 冪の作用を鎖基底で具体化し、核の次元計算を補完。 |
| LIN2-T-13.1 | normal_restriction_adjoint, normal_restriction | 直交補空間への制限の随伴と正規性、零次元の場合を明示。 |
| LIN2-T-14.3 | orthonormal_change_matrix_unitary, svd_in_fixed_orthonormal_coordinates | 固定された任意の正規直交座標における長方形行列の分解を明示。 |
| LIN2-C-14.4 | operator_norm_zero_dimensional_domain, operator_norm_attained_on_unit_sphere | 零作用素の場合と上限達成を補完。 |
| LIN2-T-15.8 | truncate_rank_bound, truncate_exact_of_rank_le, eckart_young_in_singular_bases | 切断写像を全ての非負整数 k に対して定義し、階数上界と k>=rank T の場合を明示。 |

Axler, Linear Algebra Done Right, 4th ed., §5D、§7E（7.70–7.75）、§8B（8.19–8.20）の本文をGoogle Drive提供資料で確認。変更は主にLean宣言との照合による。原稿の既習順序を維持し、Mathlibの別証明は無条件で移植しない。

旧原稿blob: 9eadb97ee487cfa2a5af886cbd4936ec7a50e48e
新原稿blob: 13fb03ce04776be631c1830505f330c76b8f1cc1
Leanコードblob: 2618a6f4eb9efd362c1976742dc7fc39c6512ae9（変更なし）。057は旧版を固定した成功記録であり、新原稿の証明文そのものを機械検証したとはみなさない。
知識ID・番号・行範囲を維持し、変更した本文と証明を台帳に反映。PDFの生成・検査は別途確認する。
