# LIN2-057 最終実行検証結果（成功）

## 固定対象

- 科目: 線形代数学Ⅱ（全15回）
- Leanコード: verification/LIN2.lean
- 固定コミット: fb32318b6ef3bbd6c48cc37898fff4effd75e945
- コードblob: 2618a6f4eb9efd362c1976742dc7fc39c6512ae9
- 原稿blob: 9eadb97ee487cfa2a5af886cbd4936ec7a50e48e
- 台帳blob: 95c21a6204f27490b350dbbfd6416879bc1fa563
- README blob（判定時）: 4bf0aea592ea3836d970eeceb8fc2ab060b66db8
- AGENTS blob: de1a55954e9950cfdea454757bb6080dc77ae181

## 実行環境・照合

- ユーザー提供ログ: LIN2_result057.txt
- Lean: 4.37.0-rc2 / x86_64-w64-windows-gnu / commit 97c12b4b3a30da846df0acb6ea9bedffa21428ea
- Mathlib: 0c200c9b54fe785fbaae52be8f47c60245788bc
- LeanファイルSHA256: 28269ec49956b202461b3a271bb94ab439507074093eeb8f3b1e8a5ff641f80c
- 受領ログ自体のSHA256: c9a89d84a6af95598a73b701ada265bfbd6b91cfbe67ccdd11db66aeeabcd3d8
- 固定コミットから再取得したUTF-8コードのSHA256とログ記載SHA256の一致を確認。
- コードの329件の #print axioms 指定とログの329件の宣言名は順序まで一致。宣言名を改行連結したSHA256: 7958b6911b7ba41d22de4634daec9d4f4bb89b74c41d4e60f83b44d23030341e

## 結果

| 項目 | 結果 |
|---|---:|
| 公理監査成功 | 329 / 329 |
| 重複 | 0 |
| sorryAx依存 | 0 |
| 許容外公理依存 | 0 |
| エラー診断 | 0 |
| 警告診断 | 116 |
| 終了マーカー | END LIN2-057 |
| 終了コード | 0 |

328件の宣言は propext, Classical.choice, Quot.sound の3公理に依存し、jordan_kernel_embedding_injective の1件は propext のみに依存。全件が標準公理の範囲内。

残っていた orthonormal_change_matrix_unitary、svd_in_fixed_orthonormal_coordinates、complex_flag_by_quotient_induction、complex_triangularization_printed_proof も成功。

## 判定範囲

README / AGENTS の別証明許容規約に基づき、LIN2-057を実行検証済みの完成版として記録する。対応索引は LIN2-051-final-audit.md、提出規約変更は LIN2-052-submission.md、修正履歴は LIN2-054-repair.md から LIN2-057-repair.md を参照。全87知識項目（24定義、17命題、33定理、13系）の既存対応表における監査対象宣言はすべて実行成功。例・例題・問52件は対象外。329は補助定理を含む監査宣言数であり原稿の定理数ではない。

原稿と別証明を用いた箇所は従前の点検記録に記載。原稿の証明文そのものの機械検証、定式化の完全な同一性の自動検査、外部教科書の再査読を意味しない。警告（非推奨名・未使用変数等）は残るが、この固定環境ではエラーではなく完成条件を妨げない。コード・原稿・知識台帳は変更しない。受領ログの全文は会話添付にあり、本記録は照合結果とハッシュを保存する。

検証番号057を最終成功版とする。再実行は必須ではない。
