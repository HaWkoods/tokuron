# ANA1 検証006（2026-12-08 JST）

- 対象コミット eccb28f6677f029c3894ba962ca059d7f11003fc、blob ae543f077d5f641f431e1f5226cb3cfc73775e9c。
- ログ記録 SHA256 C9CD20796645B4647392768E0034CCB827EBE3848052B11847866D48E4F57B6B。Lean 4.37.0-rc2、Mathlib 0c200c9b54fe785fbaeea52be8f47c60245788bc。
- 終了コード1。機械集計: エラー3件（810,3631,6570行）、監査493/493、標準公理のみ489、公理なし2（タイムアウト）、sorryAx依存2、その他0。
- タイムアウト: t10_4_derivative_step、t13_3_fourierCoeffD。型不一致: shiftPower_eval_D。波及: p8_8_center_exact_D。Fejér一様収束、Fourier各点収束・平均二乗収束、冪級数の高階微分などは通常公理のみ。
- 候補007: コミット bb9feed1be57017187038c1d2cce6d99ccca1f7c、blob 3adc1fecac3ea6f6e3bf58e855e17072255a9733。7284行（split newline）。タイムアウト2宣言の局所 heartbeat 上限を32000000に設定、関数型と極限を明示し広範な simp を回避、HasSum.congr の型不一致を関数等式の書換えに変更。原稿・PDF・監査493件は不変。候補007は未実行。
- 終了コード0、全宣言の公理監査、89対象の意味照合が済むまで正式検証完了・公開可としない。
