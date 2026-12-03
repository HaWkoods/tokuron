# 特論 Lean 検証台帳

対象は現在公開されている学部1年次6科目の番号付き項目全869件。原稿のblob SHAと知識IDで固定する。問は未解答として別管理する。

## 判定規約

- unreviewed: 未検査。prepared_unrun: Lean原稿あり・未実行。exercise_unsolved: 問。
- Lean実行が終了コード0でも、原文の仮定・結論・定義の対応と #print axioms を確認してから statement_verified とする。
- statement_verified は定理の真偽の形式検証であり、PDFの証明の正しさを保証しない。原文の証明手順を形式化し、各段階を照合したものだけ proof_verified とする。
- 学期制約は別に検査する。Mathlibの定理を利用して証明しても、そのまま既習知識による証明と認定しない。
- sorry、admit、追加のaxiomによる穴埋めは禁止する。#print axioms で sorryAx や意図しない公理を確認する。標準公理（propext、Classical.choice、Quot.sound）も使用有無を記録する。
- 原稿のSHA変更時は対応する検証の再照合が必要。誤り発見時は原稿の修正案・再検証・PDF再生成・知識台帳の同期を行う。自動的な原稿変更はしない。

## 初回（Batch001）

6科目各1項目を形式化した試験バッチ。未実行。LIN1-P-9.5では核・像をMathlibの部分空間として表現し、単射・全射の同値を証明する。CAL2の二次形式判定は座標表示で形式化する。LIN2の双対は前合成から自分で定義する。各項目は原文証明の逐語的形式化ではない。

Windows PowerShell（既存の MathAI 環境）：

```powershell
cd "$HOME\MathAI"
Invoke-WebRequest -Uri "https://raw.githubusercontent.com/HaWkoods/tokuron/main/verification/Batch001.lean" -OutFile ".\TokuronBatch001.lean"
lake env lean --version
git -C .lake/packages/mathlib rev-parse HEAD
lake env lean .\TokuronBatch001.lean 2>&1 | Tee-Object -FilePath .\TokuronBatch001.log
$LASTEXITCODE
```

実行ログと終了コード、Leanバージョン、Mathlibコミットを保存する。失敗は定理の偽を直ちに意味しない。構文・API差、翻訳、証明の不足、原文の誤りを分類する。
