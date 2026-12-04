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

## 科目単位の検証（CAL1-001）

微分積分学Ⅰの定理・命題・系55件のうち42件のLean宣言を `CAL1.lean` に準備した（初回成功済みの1件を再収録）。うち14.3はTaylor剰余表示を仮定した誤差評価部分のみ。残る13件は検証台帳の `pending_items` に記録する。すべて未実行の候補コードであり、API・証明の修正が必要になる場合がある。各宣言の公理出力とエラーを個別に確認し、原文の仮定・結論と照合して判定する。Mathlibの定理利用は原文証明の検証とは区別する。自然数の添字は0始まりに移し替える。

```powershell
cd "$HOME\MathAI"
Invoke-WebRequest -Uri "https://raw.githubusercontent.com/HaWkoods/tokuron/main/verification/CAL1.lean" -OutFile ".\TokuronCAL1.lean"
lake env lean .\TokuronCAL1.lean 2>&1 | Tee-Object -FilePath .\TokuronCAL1.log
$LASTEXITCODE
```

## CAL1-002（単一ファイル版）

55件の定理・命題・系を `verification/CAL1.lean` の一つのファイルに収録。11件は定理文を用意したうえで未実行の `exact?` 等による証明探索候補とし、完成した証明とはみなさない。各項目の CHECK と公理出力、エラー、終了コードを確認する。依存する宣言は先行宣言のエラーの影響を受ける。原文証明、定義の対応、学期制約、例題は別途監査する。旧CAL1-001は未実行のまま置換した。

## CAL1-007（全55宣言の実行成功）

ユーザーの実行ログ `CAL1_result007.txt` を受領。55件のCHECKと公理出力、終了マーカーを確認した。エラー0件、警告31件、sorryAx依存0件。原稿の定理文と宣言の手動照合では48件を statement_verified、7件を原文の条件明示・範囲の再確認対象とした。詳細は `verification/results/CAL1-007.json`。原文の証明自体および既習知識制約は別途監査を要する。実行時のローカルソースハッシュと終了コードは未取得。原稿は変更していない。

## CAL1-007 に基づく原稿改訂

全55宣言の成功ログを保存したまま、区間条件・証明省略・定義可能性などを原稿に反映した。改訂原稿は25ページ、全15回、146項目で番号変更なし。53件は改訂定理文との対応を確認し、13.4の分母非零性と14.3の中心点の場合は追加Lean検査待ちとする。本文証明の完全な形式化とは区別する。詳細は `verification/results/CAL1-007-pdf-revision.json`。

## 科目別バッチの網羅規約

第1回は試験的な部分集合でもよい。第2回までに現行原稿の全定理・命題・系を抽出し、各主張に対応する Lean 宣言または形式化候補を一括準備し、原稿SHAを付した対応表を保存する。複合主張の各方向・仮定・例外条件も照合する。第3回以降は原則としてエラー修正・再実行・対応不足の補完を行い、少数ずつ宣言を増やす方式を避ける。未解決の定義対応・公理依存・原稿証明・講義順序は明示し、単なる宣言数を網羅率としない。
