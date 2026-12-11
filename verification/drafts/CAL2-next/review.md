# 微分積分学 II 基礎事項増補候補（2026-12-11）

## 版・範囲
- 最新 README 640b482f70742870ae11de3fe866b94e68f40601、AGENTS e4ade2bc44262010ccd97cb5b0c4a456ce3c7611 と横断点検記録を確認。
- 公開A4改訂確認版の原稿 blob b724b45ad9e27102ae036b74463c4b4f7a006012 を基準とし、verification/drafts/CAL2-next/main.tex に増補候補（a7172273b61fee3046a5b49f2e181575a3c300a6）を保存。全15回・旧141番号付き環境の本文・番号・順序を保持し34件追加（定義4、命題9、定理8、系5、例題2、問6）、全175件。新規の定理・命題・系・例題全件に証明・解答を付した。各講義末尾の発展事項として追加し、同時開講LIN2/TOPを仮定しない。トレースと双線形写像を自足的に導入した。
- 候補 knowledge.json に全175件を同期。明示的内部参照128件の解決・番号付き参照の前方参照なしを確認。旧正式台帳と原稿の差13件および未番号項目4件、先行科目の版差は前回からの未解消事項として記録し、正式台帳・公開PDFは変更しない。
- 追加: 第2回 2.11–2.14（ベクトル・行列値積分、評価、基本定理）、第7回 7.10–7.18（双線形微分、トレース、行列式・逆行列、パラメータ積分と変動端点）、第8回 8.10–8.20（高階全微分、対称性、二階連鎖律、C^k、Taylor、凸性）、第9回 9.8–9.12（高階逆関数、階数の下半連続性、定階数、局所標準形）、第10回 10.8–10.10（高階陰関数、水準集合）、第12回 12.8–12.9（矩形上ベクトル値積分、高階パラメータ微分の演習）。
- 後続対応: ODE1-P-8.4, ODE1-T-4.5, ODE1-T-7.4, ODE1-P-13.6, ODE1-P-15.1, MAN1-P-10.1, MAN1-P-11.2, MAN1-T-11.3, MAN1-P-15.6, CUR-T-12.12 の基礎を補う。後続の参照変更は未実施。

## 参考資料・Mathlib
- Google Drive 提供 Jerry Shurman, Calculus and Analysis in Euclidean Space, Springer, 2016, §4.6 pp.168–169（高階偏微分）、§5.2–5.3（逆・陰関数定理）、§6.6 Proposition 6.6.2 pp.303–304（積分記号下の微分、基本定理とFubiniを使用）の本文を確認。今回のパラメータ積分は既習の平均値評価から一様剰余を直接導き、Fubiniの導入前でも読める証明とした。
- Mathlib固定版 fc4f59e577feb1a4956671bc04ac18aaaf8cd842:
  - Mathlib/Analysis/Calculus/ContDiff/Defs.lean 426212fb975cd2e4d445e2112ee533229bb94c83, L1018,1171,1255（contDiffAt_succ_iff_hasFDerivAt, contDiff_succ_iff_hasFDerivAt, contDiff_succ_iff_fderiv）。8.11–8.13は有限次元の座標表示で証明。
  - Mathlib/Analysis/Calculus/ContDiff/Operations.lean 259336613ebb025c7fbdfab69719d80a3fb9f594 L445–465（ContDiff.mul）；FDeriv/Mul.lean e018a59c5dd91fdd9d14d095503ec56800688c7c L73–76,199–209（HasFDerivAt.mul', mul）。7.10,8.12,8.13の積・合成を一次近似と帰納法で説明。
  - Mathlib/Analysis/Calculus/ParametricIntegral.lean 9c18815d0e9b46a97469ffc7f3a6620248b56918 L90,197,222,249（局所Lipschitz評価・支配による積分の微分）。7.15,7.16に対応するがMathlibは一般測度・Bochner積分であるため本文ではRiemann和と一様評価を用いる。
  - Mathlib/Analysis/Convex/Deriv.lean 0ad2c1bc56ff26e3ee8a4448ad4285a3caf7e037 L36,215–220（MonotoneOn.convexOn_of_deriv, convexOn_of_deriv2_nonneg）。8.16–8.18では線分に制限して一変数の平均値定理で証明。
  - Mathlib/Analysis/Calculus/InverseFunctionTheorem/ContDiff.lean 9b12bd441e2b21f47e2ffe8d562221d726e9ccff L59–70（ContDiffAt.to_localInverse）。9.8,10.8は既存の逆微分公式から帰納的に導く。
  - 行列の微分専用の FDeriv/Matrix.lean は取得404。7.13–7.14は行列式の多重線形性と逆行列の余因子公式から独自に証明。9.10は局所逆関数を使った標準形構成であり、対応するMathlib専用宣言・参考書の詳細照合は未完。
- development.lean は2件の補助的なMathlib再利用宣言を保存した未実行の先行開発コード。全新規主張の形式化・公理監査は未完。今回の環境でLean/lakeがPATHに存在しないことを確認。証明照合・独立査読・先行参照の完全照合・PDF全ページ検査も未完。正式完成版としない。

## PDF候補の実測
- [Actions run 48759680527](https://github.com/HaWkoods/tokuron/actions/runs/48759680527) 成功、job 149896062266、artifact 16510940759 を取得。pLaTeX 3回、dvipdfmx。A4縦34頁、445366 bytes、git blob 11b3b52db9d1f0d2e089620d2242ee9a513f208b、SHA256 766fb88eb65c3f98a7992a8baa62cc980d3b1196c7599088df0f41f092b892fe。全34頁を85dpi縮小コンタクトシートで目視確認。フォント全埋込、Overfull/Underfull/欠字/未解決参照なし。サイズ代替警告あり。最終頁は参考文献のみで余白が大きい。標準30–60頁には達したが、厳密な全頁拡大確認・数学査読とLean実行は未完。公開PDFと正式台帳は置換していない。候補PDFは上記Actions成果物として保存（保持期間90日）。
