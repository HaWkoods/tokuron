# 解析学Ⅱ 参考資料・形式化基礎 001（2026-12-09）

## Google Drive の資料
検索し取得した以下の3冊を pdftotext で抽出、該当本文を確認した。書籍本文・共有リンクは転載しない。
- V. I. Bogachev, Measure Theory, vol. I, Springer, 2007. §1.11 pp.41–43, Definition 1.11.1–2, Theorem 1.11.4：任意の外測度に対する分割条件から有限和・可算互いに素な和を扱い完備測度を構成する。§1.5 Theorem 1.5.6 pp.18–19の前測度一致の証明、§2.2 Theorem 2.2.1 pp.110–111 の Egorov の証明、§3.2 Theorem 3.2.2 pp.177–179 の RN 証明を確認。本文は外測度の一般定理を先に置き、σ有限な前測度の拡張へ進む順序に変更する。
- V. I. Bogachev and O. G. Smolyanov, Real and Functional Analysis, Springer, 2020. §3.4 pp.98–100, Theorems 3.4.1–2（単調収束・Fatou）、§3.9 pp.111–112, Theorem 3.9.2（積分が最大となる非負密度の構成と残余のHahn分解）、§3.11 pp.116–119（切断、Fubini, Tonelli）を確認。単調収束は非負の場合に∞を許す定式化から開始し、有限実数値版を帰結とする。RN は Hilbert 空間の定理を仮定しない上限法を選択する。
- R. Durrett, Probability: Theory and Examples, Version 5 (2019-01-11). §1.7 pp.38–40, Theorem 1.7.2, Lemmas 1.7.3–4, Example 1.7.5：切断の可測性・π–λ法・単関数からの拡張と二重級数反例。§4.1 p.207の RN による条件付き期待値存在の説明は後続 PRO2 への接続の参考に留める。一般確率論は前提としない。
未読の詳細節は原稿化時に精読して照合を追加する。

## Mathlib 固定版
Lean leanprover/lean4:v4.36.0、Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。
|内容|実ソース（Mathlib/以下）・blob・行|採用方針|
|---|---|---|
|Carathéodory|MeasureTheory/OuterMeasure/Caratheodory.lean 1adcbcf12283ef34e34bb9fa6d6c7e556eebf591 L54–85,144–188|分割条件、零集合、可算和、σ代数性。Bogachevの議論と合わせる。|
|Lebesgue測度|MeasureTheory/Measure/Lebesgue/Basic.lean 4053b84182aeeb00fb5825674ffdc196b17b5e63 L77–124|区間長の式。Mathlibの volume は Borel 測度として扱い、本文の完備化と区別する。|
|非負積分|MeasureTheory/Integral/Lebesgue/Basic.lean a14f15c761ef9f937bee2f125a008330a5055e17 L76–96,219以降|単関数の上限による定義と単調性。|
|単調収束・Fatou|MeasureTheory/Integral/Lebesgue/Add.lean 796da320c1c6f3b0c7e83912c9ca0945a88f0987 L39以降,220–240|lintegral_iSup, lintegral_liminf_le。∞を許す定式化。|
|優収束|MeasureTheory/Integral/Lebesgue/DominatedConvergence.lean 6630b196efae791a7155f13fd875a6ca926d2b66 L30–59|limsupの評価と非負積分の優収束。符号付き版は正負部分とFatouで導く。|
|実積分|MeasureTheory/Integral/Bochner/Basic.lean f5eb148eafc025f23af275ae0798e06756994fb8 L238–246,486–515,653–685|integral_add, integral_mono_ae, 正負部分との差の公式。本文の実積分と同値になる可積分性を維持する。|
|積測度・Tonelli|MeasureTheory/Measure/Prod.lean 5a2a2dd5df3c97812a0971b1afbb9147eed4621f L123–160,229–241,1033–1046|MathlibはSFiniteなどのより一般的な仮定・bindによる構成。本文はσ有限・π–λ法で証明する。|
|Fubini|MeasureTheory/Integral/Prod.lean f24c0e024fb48703dfa4578cfe6d287fe3540177 L334–343,443以降|Bochner積分の定理を実数値に特殊化。可積分性を保持する。|
|密度|MeasureTheory/Measure/WithDensity.lean da5aca7a728ee08f177d95a69f7ee81337c71cdf L43–49,262–304|可測集合上の積分との同一視。|
|Hahn分解|MeasureTheory/Measure/Decomposition/Hahn.lean c357699fcd813ea9c7b453016089a80036b71b0c L48以降|有限正測度2つの差で記述する版。本文は符号付き測度を導入する。|
|Lebesgue分解|MeasureTheory/Measure/Decomposition/Lebesgue.lean a76957ee6576260f6f672930eff1433ac5a3f50a L85–128,579–593,852以降,950以降|有限測度の最大積分を実現する密度の構成、SFinite/SigmaFiniteでの分割・貼り合わせ。RNを証明すべき分解の存在を仮定として逃げない。|
|RN|MeasureTheory/Measure/Decomposition/RadonNikodym.lean 5e90bcf756ef7b3d21610fad22d69a735354663d L58–71,326以降|絶対連続性→特異部分0→密度表示。σ有限の通常の形は上記instanceで得られる。本文は上限とHahn分解を組み合わせる。|

## 先行形式化
ANA2-development.lean は既存宣言の適用を中心とする先行開発版で、全15回の全対象形式化ではない。外測度・区間測度・収束定理・積分・積測度・Hahn分解・RNに関する診断を設定する。実行結果・公理監査は実ログを取得して記録する。独立数学査読および各項目の意味照合は未完了。

## 第2案の追加照合（2026-12-09）
実ファイルを再取得済みのローカルPDFから本文抽出して確認。Bogachev, Measure Theory I §1.8 Theorem 1.8.1 pp.32–33 は有限測度・左連続Fと(-∞,t)の規約。Durrett §1.1 Theorem 1.1.4 pp.3–6 は右連続Fと(a,b]、有限部分被覆による証明。第4回は後者とMathlibを採用し、前者とは連続方向を混同しない。Bogachev §2.2 Theorems 2.2.1, 2.2.5 pp.110–113 はEgorov・例外集合の総和評価。Mathlibでは測度収束から部分列への方向に有限性不要であるため本文も一般測度で証明する。Bogachev–Smolyanov §3.5 Theorem 3.5.2, Proposition 3.5.4 pp.103–104 はL¹完備性と単関数近似。本文は先行ANA1の絶対収束による完備性判定を再利用する。Analysis1.pdfの第1頁の定義・問・定理の配置を確認（書式のみ）。
追加Mathlib実ソース：
- Measure/Continuity.lean 877950b06aaa3dc9c696bf956bc80d8420096f4a L39–85: 単調増大族の測度。
- Measure/Stieltjes.lean 78af495451ab25b9ed5332681724a93aac34a0e2 L449以降,528–534: Carathéodoryを経るStieltjes測度、半開区間の公式。
- OuterMeasure/OfFunction.lean 38f3644157c7fa2bd63e41e67204354f72f36ae7 L95–135: 可算被覆の下限、単調性と劣加法性による元の集合関数との一致。
- Function/Egorov.lean e0cf2073da733f36f33c2eb03d9ea3ec31b01624 L201–268: 可測な距離、有限測度部分、例外集合の評価。
- Function/ConvergenceInMeasure.lean 1c1ca369cc83b918f8c0480f07ffb48bdee02ff4 L57–60,205–228,270以降: 測度収束の定義、概収束からの方向のみ有限性が必要、例外集合による部分列。
- Function/LpSpace/Complete.lean dedd00b95e3f2ed21777fb43aa8fbb84d39953ab L272–300,370–390: 級数を用いる完備性。本文はp=1に特化する。
- Integral/DominatedConvergence.lean 8be5fa8d3c369f2a5f6898b3290a54081a02ffc1 L57–65: Bochner優収束を実数値に特化。本文は可積分性の証明を含める。
- Measure/Map.lean d670299cef5f4ed6beb3851276cfda8e75bb0ff1 L168–170; Integral/Lebesgue/Map.lean cf7a8da34ea7319dcdbd32ff843190410909a766 L30–36: 像測度と非負積分変換公式。
第2案はLebesgue分解の残余の特異性を先に示しRNを帰結とする（Mathlibの Lebesgue.lean と整合）。独立査読・全項目対応は未完了。追加12宣言は既存定理の特殊化・接続であり、全講義の完全形式化ではない。

## 初稿化・対応記録（2026-12-09）
第2案のMathlib固定版・Google Drive実本文に基づき人間向け証明を執筆。今回、Bogachev Measure Theory I §2.2 pp.110–113 のEgorov・例外集合、§3.2 pp.177–179 の最大密度と残余、Bogachev–Smolyanov Real and Functional Analysis §3.9 pp.110–112 のRNおよび§3.11 pp.116–117 の切断・積分の記述を再確認した。有限測度の上限法をLebesgue分解の存在へ拡張し、Hahn分解は有限符号付き測度の値の有界性と上限を使って証明した。診断002はexit 0、27宣言全て標準公理のみ。21項目について関連Lean宣言と部分対応の範囲を台帳に記録。全件形式化・意味照合・出典個別照合・独立査読は未完了。非負積分の∞の規約、実・複素積分の可積分性、Borel/完備測度の区別、積測度およびRNのσ有限性を本文に明記。
