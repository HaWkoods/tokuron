# 特論 公開版一覧

公開・確認版の版情報と原稿・検証記録の対応。制作規約は[AGENTS.md](AGENTS.md)。

## 2026年12月28日　特別講義「変数変換公式はどこまで簡単に証明できるか」第3稿・改訂確認版

[補題2.2（6–7頁）](https://hawkoods.github.io/tokuron/pdf-special/SPECIAL-002-rev3.pdf#page=6)では、開集合上の一致から外正則性で Borel 集合上の一致を導く。[第7回（21–24頁）](https://hawkoods.github.io/tokuron/pdf-special/SPECIAL-002-rev3.pdf#page=21)では、総和核で平均した測度の極限を試験関数と線形化の両側から計算する。A4縦48頁、全15回、94項目。独立査読と全項目の形式検証は未完了。

[講義サイト](https://hawkoods.github.io/tokuron/#SPECIAL-002) ・ [公開PDF](docs/pdf-special/SPECIAL-002-rev3.pdf) ・ [固定原稿](https://github.com/HaWkoods/tokuron/tree/b7c4866460dcd5ec2a17393341dc2d2011008f22/lectures/SPECIAL-002) ・ [知識台帳](registry/knowledge/SPECIAL-002.json) ・ [改訂・検査記録](plans/SPECIAL-002.md) ・ [Lean 開発時診断](verification/drafts/SPECIAL-002-rev3-diagnostic.json)

## 2026年12月26日　解析学Ⅱ　定義14.1・改訂確認版（執筆中）

[解析学Ⅱ](https://hawkoods.github.io/tokuron/#ANA2)の[定義14.1「有限符号付き測度」](https://hawkoods.github.io/tokuron/pdf-clarity/ANA2-signed.pdf#page=37)で、空集合の値と可算加法性を式で示した。37頁に絶対収束の証明、38頁に有限正測度の差の計算を補った。A4縦43頁、全15回、全263項目の番号を維持。追加4項目を Lean で確認した。科目全体の形式検証と独立査読は未完了。

[公開PDF](docs/pdf-clarity/ANA2-signed.pdf) ・ [原稿](https://github.com/HaWkoods/tokuron/tree/7ad1e8449403cfb49a74fe7f29f951bcd983c734/lectures/ANA2/preview) ・ [知識台帳](registry/knowledge/ANA2.json) ・ [改訂・検査記録](verification/drafts/ANA2-signed-20261226.md) ・ [12月17日版](docs/pdf-clarity/ANA2-affine.pdf)

## 2026年12月18日　Fourier解析学　第2稿・増補確認版（執筆中）

[講義サイト](https://hawkoods.github.io/tokuron/#FOU)・[公開PDF](docs/pdf-clarity/FOU-rev2.pdf)・[原稿](https://github.com/HaWkoods/tokuron/tree/4fe677351133d8c039c28d1021f02fc792f3d086/lectures/FOU)・[台帳](registry/knowledge/FOU.json)・[点検記録](verification/drafts/FOU-rev2-review.md)。A4縦41頁、全15回、139項目。例題30題と問40題に解答付き。全項目の形式検証・独立査読は未完了。第1稿は従来のURLに保存。

## 2026年12月17日　解析学Ⅱ　系13.16・改訂確認版（執筆中）

[解析学Ⅱ](https://hawkoods.github.io/tokuron/#ANA2)の[系13.16「アフィン変換」](https://hawkoods.github.io/tokuron/pdf-clarity/ANA2-affine.pdf#page=36)を、一次元の長さと Tonelli の定理に基づく直接証明に改訂した。定理13.15の証明と全263項目の番号は維持した。全15回、A4縦、43頁。像の測度と可測性を Lean で別証明により確認した。本文の全手順の形式化と独立査読は未完了。[改訂・検査記録](verification/drafts/ANA2-affine-20261217.md) と [組版記録](https://github.com/HaWkoods/tokuron/actions/runs/49902120219) を参照。

| 科目・PDF | ID | 頁 | TeX | 知識台帳 | 旧確認版 |
| --- | --- | ---: | --- | --- | --- |
| [解析学Ⅱ](docs/pdf-clarity/ANA2-affine.pdf) | ANA2 | 43 | [原稿](https://github.com/HaWkoods/tokuron/tree/c486a275ebaac0d09df20e7cab526e95f901a9b7/lectures/ANA2/preview) | [台帳](https://github.com/HaWkoods/tokuron/blob/7a5de65f366babb1d1751d3ef2b366ba4f59fead/registry/knowledge/ANA2.json) | [12月15日版](docs/pdf-clarity/ANA2.pdf) |

## 2026年12月17日　Fourier解析学　第1稿・確認版（執筆中）

三年次後期の[Fourier解析学](https://hawkoods.github.io/tokuron/#FOU)を掲載。[公開PDF](https://hawkoods.github.io/tokuron/pdf-clarity/FOU.pdf)はA4縦・32頁・全15回。全128項目のうち例題28題・問34題はすべて解答付き。全項目の形式検証・独立査読・意味依存監査は未完了。[制作・検査記録](verification/drafts/FOU-review.md) と [組版記録](https://github.com/HaWkoods/tokuron/actions/runs/49883860909) を参照。

| 科目・PDF | ID | 頁 | TeX | 知識台帳 | 校正 |
| --- | --- | ---: | --- | --- | --- |
| [Fourier解析学](docs/pdf-clarity/FOU.pdf) | FOU | 32 | [原稿](https://github.com/HaWkoods/tokuron/tree/5e95b3f3724672e650dffb3fd7ca79882879d448/lectures/FOU) | [台帳](https://github.com/HaWkoods/tokuron/blob/95cfb9d4fc6942a1638bb50919c6730e0a94f2b9/registry/knowledge/FOU.json) | [指摘・訂正コメント](https://hawkoods.github.io/tokuron/review.html?course=FOU) |

## 2026年12月17日　数理論理学　第3稿・改訂確認版

[公開PDF](https://hawkoods.github.io/tokuron/pdf-clarity/LOG-rev3.pdf) では、通常の数学の命題、論理式、式について述べる命題の関係を明記した。命題1.14、例題1.15・4.11を追加。全15回、A4縦、全218項目（問50問）。全項目の形式検証と独立査読は未完。[改訂・検査記録](verification/drafts/LOG-propositions-20261217.md) と [組版記録](https://github.com/HaWkoods/tokuron/actions/runs/49858192869) を参照。

| 科目・PDF | ID | 頁 | TeX | 知識台帳 | 旧確認版 |
| --- | --- | ---: | --- | --- | --- |
| [数理論理学](docs/pdf-clarity/LOG-rev3.pdf) | LOG | 49 | [原稿](https://github.com/HaWkoods/tokuron/tree/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG) | [台帳](registry/knowledge/LOG.json) | [12月15日版](docs/pdf-clarity/LOG.pdf) |

## 2026年12月15日　記号・証明改訂確認版

[原稿の固定版](https://github.com/HaWkoods/tokuron/commit/3b6894f3fcf11f39e76a5e87c1869a2482c907e5) に基づく確認版。[改訂箇所](verification/clarity-20261215/changes.md) と [組版記録](https://github.com/HaWkoods/tokuron/actions/runs/49538806537) を参照。全科目ともA4・全15回。形式検証、独立査読、全項目の精査は未完了。30頁未満の科目は分量についても要再点検。

| 科目・PDF | ID | 頁 | TeX | 知識台帳 | 旧確認版 |
| --- | --- | ---: | --- | --- | --- |
| [微分積分学Ⅰ](docs/pdf-clarity/CAL1.pdf) | CAL1 | 30 | [原稿](lectures/CAL1/preview.tex) | [台帳](registry/preview/CAL1.json) | [前版](docs/pdf-revised/CAL1.pdf) |
| [線形代数学Ⅰ](docs/pdf-clarity/LIN1.pdf) | LIN1 | 30 | [原稿](lectures/LIN1/preview.tex) | [台帳](registry/preview/LIN1.json) | [前版](docs/pdf-revised/LIN1.pdf) |
| [集合と論理](docs/pdf-clarity/SET.pdf) | SET | 25 | [原稿](lectures/SET/preview.tex) | [台帳](registry/preview/SET.json) | [前版](docs/pdf-revised/SET.pdf) |
| [微分積分学Ⅱ](docs/pdf-clarity/CAL2.pdf) | CAL2 | 35 | [原稿](lectures/CAL2/preview/main.tex) | [台帳](registry/knowledge/CAL2.json) | [前版](docs/pdf-revised/CAL2.pdf) |
| [線形代数学Ⅱ](docs/pdf-clarity/LIN2.pdf) | LIN2 | 35 | [原稿](lectures/LIN2/preview/main.tex) | [台帳](registry/knowledge/LIN2.json) | [前版](docs/pdf-revised/LIN2.pdf) |
| [位相空間論](docs/pdf-clarity/TOP.pdf) | TOP | 38 | [原稿](lectures/TOP/preview/main.tex) | [台帳](registry/knowledge/TOP.json) | [前版](docs/pdf-revised/TOP.pdf) |
| [群論](docs/pdf-clarity/GRP.pdf) | GRP | 26 | [原稿](lectures/GRP/preview/main.tex) | [台帳](registry/knowledge/GRP.json) | [前版](docs/pdf-revised/GRP.pdf) |
| [解析学Ⅰ](docs/pdf-clarity/ANA1.pdf) | ANA1 | 33 | [原稿](lectures/ANA1/main.tex) | [台帳](registry/preview/ANA1.json) | [前版](docs/pdf-revised/ANA1.pdf) |
| [曲線と曲面](docs/pdf-clarity/CUR.pdf) | CUR | 36 | [原稿](lectures/CUR/main.tex) | [台帳](registry/knowledge/CUR.json) | [前版](docs/pdf-revised/CUR.pdf) |
| [常微分方程式論Ⅰ](docs/pdf-clarity/ODE1.pdf) | ODE1 | 32 | [原稿](lectures/ODE1/main.tex) | [台帳](registry/knowledge/ODE1.json) | [前版](docs/pdf-revised/ODE1.pdf) |
| [確率論Ⅰ](docs/pdf-clarity/PRO1.pdf) | PRO1 | 36 | [原稿](lectures/PRO1/main.tex) | [台帳](registry/knowledge/PRO1.json) | [前版](docs/pdf-revised/PRO1.pdf) |
| [環論](docs/pdf-clarity/RING.pdf) | RING | 36 | [原稿](lectures/RING/preview/main.tex) | [台帳](registry/knowledge/RING.json) | [前版](docs/pdf-revised/RING.pdf) |
| [解析学Ⅱ](docs/pdf-clarity/ANA2.pdf) | ANA2 | 42 | [原稿](lectures/ANA2/preview/main.tex) | [台帳](registry/knowledge/ANA2.json) | [前版](docs/pdf-revised/ANA2.pdf) |
| [複素解析学Ⅰ](docs/pdf-clarity/CX1.pdf) | CX1 | 38 | [原稿](lectures/CX1/main.tex) | [台帳](registry/knowledge/CX1.json) | [前版](docs/pdf-revised/CX1.pdf) |
| [多様体論Ⅰ](docs/pdf-clarity/MAN1.pdf) | MAN1 | 33 | [原稿](lectures/MAN1/main.tex) | [台帳](registry/knowledge/MAN1.json) | [前版](docs/pdf-revised/MAN1.pdf) |
| [常微分方程式論Ⅱ](docs/pdf-clarity/ODE2.pdf) | ODE2 | 35 | [原稿](lectures/ODE2/main.tex) | [台帳](registry/knowledge/ODE2.json) | [前版](docs/pdf-revised/ODE2.pdf) |
| [数理統計学Ⅰ](docs/pdf-clarity/STAT1.pdf) | STAT1 | 31 | [原稿](lectures/STAT1/main.tex) | [台帳](registry/knowledge/STAT1.json) | [前版](docs/pdf-revised/STAT1.pdf) |
| [体論・Galois理論](docs/pdf-clarity/GAL.pdf) | GAL | 34 | [原稿](lectures/GAL/main.tex) | [台帳](registry/knowledge/GAL.json) | [前版](docs/pdf-revised/GAL.pdf) |
| [整数論Ⅰ](docs/pdf-clarity/NT.pdf) | NT | 32 | [原稿](lectures/NT/main.tex) | [台帳](registry/knowledge/NT.json) | [前版](docs/pdf-revised/NT.pdf) |
| [関数解析学Ⅰ](docs/pdf-clarity/FA1.pdf) | FA1 | 35 | [原稿](lectures/FA1/main.tex) | [台帳](registry/knowledge/FA1.json) | [前版](docs/pdf-revised/FA1.pdf) |
| [複素解析学Ⅱ](docs/pdf-clarity/CX2.pdf) | CX2 | 32 | [原稿](lectures/CX2/main.tex) | [台帳](registry/knowledge/CX2.json) | [前版](docs/pdf-revised/CX2.pdf) |
| [多様体論Ⅱ](docs/pdf-clarity/MAN2.pdf) | MAN2 | 32 | [原稿](lectures/MAN2/main.tex) | [台帳](registry/knowledge/MAN2.json) | [前版](docs/pdf-revised/MAN2.pdf) |
| [代数的位相幾何学Ⅰ](docs/pdf-clarity/AT1.pdf) | AT1 | 37 | [原稿](lectures/AT1/main.tex) | [台帳](registry/knowledge/AT1.json) | [前版](docs/pdf-revised/AT1.pdf) |
| [偏微分方程式論Ⅰ](docs/pdf-clarity/PDE1.pdf) | PDE1 | 32 | [原稿](lectures/PDE1/main.tex) | [台帳](registry/knowledge/PDE1.json) | [前版](docs/pdf-revised/PDE1.pdf) |
| [確率論Ⅱ](docs/pdf-clarity/PRO2.pdf) | PRO2 | 35 | [原稿](lectures/PRO2/main.tex) | [台帳](registry/knowledge/PRO2.json) | [前版](docs/pdf-revised/PRO2.pdf) |
| [数値解析学](docs/pdf-clarity/NUM.pdf) | NUM | 37 | [原稿](lectures/NUM/main.tex) | [台帳](registry/knowledge/NUM.json) | [前版](docs/pdf-revised/NUM.pdf) |
| [数理論理学](docs/pdf-clarity/LOG.pdf) | LOG | 35 | [原稿](https://github.com/HaWkoods/tokuron/blob/3b6894f3fcf11f39e76a5e87c1869a2482c907e5/lectures/LOG/main.tex) | [台帳](https://github.com/HaWkoods/tokuron/blob/3b6894f3fcf11f39e76a5e87c1869a2482c907e5/registry/knowledge/LOG.json) | [前版](docs/pdf-revised/LOG.pdf) |
| [可換環論](docs/pdf-clarity/COMM.pdf) | COMM | 39 | [原稿](lectures/COMM/main.tex) | [台帳](registry/knowledge/COMM.json) | [前版](docs/pdf-revised/COMM.pdf) |
| [圏論Ⅰ](docs/pdf-clarity/CAT1.pdf) | CAT1 | 36 | [原稿](lectures/CAT1/main.tex) | [台帳](registry/knowledge/CAT1.json) | [前版](docs/pdf-revised/CAT1.pdf) |
| [非線型積分汎関数の表現論](docs/pdf-clarity/SPECIAL-001.pdf) | SPECIAL-001 | 34 | [原稿](lectures/SPECIAL-001/main.tex) | [台帳](registry/knowledge/SPECIAL-001.json) | [前版](docs/pdf-special/Nonlinear_integral_functionals-rev2.pdf) |

## 過去の公開記録

### 特別講義

- [加熱の数理 I　熱力学と伝熱の基礎（SPECIAL-003・第2稿・改訂確認版・A4・39頁・全15回）](docs/pdf-special/SPECIAL-003-rev2.pdf) — [原稿](lectures/SPECIAL-003/main.tex)・[台帳](registry/knowledge/SPECIAL-003.json)・[検査記録](plans/SPECIAL-003-rev2.md)。2026年12月19日公開。全項目の形式検証・独立査読は未完了。
- [変数変換公式はどこまで簡単に証明できるか（SPECIAL-002・第3稿・改訂確認版・A4・48頁・全15回）](docs/pdf-special/SPECIAL-002-rev3.pdf) — [原稿](lectures/SPECIAL-002/main.tex)・[台帳](registry/knowledge/SPECIAL-002.json)・[第2稿](docs/pdf-special/SPECIAL-002-rev2.pdf)・[第2稿原稿](https://github.com/HaWkoods/tokuron/tree/c53fc2ef96e8ff43fd95ab38c96924adc072257f/lectures/SPECIAL-002)・[第2稿台帳](https://github.com/HaWkoods/tokuron/blob/c53fc2ef96e8ff43fd95ab38c96924adc072257f/registry/knowledge/SPECIAL-002.json)・[初稿](docs/pdf-special/SPECIAL-002.pdf)・[初稿原稿](https://github.com/HaWkoods/tokuron/blob/417685000405f16bbac68a9e6702d42f2ef3e6dc/lectures/SPECIAL-002/main.tex)・[初稿台帳](https://github.com/HaWkoods/tokuron/blob/417685000405f16bbac68a9e6702d42f2ef3e6dc/registry/knowledge/SPECIAL-002.json)・[検査記録](plans/SPECIAL-002.md)。2026年12月28日公開。全項目の形式検証・独立査読は未完了。

通常の学期別カリキュラムとは独立した講義レジュメ。通常科目の科目数・講義数・先修関係には算入しない。確認版は正式完成版と区別する。

- [非線型積分汎関数の表現論（SPECIAL-001・第2稿精査増補確認版・A4・34頁・全15回）](docs/pdf-special/Nonlinear_integral_functionals-rev2.pdf) — [旧版](docs/pdf-special/Nonlinear_integral_functionals.pdf) — [原稿](lectures/SPECIAL-001/main.tex) — [精査記録](verification/drafts/SPECIAL-001-rev2/review.md) — [知識台帳](registry/knowledge/SPECIAL-001.json)。旧98項目の番号を維持し、63項目増補（全161項目・演習35問）。全項目の形式検証・独立査読・意味依存監査は未完。正式完成版ではない。

### 公開レジュメ

2026-12-14 記号明示一次改訂の確認版17科目。正式版は保持し、旧確認版は直前の固定コミット d16fe428007c7afb249a533a02277726b171281c で参照可能。全対象の独立数学査読・Lean再検証・意味依存監査は未完。集合と論理・群論は標準分量未達。


- [3年次前期・全12科目の横断精査記録（2026-12-13）](verification/semester5-cross-review-2026-12-13.md)

- [偏微分方程式論Ⅰ（第3稿・増補確認版・A4・31頁・全15回）](docs/pdf-revised/PDE1.pdf) — [原稿](lectures/PDE1/main.tex) — [改訂・検査記録](verification/drafts/PDE1-semester5-revision-003.md)。全194知識項目・演習47問。全対象形式検証・独立数学査読・意味依存監査は未完。正式完成版ではない。

- [数値解析学（第2稿・精査増補確認版・A4・37頁・全15回）](docs/pdf-revised/NUM.pdf) — [原稿](lectures/NUM/main.tex) — [Mathematica実習15本](lectures/NUM/labs) — [精査記録](verification/drafts/NUM-review-003.md)。175知識項目、20計算実験。Wolfram・Lean実行検証および独立査読未完、正式完成版ではない。

- [圏論Ⅰ（第3稿・精査増補確認版・A4・36頁・全15回）](docs/pdf-revised/CAT1.pdf) — [原稿](lectures/CAT1/main.tex) — [精査・増補記録](verification/drafts/CAT1-enrichment-003.md) — [組版・公開記録](verification/drafts/CAT1-pdf-revision-003.md)。全212知識項目、84図式、旧181 ID維持。全対象形式検証・依存監査・独立数学査読は未完。正式完成版ではない。

- [可換環論（第2稿・定理名修正版・A4・39頁・全15回）](docs/pdf-revised/COMM.pdf) — [原稿](lectures/COMM/main.tex) — [改訂記録](verification/drafts/COMM-revision-002.md) — [組版・公開記録](verification/drafts/COMM-pdf-revision-003.md)。全281知識項目、定理55・例題51・問49。全対象形式検証・暗黙依存監査・独立数学査読は未完了。正式完成版ではない。

- [代数的位相幾何学Ⅰ（第3稿・Mathlib照合中確認版・A4・36頁・全15回）](docs/pdf-revised/AT1.pdf) — [原稿](lectures/AT1/main.tex) — [Mathlib照合・改訂記録](verification/drafts/AT1-mathlib-item-audit.md) — [組版検査・公開記録](verification/drafts/AT1-pdf-revision-003.md)。全260知識ID維持、9項目修正。全項目の一次対応調査は完了、全対象形式検証・独立数学査読・全意味照合は未完。正式完成版ではない。

- [複素解析学Ⅱ（第2稿・増補確認版・A4・31頁・全15回）](docs/pdf-revised/CX2.pdf) — [原稿](lectures/CX2/main.tex) — [改訂・検査記録](verification/drafts/CX2-semester5-revision-002.md)。全170知識項目・演習36問。全対象形式検証・独立数学査読・意味依存監査は未完。正式完成版ではない。

- [関数解析学Ⅰ（第3稿・増補確認版・A4・34頁・全15回）](docs/pdf-revised/FA1.pdf) — [原稿](lectures/FA1/main.tex) — [改訂・検査記録](verification/drafts/FA1-semester5-revision-003.md)。全202知識項目・演習32問。全対象形式検証・独立数学査読・意味依存監査は未完。正式完成版ではない。

- [整数論Ⅰ（第2稿・改訂確認版・A4・31頁・全15回）](docs/pdf-revised/NT.pdf) — [原稿](lectures/NT/main.tex) — [改訂・公開記録](verification/drafts/NT-pdf-revision-002.md)。全221知識項目の意味照合・全対象形式検証・先行参照の意味監査・独立数学査読は未完了。正式完成版ではない。


- [多様体論Ⅱ（第2稿・改訂確認版・A4・31頁・全15回）](docs/pdf-revised/MAN2.pdf) — [原稿](lectures/MAN2/main.tex) — [改訂・公開記録](verification/drafts/MAN2-pdf-revision-002.md)。全219知識項目の意味照合・全対象形式検証・先行参照の意味監査・独立数学査読は未完了。正式完成版ではない。


- [体論・Galois理論（記号明示監査確認版・A4・34頁・全15回）](docs/pdf-revised/GAL.pdf) — [原稿](lectures/GAL/main.tex) — [改訂・公開記録](verification/drafts/GAL-pdf-revision-002.md)。全211知識項目の意味照合・全対象形式検証・先行参照の意味監査・独立数学査読は未完了。正式完成版ではない。


- [数理統計学Ⅰ（記号明示改訂確認版・A4・30頁・全15回）](docs/pdf-revised/STAT1.pdf) — [原稿](lectures/STAT1/main.tex) — [制作・公開記録](verification/drafts/STAT1-pdf-draft-review.md)。全185知識項目の意味照合・全対象形式検証・先行参照の意味監査・独立数学査読は未完了。正式完成版ではない。 — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。


- [常微分方程式論Ⅱ（記号明示改訂確認版・A4・35頁・全15回）](docs/pdf-revised/ODE2.pdf) — [原稿](lectures/ODE2/main.tex) — [改訂・公開記録](verification/drafts/ODE2-pdf-revision-002.md)。全188知識項目の意味照合・全対象形式検証・先行参照の意味監査・独立数学査読は未完了。正式完成版ではない。 — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。


- [多様体論Ⅰ（記号明示改訂確認版・A4・32頁・全15回）](docs/pdf-revised/MAN1.pdf) — [原稿](lectures/MAN1/main.tex) — [改訂・公開記録](verification/drafts/MAN1-pdf-revision-002.md)。全211知識項目の意味照合・全対象形式検証・先行参照の意味監査・独立数学査読は未完了。正式完成版ではない。 — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。


- [複素解析学Ⅰ（記号明示改訂確認版・A4・38頁・全15回）](docs/pdf-revised/CX1.pdf) — [原稿](lectures/CX1/main.tex) — [改訂・公開記録](verification/drafts/CX1-pdf-revision-002.md)。先行開発Lean17宣言の実行・公理監査は成功。全242知識項目の意味照合・全対象形式検証・先行参照の意味監査・独立数学査読は未完了。正式完成版ではない。 — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。

- [解析学Ⅱ（記号明示改訂確認版・A4・39頁・全15回）](docs/pdf-revised/ANA2.pdf) — [増補原稿](lectures/ANA2/preview/main.tex) — [増補記録](verification/drafts/ANA2-next/review.md)。全263知識項目。定義1.6・2.3を補完済み。主張151項目の記号明示を改訂、番号変更なし。証明内記号点検は未完。全対象形式検証・独立数学査読は未完了。 — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。

- [環論（記号明示改訂確認版・A4・36頁・全15回）](docs/pdf-revised/RING.pdf) — [増補原稿](lectures/RING/preview/main.tex) — [増補記録](verification/drafts/RING-next/review.md)。全263知識項目。全対象形式検証・独立数学査読は未完了。 — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。

- [確率論Ⅰ（記号明示改訂確認版・A4・36頁・全15回）](docs/pdf-revised/PRO1.pdf) — [原稿](lectures/PRO1/main.tex) — [増補・公開記録](verification/drafts/PRO1-enrichment-003.md)。全236知識項目。全対象形式検証・意味照合・独立数学査読は未完了。 — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。
- [確率論Ⅱ（第2稿・増補確認版・A4・34頁・全15回）](docs/pdf-revised/PRO2.pdf) — [原稿](lectures/PRO2/main.tex) — [改訂・検査記録](verification/drafts/PRO2-semester5-revision-002.md)。全197知識項目・演習48問。全対象形式検証・独立数学査読・意味依存監査は未完。正式完成版ではない。

- [数理論理学（第2稿・増補確認版・A4・35頁・全15回）](docs/pdf-revised/LOG.pdf) — [原稿](lectures/LOG/main.tex) — [改訂・検査記録](verification/drafts/LOG-semester5-revision-002.md)。全215知識項目・演習50問。全対象形式検証・独立数学査読・意味依存監査は未完。正式完成版ではない。

- [常微分方程式論Ⅰ（記号明示改訂確認版・A4・31頁・全15回）](docs/pdf-revised/ODE1.pdf) — [原稿](lectures/ODE1/main.tex) — [改訂・公開記録](verification/drafts/ODE1-pdf-revision-002.md)。既存開発Lean69宣言の成功は旧コードの履歴であり、第2稿全体の形式検証・独立数学査読は未完了。正式完成版ではない。 — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。

- [曲線と曲面（記号明示改訂確認版・A4・36頁・全15回）](docs/pdf-revised/CUR.pdf) — [原稿](lectures/CUR/main.tex) — [改訂・組版・公開記録](verification/drafts/CUR-pdf-revision-019.md)。開発版Lean検証019は567宣言すべて成功。原稿全105対象の意味照合・独立数学査読は未完了。正式完成版ではない。 — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。

- [解析学Ⅰ（記号明示改訂確認版・A4・33頁・全15回）](docs/pdf-revised/ANA1.pdf) — [原稿](lectures/ANA1/main.tex) — [改訂・公開記録](verification/drafts/ANA1-pdf-revision-007.json)。Lean実行検証007は全493宣言成功。第2稿の独立した意味照合・数学査読は未完了。 — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。

### 第一次本文改訂・確認版（2026年12月7日）

ユーザーの指示により、全7科目の数学的な行間を補った改訂候補を閲覧用に先行公開する。正式版・A4組版確認版はそのまま保持する。改訂確認版は執筆中であり、標準分量・数学査読・台帳およびLean照合の完了を意味しない。先行科目の参照番号に未照合の箇所がある。

- [微分積分学Ⅰ（記号明示改訂確認版・A4・30頁・全15回）](docs/pdf-revised/CAL1.pdf) — [改訂記録](verification/drafts/CAL1-exposition-review.md) — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。
- [線形代数学Ⅰ（記号明示改訂確認版・A4・30頁・全15回）](docs/pdf-revised/LIN1.pdf) — [改訂記録](verification/drafts/LIN1-exposition-review.md) — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。
- [集合と論理（記号明示改訂確認版・A4・25頁・全15回）](docs/pdf-revised/SET.pdf) — [改訂記録](verification/drafts/SET-exposition-review.md) — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。
- [微分積分学Ⅱ（記号明示改訂確認版・A4・35頁・全15回）](docs/pdf-revised/CAL2.pdf) — [増補原稿](lectures/CAL2/preview/main.tex) — [増補記録](verification/drafts/CAL2-next/review.md)。全175知識項目。全対象形式検証・独立数学査読は未完了。 — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。
- [線形代数学Ⅱ（記号明示改訂確認版・A4・35頁・全15回）](docs/pdf-revised/LIN2.pdf) — [増補原稿](lectures/LIN2/preview/main.tex) — [増補記録](verification/drafts/LIN2-next/review.md)。全179知識項目。全対象形式検証・独立数学査読は未完了。 — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。
- [位相空間論（記号明示改訂確認版・A4・37頁・全15回）](docs/pdf-revised/TOP.pdf) — [増補原稿](lectures/TOP/preview/main.tex) — [増補・公開記録](verification/drafts/TOP-next/review.md)。全226知識項目。全対象形式検証・独立数学査読は未完了。旧正式版は保持。 — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。
- [群論（記号明示改訂確認版・A4・26頁・全15回）](docs/pdf-revised/GRP.pdf) — [増補原稿](lectures/GRP/preview/main.tex) — [増補記録](verification/drafts/GRP-next/review.md)。全135知識項目。全対象形式検証・独立数学査読は未完了。標準分量未達。 — 2026-12-14の記号明示改訂。当該既存検証・改訂記録は前版を含む履歴であり、現行全対象の独立査読・再形式検証は未完。

[全7科目の公開確認記録](verification/exposition-preview-publication-2026-12-07.md)

全7科目のA4組版を実施。集合と論理・線形代数学Ⅱ・位相空間論・群論は数学本文不変の正式な組版改訂版に差し替えた。微分積分学Ⅰ・Ⅱおよび線形代数学Ⅰは現行原稿と旧知識台帳の内容差が残るため、A4組版確認版を先行公開し、旧正式版を保持する。[組版検査・移行記録](verification/a4-layout-review-2026-12-07.md)。分量・内容の増補は未完了。

- [微分積分学Ⅰ（A4組版確認版・22ページ・全15回）](docs/pdf-a4/CAL1.pdf) — [旧正式A5版・31ページ](docs/pdf/CAL1.pdf) — 原稿・台帳照合中
- [線形代数学Ⅰ（A4組版確認版・24ページ・全15回）](docs/pdf-a4/LIN1.pdf) — [旧正式A5版・36ページ](docs/pdf/LIN1.pdf) — 原稿・台帳照合中
- [集合と論理（全15回、A4・20ページ）](docs/pdf/SET.pdf) — [pLaTeX正本](lectures/SET/main.tex)
- [微分積分学Ⅱ（A4組版確認版・25ページ・全15回）](docs/pdf-a4/CAL2.pdf) — [旧正式A5版・37ページ](docs/pdf/CAL2.pdf) — 原稿・台帳照合中
- [線形代数学Ⅱ（全15回、A4・19ページ）](docs/pdf/LIN2.pdf) — [pLaTeX正本](lectures/LIN2/main.tex)
- [位相空間論（全15回、A4・18ページ）](docs/pdf/TOP.pdf) — [pLaTeX正本](lectures/TOP/main.tex)
- [群論（全15回、A4・13ページ）](docs/pdf/GRP.pdf) — [pLaTeX正本](lectures/GRP/main.tex)

微分積分学Ⅰの完成版は単一の main.tex に統合されており、旧 `01.tex` は履歴用で参照しない。

[2026-12-11 最新確認版の一括公開記録](verification/publication-2026-12-11.md)

### 定理名表記の改訂（2026年12月12日）

曲線と曲面・多様体論Ⅱ・常微分方程式論Ⅱ・解析学Ⅱ・整数論Ⅰの名称修正済み確認版を公開。頁数・数学的主張・知識IDは維持。詳細は[検査記録](verification/drafts/theorem-name-review-2026-12-12.md)。正式完成判定は従前どおり未完。


### 2026-12-14 記号明示改訂確認版の一括公開検査

対象は1年次前期から2年次後期までの17科目（全255講義、実PDF 564頁）。原稿固定コミット d16fe428007c7afb249a533a02277726b171281c と各ビルドのコミットを比較し、対象科目原稿・共通TeX・ビルドスクリプトに追加変更がないことを確認。各成果物を取得し、実PDFの頁数・A4判・文字抽出・フォント埋込・TeXログ（未解決参照、Overfull、エラー、Missing character等）を検査した。全頁の縮小画像による配置確認を実施したが、数式・日本語の字形の全頁拡大精査と数学的独立査読は未完。集合と論理・群論は標準分量未達のため確認版のまま。旧正式版・旧検証判定・数学原稿は変更していない。

ローカルGitHub直接接続はDNS解決失敗。隔離した公開準備ブランチにおける一回限りのActions（run 49281136836）で、取得PDFのSHA256を全件照合して登録し、派生索引12件を更新、`--check` の未更新0件を確認。登録結果は固定コミット a1781f28751f51b6e83eb36fef8e941edaaf827e。公開元の一覧とサイトの実頁数・リンクを読み戻し照合した。正式完成判定への昇格は行わない。

| 科目 | Actions artifact ID | A4頁数 |
|---|---:|---:|
| CAL1 | 16664152300 | 30 |
| LIN1 | 16664901448 | 30 |
| SET | 16664657441 | 25 |
| CAL2 | 16668450658 | 35 |
| LIN2 | 16668152308 | 35 |
| TOP | 16668217161 | 37 |
| GRP | 16669059270 | 26 |
| ANA1 | 16669870346 | 33 |
| CUR | 16669785570 | 36 |
| ODE1 | 16669960355 | 31 |
| PRO1 | 16669666717 | 36 |
| RING | 16684616549 | 36 |
| ANA2 | 16684283817 | 39 |
| CX1 | 16684592681 | 38 |
| MAN1 | 16684524058 | 32 |
| ODE2 | 16684811871 | 35 |
| STAT1 | 16684784119 | 30 |

### 2026-12-14 体論・Galois理論の記号明示監査確認版

- [監査・公開検査記録](verification/notation-audit/year3-sem1/GAL-publication.md)。211項目個別点検（179修正・32修正不要）、272箇所改訂。正式完成版ではない。残る11科目の個別監査・公開は未完了。
