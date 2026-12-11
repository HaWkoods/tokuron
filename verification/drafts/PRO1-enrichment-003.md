# PRO1 第3稿増補記録（2026-12-11）

## 固定資料・範囲
- 最新 AGENTS.md blob e4ade2bc44262010ccd97cb5b0c4a456ce3c7611 と README.md を取得。旧第2稿は全15回・30頁・217項目。現行公開PDFは変更しない。
- Google Drive の R. Durrett, Probability: Theory and Examples, Version 5 (2019), §2.1.3 pp.49–52, Theorems 2.1.15–2.1.16, 2.1.18, 2.1.20 の本文を今回取得・確認。独立和の畳み込み、指数和、正規和の平方完成を採用。§3.7.3 pp.180–182 の同時密度の周辺化・変数変換の議論も確認した。Poisson過程自体は先取りしない。非公開リンク・PDF原本は転載しない。
- Mathlib 固定版 fc4f59e577feb1a4956671bc04ac18aaaf8cd842（Lean 4.36.0）のソースを確認。Integral/Prod.lean blob f24c0e024fb48703dfa4578cfe6d287fe3540177 L443–477（累次積分）、L513–547（積関数の積分）、Probability/Independence/Basic.lean blob 717ee22f3048d650c788ab73aba2021be33fe8c8 L642–650, 685–706（独立性と積分布）、Probability/Density.lean blob 3dfbcd2a7c3eff0e7401c8aab8b24aff7494f618 L283以降（密度の積）。測度論の証明をそのまま採用せず、既習のJordan積分・有限切断・連続性で再構成。
- CAL2 の前学期台帳 CAL2-C-12.2, CAL2-T-14.2 と現行 TeX blob d41af1d2f78b7b4b4c2fa325443ca2089f3b8391 の L363–367, L439–445 を照合。旧台帳の行番号319,386は増補後にずれているため定理名で検索して実在を確認した。CAL2台帳の全行位置の修正は本件外。

## 実制作
- 作業ブランチ draft/pro1-enrichment-003。先行Lean候補 verification/drafts/PRO1-enrichment-003.lean は 31ce438d2616fec1df1040b4a4e964e91ff87819。実ソースで確認した integral_prod_mul を用いる一般Lebesgue積分の対応候補であり、Riemann積分との意味照合や追加19件の形式化は未完了。
- 第11回 11.15–11.26（同時・周辺・条件付き密度、独立性、全期待値、変数変換、畳み込み、例題・演習）、第12回 12.17–12.23（指数和、正規和、標本平均、最小・最大値、順序統計量）。追加19項目。旧217IDと登録済み本文を全件保持し、全236IDの重複0。原稿11.tex blob ef80e7475f1e527d1bd0071ab6bf914713a9e135、12.tex blob 20c05e858c6d1051505ad4478b118bf4df2504ec、main.tex blob 82ccdd55061e93c3835cb9d87c2459d6c34897e6、原稿固定コミット 2b90c2744dccf2d2e1462eb273591919a36f04f4。知識台帳同期 blob 80d0eb933e722cb42cab9162d051b486163991b1、index blob 92b94fc106e1847f7b685e2e2241197c4f4cada4。
- 条件付き密度は零確率の事象に商を適用するのでなく、狭い区間での条件付けの極限で意味付け。畳み込みは有界で有限個の不連続点をもつ密度に限定し、有限領域の積分と一様な尾誤差評価で証明。一般測度論・無限領域での無条件なFubiniは仮定しない。

## 組版と残作業
- ローカルで command -v を実行し platex と dvipdfmx が存在、lean と lake はPATHにない。git ls-remote https://github.com/HaWkoods/tokuron.git HEAD は Could not resolve host: github.com。GitHub連携でTeX取得・保存は成功。既設 build-pdf.yml は main の docs/pdf/*.pdf と GRP 候補が対象であり PRO1 の未公開候補を直接ビルドしない。
- 作業ブランチだけに公開を伴わない候補ビルド workflow を作成（366cff1caedde68efb0d715fe3dad2168e2712f2）。run 48788704048 / job 149995700703 の起動を実確認。記録時点では TeX インストール中、ビルド・PDF取得・全頁検査は未完了。既存の公開版は保持。
- 次工程：run のログと成果物取得、PDFの用紙・頁数・全頁表示検査、追加主張の独立査読・Lean対応・先行知識参照の監査、確認版公開の判断。正式完成とは扱わない。
