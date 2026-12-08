# PRO1 — Mathlib・Google Drive照合と先行形式化 001

## Google Drive資料（本文確認済み）
- S. E. Shreve, Stochastic Calculus for Finance I: The Binomial Asset Pricing Model (2004), §§2.1–2.2, pp.25–28。有限標本空間の点質量を先に置き事象の確率を和として定める構成、確率変数とその分布を区別する定義を確認。第1・4・5回の出発点として採用。金融固有のリスク中立測度は本講義に導入しない。
- R. Durrett, Essentials of Stochastic Processes, 3rd ed. (2016), Appendix A §§A.1–A.1.1 pp.252–255：余事象・包除、条件付けによる再正規化、乗法公式、全確率・Bayes、対独立と相互独立の差。第1–4回。§2.1 pp.95–96：指数密度の微積分による平均・二次モーメント、無記憶性。§2.2 pp.100–101 Theorems 2.3–2.4：Poisson階乗モーメントと和の分布を確認し、第9–12回に採用。
- R. Durrett, Probability: Theory and Examples, Version 5, January 11, 2019, §1.6.1 pp.29–30：指示関数による非負量の確率評価、Jensen、Chebyshev。§2.2.1 pp.56–58 Theorems 2.2.1, 2.2.3：共分散展開から弱大数法則。§3.1 pp.113–115：公平コイン和の局所漸近とRiemann和による正規近似。文献が引用するStirling公式は本講義で補足証明し、局所漸近のコンパクト区間上の一様性を補う。測度論的設定は原稿に持ち込まない。
- 書籍PDF原本・非公開共有リンクは公開リポジトリに保存しない。

## Mathlib固定版
Lean leanprover/lean4:v4.36.0、Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842（ODE1と同版）。lean-toolchain実ファイルを取得して確認。下記は取得した実ソースの宣言・証明を確認した箇所であり、正式な全知識ID対応ではない。
|主張|ソース（Mathlib/ 以下）・固定blob・行|論証と採用方針|
|---|---|---|
|質量関数、正規化、点質量上界|Probability/ProbabilityMassFunction/Basic.lean 966a04558540278f9fe3c689f50c16d06e18bb9b L45–46,63–64,120–124,153–161,171–185,202–203|PMFは非負拡大実数の総和1。coe_le_one は単項を全和で抑える。講義はShreve型の非負実数の有限・可算和とする。確率0の事象は空とは限らない。|
|有限分布・像の分布|Probability/ProbabilityMassFunction/Constructions.lean 93e356593925f8b8888613b756c4bc404307935d L44–57,163–170,203–209|ofFintype, map_apply：有限和の正規化・繊維ごとの質量の和。像分布を写像と区別する。|
|期待値の有限和|Probability/ProbabilityMassFunction/Integrals.lean 4125b79eacc70091a4a2cf3f7a6c22a155449cd1 L33–56|integral_eq_tsum, integral_eq_sum：点質量と積分の対応。講義では和を定義として用いる。|
|条件付け・全確率|Probability/ConditionalProbability.lean aa33b3265e24ec70364a63d8c58b0a1badad9a9d L75–76,214–222,256–269|制限を質量の逆数で規格化。cond_mul_eq_inter, cond_add_cond_compl_eq。原稿ではP(A)>0に限定し、零確率条件を定義しない。|
|分散・Chebyshev|Probability/Moments/Variance.lean f1b286e7cbc0fcac4d73e59240718fdbb6c8cea4 L157–159,226–228,263–270,287–297,398–405|covariance展開、平方偏差の積分評価。Durrettの有限和による証明へ再構成。|
|二項分布|Probability/Distributions/Binomial.lean 7da0241bd967d87e37e4702c38e4d442f409007e L56,99–105,133–148,163–169,185–190|有限集合上のBernoulliモデルを濃度に写す。点質量の公式、積分の有限和、平均計算。講義は組合せによる直接証明。|
|幾何分布|Probability/Distributions/Geometric.lean 378251f262927978621386393b63281fe0dcbda7 L52–56,65–69,110–114,126–139|0始まりの失敗回数、p>0で扱う。Mathlibのp=0における便宜的なdirac 0は採用しない。|
|指数分布|Probability/Distributions/Exponential.lean 09db690efd12a124841bd8ad8e7d5ab3b24d1178 L39–55,77–85,94–105|gammaPDFRealの特殊化。講義はDurrettに沿い広義Riemann積分で正規化・平均を直接示す。|
|分布関数|Probability/CDF.lean 76d557e403c9ab81e4095f319d330304deabf8b1 L56–83|単調性、上下限、両端極限、半直線の確率。離散和と密度の範囲で証明する。|
|強大数法則の範囲確認|Probability/StrongLaw.lean 9634e5954fb83dda8de2c997f54edfd2f85a3766 L378–386,598–606|強法則はBorel–Cantelli等を使いPRO2の範囲。PRO1の弱法則はDurrettの分散評価から証明する。|

## 開発段階
初回開発コード PRO1-development.lean はPMF、有限和、写像、条件付けの代数、分散の有限重み付き計算、CDFの基礎を先行整備する。対応する宣言を全て形式化したものではない。コードを保存し自動診断を設定する。ローカルにlean/lakeが存在しないため、GitHub Actionsで診断する。実行成功・公理監査は未確認であり、正式なLean提出・知識台帳確定・PDF作成は未完了。今後の重点は可算和の整理、独立積、Poisson・幾何・二項の具体計算、分散・不等式、連続分布の積分、弱法則・正規極限および全先行参照の実在照合。

## 初稿制作と診断001（2026-12-08）
- 初回診断 run 48063863576 / job 147468642171、exit 1。17監査中16件は許容公理のみ。law_apply は定理の型に Decidable (b = X a) がないため失敗し sorryAx が生じた。Mathlibの実際の map_apply と同様、open scoped Classical in を宣言の前に置いて修正した。再診断未確認。
- 提供3文献の実PDFからShreve §§2.1–2.3、Durrett Essentials Appendix A.1–A.3、§2.1、Durrett Probability: Theory and Examples §§1.1–1.2, 2.2.1, 3.1 の関連本文を再確認した。特に有限点質量→像分布→期待値、分散による弱大数法則、正規近似を採用。第15回では参考文献のStirlingを前提とせずWallis積分と中心質量比から一様な局所近似を独自に証明する。第14回のBernstein多項式はDurrett Example 2.2.4 を有限試行モデルに再構成。連続密度の扱いは有限特異点での広義Riemann積分まで拡張し、測度空間構成を主張しない。
- 既習事項は前回取得した台帳に基づく候補であり、現在の先行科目TeXと全参照の厳密な照合が残る。全15回の初稿は先行開発Leanおよび両資料の議論を用いたが、全160項目の形式的対応と独立査読は未完了。正式版ではない。

## 診断002および第2稿（2026-12-09）
- run 48090233393 / job 147561560577 の実ログを確認。固定開発コード blob 2e977ba573c47303a941429243b94ed102561e1e、exit 0、17宣言の公理依存は propext, Classical.choice, Quot.sound のみ。law_apply の修正を確認した。全項目の形式検証ではない。
- Google Drive提供の3冊の本文を再参照。Durrett Probability: Theory and Examples §§1.1–1.2, 1.6, 2.2.1（pp.56–58, Theorem 2.2.1, 2.2.3, Example 2.2.4）、2.2.3（切断）、3.1、Essentials §§2.1–2.2（pp.100–101, Theorems 2.3–2.4）、Appendix A、Shreve §2.3（Definition 2.3.1）を基礎に、有限和の論証を整理し応用例を増補。書式資料Analysis1.pdfの記述密度・定義と証明の配置も再確認。
- Mathlib固定版の実ソース再確認：Variance.lean blob f1b286e7cbc0fcac4d73e59240718fdbb6c8cea4 L226–228,263–270,398–405、Covariance.lean blob a31d1e0c9603e4ba579425f390b5e3e8b74623c2 L53–59,74–77,112–118、ConditionalProbability.lean L266–269、PMF/Constructions.lean L53–57。原稿は測度論的仮定を導入せず有限・可算和による証明を採用。新規の分散分解、切断、独自例題等の全形式化・意味照合は未完了。
