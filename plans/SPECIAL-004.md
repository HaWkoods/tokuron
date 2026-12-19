# 複素解析嫌いのための複素解析　SPECIAL-004

2026年12月20日。制作の起点は 45c28155aae9c34c879a4fdb7ff6d9f0804c4dc1。README、AGENTS、policy の production・manuscript・verification、OPERATIONS、開講順、原稿・台帳索引を確認。特別講義。通常の先修資格は変更しない。承認された方針 B を用い、C の視点は仮定を増やさず論証や見通しを改善する箇所で導入する。公表は別指示。

## 講義の設計

主問は穴あき円板で一周の積分と面積積分がそれぞれ何を検出するか。線形代数、実微積分、一般位相、測度論、Fourier 級数、基本群と被覆、微分形式、関数解析の基礎を活用する。標準講義 CX1 5.3, 6.4, 6.10, 9.10, 13.8 と CX2 1.7, 4.2, 4.9 は比較に限る。正則性の自動的な滑らかさ、積分公式、冪級数表示を先取りしない。Green、Stokes、発散定理、これらを用いた Poincaré の補題に依存して Cauchy の積分定理を導く経路は採らない。

|回|問いと論証の要点|例・演習の焦点|A4見込|
|---|---|---|---|
|1|複素構造を行列で記述。可換環と双線形積|共役、複素構造の選択|2–3|
|2|実全微分の二成分分解から正則性へ|偏微分のみの反例、積の微分|2–3|
|3|最大・最小伸長と符号付き行列式|楕円、共役、特異点|2–3|
|4|1形式、曲線に付随する複素測度、端点公式|一周、往復、長さと全変動|2–3|
|5|対称な一次近似の二次原始関数と三角形四分割|勾配と回転、微分の連続性|3–4|
|6|連続な道上の増分を貼り合わせ、格子で相殺|曲線の変形と穴|2–3|
|7|周期準同型、可換化、偏角の持ち上げ|交換子、巻き数|2–3|
|8|指数被覆とべき被覆の持ち上げ|切断、根と対数の区別|2–3|
|9|回転作用による射影と半径不変量|正負の周波数、境界の違い|2–3|
|10|二円で評価、Fourier 一意性から Laurent と Taylor|展開の使い分けと剰余|3–4|
|11|核による復元、係数評価、関数の一意性|Liouville、最大値、評価作用素|2–3|
|12|留数と周期、円環の一次 de Rham コホモロジー|多重周回、零点の個数|3–4|
|13|面積積分の閾値と分布微分による原点の寄与|単純極と二重極、対称な打切り|3–4|
|14|Morera とパラメータ積分、正規族と Bergman 空間|局所一様収束、再生核|3–4|
|15|共役調和関数の障害と円板の Dirichlet 問題|対数、Poisson 核、境界判定|3–4|

## 資料と範囲

- 提供資料で J. B. Conway, Functions of One Complex Variable I, 2nd ed., IV §§4–6,8（特に 5.10, 6.13–15, pp.100–102）, V §§1–2 を確認。三角形分割は一般の微分可能な1形式に拡張。円環の展開は書籍の二境界積分公式による順序を変更。E. M. Stein & R. Shakarchi, Fourier Analysis, II §2 Cor. 2.2 と §5.4 Lemma 5.5、R. Bott & L. Tu, Differential Forms in Algebraic Topology, I §1, pp.15–16 の商空間の定義を照合。Analysis1.pdf は冒頭の定義・問の組み方を参照。非公開リンク・原本は転記しない。
- A. Dawn, Laurent Series as Fourier Series, IV, 特に (IV.0.14)–(IV.0.23) の半径変更。D. Chakrabarti & A. Dawn, Power Series as Fourier Series, §1 の回転作用。G. Schumacher & S. Trapani, J. Math. Anal. Appl. 311 (2005) 218–230, Lemma 5.3 の可積分性条件。ここでは係数ごとの下界による直接証明を採用。
- 固定版 Lean v4.36.0 / mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。Analysis/Complex/RealDeriv 88–90、MeasureTheory/Integral/CurveIntegral/Basic 140–152、同 Poincare 54–68,219,302–318,378–385、Analysis/Complex/CauchyIntegral 204–235,284–320 および HasPrimitives 276–294。後三者では長方形やホモトピーの発散定理経由に注意。主張の比較に限定。
- Topology/Covering/FundamentalGroupCircle 49–68、MeasureTheory/Integral/CircleIntegral 433–443、Analysis/Fourier/AddCircle 296–308,492–504、Analysis/SpecialFunctions/PolarCoord 156–169、Analysis/Complex/Liouville 79–91、Analysis/Calculus/ParametricIntegral 222–233、Analysis/Complex/Harmonic/Analytic 35–47 と Poisson 92–103。Fourier 級数の復元は連続関数の係数一意性を用い、パラメータ積分では導関数の支配を仮定しない。
- 台帳の参照候補。CAL2 6.3,7.2,9.3、LIN2 10.1,10.3、TOP 13.12、ANA1 4.10,9.6,10.2,10.4,12.1–2,14.3–4、ANA2 8.4,10.7,13.1–2,13.15,15.15–19、GRP 6.4、MAN2 8.1,9.1、AT1 6.4,7.1–2,10.9,13.2、FA1 5.3,6.1,7.1。内積は第2変数を線形とする。

## 先行作業

verification/drafts/SPECIAL-004/Core.lean に実線形写像の分解、対称性、二次式の剰余、細分の倍率、交換子、Fourier 復元等の先行草稿を保存。全主張の形式化は未完了。ローカルでは dvipdfmx と Poppler はあるが platex、lean、lake が PATH になく、別配置の実行環境も確認できていない。未実行。既設の Actions を用いる。各回の照合と原稿・台帳・確認用ビルドへ進む。正式版・公開版の扱いはしない。

## 初稿

先行草稿は e7e67eca03ce40428a11d373f421ac9be8fd1f7c、原稿初回は ad3730907f1db6c9122f333a96570e0f7a44cb18。main.tex と各回のファイル 15 本、巻末資料を作成。原稿と台帳は 117 項目（定義16、命題12、例7、定理29、問30、系12、補題5、例題6）。全問に解答を付した。番号なしの導入・図・説明を別に記録。番号付き直接参照107件の実在・先行・分類を機械照合。既存の全科目を取り込まず、SPECIAL-004 に限った作業コピーで scripts/update-indexes.py と --check を実行し、対象行を合成。共通4索引の他科目のデータ不変を検査した。形式検証、依存の意味と局所量化の全件監査、独立査読は未完了。

第12回は一般の de Rham の定理を前提とせず一次の商を計算。第13回は C. McMullen, Advanced Complex Analysis, Math 213a, §1, p.12 の分布微分の規格化を照合し、円環で一次元の部分積分と極座標を使用。ここで得た分布恒等式を前半に逆用しない。第14回に面積からの内部評価と単位円板の再生核を追加。第15回は Fourier 係数により導入の問いを解決する。
