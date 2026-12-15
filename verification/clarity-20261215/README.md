# 特論講義ノートの記号・量化・証明の改訂草稿

2026年12月15日。基準は [059a9e4c23](https://github.com/HaWkoods/tokuron/commit/059a9e4c238771622e74200d4089b3fe1633d767) の対応表で現行原稿に指定された通常29科目と特別講義1科目。基準版の公開PDFと旧登録版は維持している。改訂稿は組版・独立査読・形式検証の完了前である。

[改訂した300項目から本文を開く](changes.md)　／　[全5,989項目の点検表](items.tsv)

証明や解答で、最初に固定する対象、条件を満たすものを選べる根拠、選んだ値が何に依存するかを補った。300項目のうち245項目には個別に文や計算を書き加え、55項目では量化表現を補った。未改訂の5,689項目は今回の機械点検の対象であり、数学的な査読を終えたという判定はしていない。

## 重点箇所

- [ANA2-L-10.24](../../lectures/ANA2/preview/10-supplement.tex#L36-L48)　距離関数による閉集合の近似、補集合、可算和の順で証明を再構成した。可算和では外側に開集合の可算和を取り、内側には有限個の閉集合を用いる。三つの誤差を別々に見積もり、幾何級数の和まで示した。解析学Ⅱの第10回は全34項目を改訂した。
- [ANA2-T-10.3](../../lectures/ANA2/preview/10.tex#L5-L15) と [ANA2-T-10.21](../../lectures/ANA2/preview/10-supplement.tex#L22-L28)　例外零集合と部分和の添字を区別した。無限測度空間では初期項を含めた全関数に共通の有限測度集合を構成し、上限を取った後にも誤差が目標を下回るようにした。
- [ODE2-P-1.2](../../lectures/ODE2/01.tex#L4-L10)　外力差に定数上界を仮定した場合の積分評価を不等式に修正し、Lipschitz定数が零の場合も分けた。
- [STAT1-P-8.5](../../lectures/STAT1/08.tex#L12-L17) と [STAT1-P-15.10](../../lectures/STAT1/15.tex#L31-L34)　標本平均の変換で例外事象の確率を含めた評価を示した。予測区間ではどの誤差の線形結合が残差平方和と独立なのかを明示した。
- [RING-T-8.32](../../lectures/RING/preview/08-supplement.tex#L38-L39)　群論の有限 Abel 群の基本定理への参照を [GRP-C-13.5](../../lectures/GRP/preview/main.tex#L460-L461) に訂正し、各因子の生成元の組の位数が最小公倍数になる理由を記した。
- [PRO2-C-12.5](../../lectures/PRO2/12.tex#L55-L56)　標本平均の概収束から各項を添字で割った列の概収束を導き、独立性、同一分布性、尾確率の評価を順に使った。
- [SPECIAL-001-P-4.2](../../lectures/SPECIAL-001/lecture-04.tex#L3-L4)　双対写像の値域、逆写像、ノルムの式をそれぞれ指数の等式から導いた。

## 科目別の件数

各分類は項目ごとに集計し、同じ項目が複数の列に入ることがある。科目IDから該当項目の一覧へ移れる。

| 科目ID | 科目 | 登録 | 改訂 | 記号・参照 | 定義域・型・仮定 | 任意性・存在性 | 式変形・論証 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [CAL1](changes.md#course-cal1) | 微分積分学Ⅰ | 141 | 5 | 2 | 1 | 2 | 2 |
| [LIN1](changes.md#course-lin1) | 線形代数学Ⅰ | 155 | 6 | 0 | 1 | 3 | 5 |
| [SET](changes.md#course-set) | 集合と論理 | 150 | 7 | 0 | 1 | 7 | 1 |
| [CAL2](changes.md#course-cal2) | 微分積分学Ⅱ | 175 | 6 | 1 | 0 | 4 | 4 |
| [LIN2](changes.md#course-lin2) | 線形代数学Ⅱ | 179 | 13 | 1 | 3 | 9 | 3 |
| [TOP](changes.md#course-top) | 位相空間論 | 226 | 13 | 3 | 3 | 8 | 7 |
| [GRP](changes.md#course-grp) | 群論 | 135 | 5 | 2 | 1 | 2 | 1 |
| [CUR](changes.md#course-cur) | 曲線と曲面 | 200 | 7 | 0 | 4 | 4 | 3 |
| [ODE1](changes.md#course-ode1) | 常微分方程式論Ⅰ | 163 | 9 | 0 | 4 | 7 | 3 |
| [PRO1](changes.md#course-pro1) | 確率論Ⅰ | 236 | 13 | 2 | 1 | 10 | 5 |
| [RING](changes.md#course-ring) | 環論 | 263 | 7 | 1 | 1 | 3 | 5 |
| [ANA2](changes.md#course-ana2) | 解析学Ⅱ | 263 | 45 | 10 | 13 | 20 | 25 |
| [CX1](changes.md#course-cx1) | 複素解析学Ⅰ | 242 | 8 | 0 | 3 | 4 | 5 |
| [MAN1](changes.md#course-man1) | 多様体論Ⅰ | 211 | 13 | 0 | 7 | 4 | 9 |
| [ODE2](changes.md#course-ode2) | 常微分方程式論Ⅱ | 188 | 12 | 4 | 2 | 6 | 9 |
| [STAT1](changes.md#course-stat1) | 数理統計学Ⅰ | 185 | 6 | 2 | 3 | 5 | 6 |
| [GAL](changes.md#course-gal) | 体論・Galois理論 | 211 | 7 | 1 | 2 | 4 | 2 |
| [MAN2](changes.md#course-man2) | 多様体論Ⅱ | 219 | 6 | 2 | 2 | 1 | 4 |
| [NT](changes.md#course-nt) | 整数論Ⅰ | 221 | 5 | 3 | 0 | 2 | 2 |
| [FA1](changes.md#course-fa1) | 関数解析学Ⅰ | 202 | 10 | 1 | 2 | 9 | 4 |
| [CX2](changes.md#course-cx2) | 複素解析学Ⅱ | 170 | 5 | 1 | 0 | 4 | 4 |
| [AT1](changes.md#course-at1) | 代数的位相幾何学Ⅰ | 260 | 17 | 3 | 8 | 5 | 9 |
| [COMM](changes.md#course-comm) | 可換環論 | 281 | 11 | 2 | 6 | 4 | 9 |
| [CAT1](changes.md#course-cat1) | 圏論Ⅰ | 212 | 7 | 0 | 4 | 2 | 4 |
| [NUM](changes.md#course-num) | 数値解析学 | 175 | 7 | 3 | 2 | 0 | 7 |
| [PDE1](changes.md#course-pde1) | 偏微分方程式論Ⅰ | 194 | 13 | 3 | 2 | 5 | 11 |
| [PRO2](changes.md#course-pro2) | 確率論Ⅱ | 197 | 14 | 2 | 2 | 10 | 10 |
| [LOG](changes.md#course-log) | 数理論理学 | 215 | 5 | 0 | 0 | 4 | 2 |
| [SPECIAL-001](changes.md#course-special-001) | 非線型積分汎関数の表現論 | 161 | 12 | 0 | 1 | 6 | 8 |
| [ANA1](changes.md#course-ana1) | 解析学Ⅰ | 159 | 6 | 0 | 1 | 5 | 2 |
| 合計 | 30科目 | 5,989 | 300 | 49 | 80 | 159 | 171 |

## 点検方法と限界

1. 台帳の知識IDから原稿の行範囲を復元し、定義・主張・証明・解答を含む5,989項目で型や量化に関する文字列と省略を示す表現を検索した。証明・解答として認識した3,377件では短さや ε の出現箇所も調べた。原稿中の ε には許容誤差のほか、剰余類、単位元、双対数、回帰の誤差等があるため、出現だけでは誤りと判定していない。
2. 証明・解答の抽出範囲が55文字未満の100項目と、ε の初出付近で導入句を検出できなかった59項目は全て個別に改訂した。抽出範囲にはTeXの終端命令が含まれる場合がある。この二条件以外の候補にも未点検の箇所が残る。抽出条件に該当しない箇所にも欠落はあり得る。
3. 変更した164本のTeXと30科目の現行台帳を同期した。全ID・本文・証明等の対応と行範囲、ソースのGit blob、重複IDの有無、番号と既存のラベルを確認した。索引を再生成して再検査した。過去の検証記録869件は今回の合格件数に含めていない。
4. 現行TeXの明示的な参照751箇所のラベルを照合した。項目ごとの既習IDと明示参照は延べ1,092件で、うち旧登録版の微分積分学Ⅰ・線形代数学Ⅰに対する参照が137件、講義回への参照が50件ある。対象IDの存在、同一科目の先行順、学期情報のある他科目の先行学期、講義回ファイルの存在を確認した。本文中に暗黙に用いられる事実の完全な依存分析は未実施。
5. 改訂した300項目は数式部分を含む抜粋を pdfTeX の LaTeX 形式で試験処理した。和文を代替文字に置換し、見出し・改ページ指定を簡略化して図を除いた検査である。指定の pLaTeX がないため本来のPDF組版と全ページの目視確認は未実施。Lean の実行・公理依存監査、全項目の数学的照合、独立査読も未完了である。

## 数学的な照合の例

既存原稿の補足に当たって確認した箇所の一部を記す。原典と形式化の仮定は異なることがあり、以下は全科目での一対一対応を保証しない。

- 解析学Ⅱの正則性では Bogachev, *Measure Theory* I, 1.4.8 および II, 7.1.7 と Mathlib の MeasureTheory/Measure/Regular を参照した。閉集合による内側近似とコンパクト集合による内側近似を区別した。
- 線形代数学Ⅱの双対写像は Axler, *Linear Algebra Done Right*, 第4版 §3F と Mathlib の LinearAlgebra/Dual/Lemmas、関数解析の連続関数近似は Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, 定理4.12 と照合した。
- 確率の二次モーメントによる評価は Durrett, *Probability: Theory and Examples*, 定理1.6.4 と Mathlib の Probability/Moments/Variance を参照した。常微分方程式の誤差評価は Mathlib の Analysis/ODE/Gronwall の定数項の扱いも確認した。

Mathlib の参照版は [fc4f59e577](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib)。ここで確認したのはソースの記述である。
