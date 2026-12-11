# 可換環論 COMM 初稿計画（2026-12-12）
学部3年前期、全15回、A4 30–60頁目標。環論（増補263項目）と集合と論理を主前提とし、線形代数学・群論・位相空間論の既習知識を必要に応じて参照。GAL/CAT1など同学期は仮定しない。先行RINGの素イデアル・剰余環・根基・自由加群・完全列・可換代数・多変数多項式の再定義を避ける。
|回|主題|主要到達目標・例題|想定頁|
|---|---|---|---:|
|1|根基・局所環・素スペクトル|Jacobson根基、素イデアル回避、Zariski位相、Spec Z|3|
|2|加群のテンソル積|自由加群の商による構成、普遍性、巡回加群の計算|3|
|3|スカラー拡大と完全性|右完全性、平坦性の意味、商・代数のテンソル積|3|
|4|環の局所化|分数構成、普遍性、零因子、素イデアル対応|3|
|5|加群の局所化|完全性、局所判定、台、局所自由性の基礎|3|
|6|Noether加群とNoether環|昇鎖条件・有限生成、短完全列|3|
|7|中山の補題|行列式技巧、局所最小生成元、消滅|3|
|8|Hilbert基底定理|最高次係数、有限生成代数・有限表示|3|
|9|整従属|有限加群判定、整閉包、推移性|3|
|10|整拡大と素イデアル|lying over、going up、比較不能性|3|
|11|Krull次元|鎖・高さ、整拡大の次元、局所化|3|
|12|準素分解|準素、Noether環での存在、根基の一意性|3|
|13|Artin環|零次元Noether環、局所分解、長さ|3|
|14|離散付値環|1次元整閉Noether局所整域の特徴付け|3|
|15|有限生成代数と次元|Noether正規化、弱・強零点定理、応用|4|
資料：Atiyah–Macdonald, Introduction to Commutative Algebra (1969), Ch.1–9, Ch.5 exercises; Eisenbud, Commutative Algebra with a View Toward Algebraic Geometry (1995), §3.2, Ch.4, Ch.9, Ch.11, Ch.13。後続のAG1・ANT1・MODに接続。完備化・深さ・正則列・一般のgoing-down・主イデアル定理は本稿の必須到達目標に含めず、必要なら次稿で補う。
規約 README 7bc7f40352bc1accfc974bef0bd4da601e1c2d19 / AGENTS e4ade2bc44262010ccd97cb5b0c4a456ce3c7611。RING台帳4c7147ca86d79aaf29a7e0574e417af8e1a1044a、先行原稿のblobを取得照合。Lean v4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。platex/dvipdfmx はPATHに存在、lean/lakeはPATHにない。git直接接続は Could not resolve host: github.com。GitHub連携で保存する。