# ODE1 — Mathlib先行試行・実装記録001（2026-12-08）

## 固定版と制作順序
- 制作規約 README.md blob 589f02c8da946dffc03b34d5e6f763e552411936、AGENTS.md blob a56f05957b7ae5c2ad74c9b36238260e906e14d3 を取得して確認。
- 講義内容はMathlib検索前に plans/ODE1.md に確定し、コミット 01bd980768692065c42ec6fe8ea6c174c18818cd に保存。全15回、A4 30–60頁（約40頁目標）、同学期ANA1・CUR・GRPは既習にしない。参照した提供参考資料と先行台帳は計画に記載。先行本文の版差・参照先実在の照合は未完了。
- Lean 4.36.0、Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。固定したソースの宣言本体を取得して確認。開発コード verification/drafts/ODE1-development.lean。正式提出・公開・PDF作成前の段階。

## 主要なMathlib対応と実際の証明
以下の行番号は上記固定版のソース。対応は計画段階で、原稿の正式な知識IDとは区別する。

|回・主張|Mathlibファイルと宣言・証明の核|ODE1開発宣言・補完|
|---|---|---|
|1 積分形・微分形|Analysis/ODE/PicardLindelof.lean blob 7008112a2647d5106878a5e61368e47094068ad5 L105–111, L484–515: ODE.picard, ODE.hasDerivWithinAt_picard_Icc, ODE.picard_eq_of_hasDerivAt。FTCと連続な合成。MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean L656–665,1148–1151: Continuous.integral_hasStrictDerivAt, intervalIntegral.integral_eq_sub_of_hasDerivAt|SolvesOn, InitialSolution, solution_eq_integral, primitive_solves, integral_solution_converse。コンパクト区間上の微分形と積分形を対応|
|2 変数分離|HasDerivAt.comp, HasDerivAt.sub, 導関数の一意性。連鎖律から合成した原始関数の導関数が零|separation_identity, separation_converse（点ごと、区間上の定数性・局所逆・平衡解の扱いを追加予定）|
|3 積分因子|Analysis/SpecialFunctions/ExpDeriv.lean: Real.hasDerivAt_exp, HasDerivAt.exp。Analysis/Calculus/Deriv/Mul.lean: HasDerivAt.mul, const_mul。FTCの適用|integrating_factor, scalar_linear_formula（全実軸連続係数で存在、一般区間・一意性との接続が残る）|
|5 重ね合わせ|微分の加法性・斉次性と線形写像の加法性・斉次性|scalar_linear_superposition, homogeneous_add, homogeneous_smul, affine_difference, affine_add_homogeneous|
|8 積分ノルム評価|MeasureTheory/Integral/IntervalIntegral/Basic.lean: intervalIntegral.norm_integral_le_of_norm_le_const（測度論によるより一般の証明、講義では成分Riemann積分から示す）|integral_norm_bound。関数空間完備性・直接縮小写像の評価は追加予定|
|9 局所存在|Analysis/ODE/PicardLindelof.lean L79–91, L303–310, L379–397, L643–730: IsPicardLindelof、ODE.FunSpace.isFixedPt_next_iff、exists_contractingWith_iterate_next、exists_isFixedPt_next、exists_shrink_radius。Picard作用素の反復が階乗分母の評価を持ち、ある反復が縮小写像になる。Analysis/ODE/ExistUnique.lean blob 73c487c0a678e9d2b4d24bbbf3c960c94fedcff0 L57–77,145–167: 存在・C¹自律系。閉区間の解を内点で通常微分に戻す|picard_rectangle, picard_local_autonomous, RectangleData, rectangle_local_exists, rectangleData_of_continuousOn。実際の領域への写像・初期値・局所時間を明示。矩形仮定を開領域上の局所Lipschitz条件へ結ぶ。講義では小区間を選ぶ直接縮小写像の証明を使う|
|9 一意性|ExistUnique.lean L252–352: ODE_solution_unique_of_mem_Ioo, ODE_solution_unique_of_eventually 等。Gronwallの差の評価。Topology/Connected/Basic.lean: IsPreconnected.subset_of_closure_inter_subset、Topology/Separation/Hausdorff.lean: Set.EqOn.of_subset_closure|unique_on_open_interval, unique_local, coincidence_global, unique_on_domain。局所一致集合の開閉性を使い共通区間へ拡張|
|11 Grönwall|Analysis/ODE/Gronwall.lean blob b4ce88451da5077e44fb922ca3ca4eae779d126f L112–153,208–239: 微分形・近似解の比較。Analysis/Calculus/Deriv/MeanValue.lean: antitoneOn_of_hasDerivWithinAt_nonpos|gronwall_norm は既存の一般不等式の特殊化。gronwall_integral は変係数積分形を積分因子から独自に構成（連続な全実軸関数、区間への局所化が残る）|
|12 全区間の線形系|PicardLindelof・ExistUnique の定理を適用。CUR開発版 d5734c74f455791b88727929d8e110fb62c0e63b で実行検証済みの一般線形系の証明から独立な10宣言を再利用。曲線や曲面の知識には依存しない|LinearSolutionOn, linear_short_interval, linear_glue_intervals, linear_interval_pow_bound, compact_linear_exists, open_linear_unique, linearSolutionOn_mono, linear_compact_unique, interval_compact_nhds, interval_linear_exists_unique。非斉次系は拡大空間E×Rの斉次系（affineLift, affineLift_continuous, AffineSolutionOn, affine_solution_lift, interval_affine_exists_unique）。初期値評価の線形同型と次元は未完成|

## コミット・診断
- 020c85f5e31882c4cf175c953c023bbdf49779a6: 18宣言、基本積分形・変数分離・積分因子・局所存在一意性・Gronwall。
- e6b2f6420de7e0910ea777fc22bb97782dc97fab: 固定環境の自動診断 workflow を追加。mainの開発Lean変更で起動。
- 9a6625ab49143fb16635195c167ceea747b807df: 一般斉次線形系10宣言を追加。run 48033654783/job 147364779883 完了、28監査中24許容公理のみ、4件のエラー（積分形逆向き、変数分離、矩形Picard、積分Grönwall）。追加10宣言は全通過。
- 03feffebe54a87e0e9fce13d0b2819f2f9a60e89: アフィン系・重ね合わせ9宣言。run 48033888951/job 147365590211、37監査中29通過、8エラー（うち新規4件）。
- 8db9732a0f89610a579a87fc940469d65713bca3: 実際の領域内での局所存在2宣言。run 48034083382/job 147366251013、39監査中30通過、8エラー、9 sorryAx（局所存在はPicardのエラーに依存）。
- 4dbec345ae356da1c22bf492ab7f21765838f0b9: 最初の4エラー修正。run 48034306503。
- d1a3322d79214d73189aaf40fb800356726e87d4: アフィン系の連続性の代数・点ごとの加法と斉次性の修正。run 48034593939。
- f8593760cf01ba4696fe38cab7e9198dbf7362c5: コンパクト矩形上の局所評価・連結区間での一意性を追加。最新blob 71e36e6d95cbbd776b76af11b3edc2c70258ac5c、865行、42監査（重複0、直接のsorry/admit/axiom記載なし）。run 48034799743（確認時点で実行中）。未検証の追加もあるので正式検証完了とみなさない。
- ローカル環境に lean/lake は見つからず、pLaTeX/dvipdfmxは存在。Leanの診断はGitHub Actionsで実行。候補の全体が実行成功していないためユーザーへの途中版コマンド提出をしない。

## 残作業
第4・6・7・10・13–15回の主要定理、高階正規形との対応、区間上の変数分離・積分因子法、直接Picard縮小写像の仮定、最大解と延長・大域化、解空間の線形同型、Wronskian・Liouville・Jordan鎖・定数変化法など。主要定理・補題・定義を全15回で確定し、実行検証・公理監査を完了させる。次いで既習知識での自然な証明を作成し、TeX・知識台帳・PDF・全ページ検査に進む。現時点で原稿・PDFは未生成。試行の効率比較は全科目完成後に評価する。


## 追加診断・2026-12-08
- 診断5（48034306503）：39宣言中34件の公理監査通過、5エラー。
- 診断6（48034593939）：39宣言中38件通過、1エラー。非斉次線形系・矩形上の局所存在を含む追加部分も通過。
- 診断7（48034799743、job 147368720463）：42宣言中41件通過、1エラー（separation_identity における点ごとの関数差と微分の型変換）。新規3宣言も通過。
- 修正コミット dc8452bb5e6596f15b80f6901a27be5bba03d7a8：変数分離の証明における型変換を修正。再診断結果は未確認。
- この段階では全15回の定理の形式化・意味照合・TeX制作・PDF制作は未完了。実行診断に成功した個々の宣言を、科目全体の完成とみなさない。
