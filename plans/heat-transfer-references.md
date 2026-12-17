# 加熱の数理　特別講義の準備文献

2026年12月18日。参考文献を選ぶ段階の記録。科目番号・期数・開講順は未確定。通常カリキュラム、既習資格、公開サイトは変更しない。

## 到達目標と検討順序

物体の指定領域が所定の温度以上で連続した時間を過ごすという条件の下で、低温に保てる領域の測度を最大にする。初めは形の変わらない物体を考え、初期温度、観測期間、操作できる境界、熱源の温度や出力の上限を指定する。外層全体で共通の保持区間を課すモデルを最初の候補とする。各点で保持区間を選ぶ条件や累積時間の条件とは区別する。これは法令を数式に置き換えたものではない。

冷却中の余熱を考慮し、工程全体で各点が経験する最高温度をまず比較する。次に熱履歴から評価するタンパク質の未変性率、収縮、質量変化を扱う。外層を除いた残部の熱エネルギーを最小化する場合との違いも検討する。低温域の体積をそのまま生食可能な量と解釈しない。日本の生食用牛肉を例にするときは、下記 A–C とその後の改正を照合し、加熱以外の規格や管理条件も切り分ける。

各期15回・1冊の案。第Ⅰ期は熱力学と伝熱の基礎（01、04）、第Ⅱ期は非定常熱伝導（01、06）、第Ⅲ期は数値計算と測温（03、09、12）、第Ⅳ期は肉の物性と熱変性（02、08、10、11）、第Ⅴ期は加熱の最適制御（05、07、13、14）、第Ⅵ期は形状と低温域の体積（06、14、15）。形状を比較する際は、体積と許容形状の範囲を固定する。

## まず読む公開資料

- 01　Lienhard ほか [A Heat Transfer Textbook](https://ahtt.mit.edu/)、第6版、2024年。§§1.2–1.3、2.1、4.1–4.3、5.2–5.6、5.8。熱収支、平板、半無限体、多次元への拡張。
- 02　石渡奈緒美 ほか [真空調理法に基づく畜肉加熱処理時のタンパク質変性分布および微生物挙動の予測](https://www.jstage.jst.go.jp/article/jsfe/14/1/14_19/_article/-char/ja/)、2013年。§3.2 と §4.2.1、図2・3、表1。冷却移行後の余熱、三次元伝熱と熱変性の比較。ローストビーフの実験。 DOI 10.11301/jsfe.14.19。
- 03　全国食肉事業協同組合連合会 [生食用牛肉加工マニュアル](https://ajmic.or.jp/book/2014/eisei_3.pdf)、2014年。冊子 pp. 42–44。外層の3点、中心・水温の時系列の一例。測温点間や測温時刻間の挙動をこの表だけから断定しない。
- 04　上田正仁 [熱力学講義ノート](https://cat.phys.s.u-tokyo.ac.jp/lecture/TD_20/Thermodynamics_0710.pdf)、2020年。第3章と §§4.1–4.3、4.6。温度、熱量、仕事、比熱。
- 05　Philip [Optimal Control of Partial Differential Equations](https://www.math.lmu.de/~philip/publications/lectureNotes/philipPeter_OptimalControlOfPDE.pdf)、2013年。§1.2, pp. 8–10。時間依存の境界制御と分布制御。評価関数の違いに注意。

## 図書館で入手する候補

- 06　Hahn ほか [Heat Conduction](https://onlinelibrary.wiley.com/doi/book/10.1002/9781118411285)、第3版、2012年。第6–8章（pp. 236–354）を優先。半無限体、Duhamel の定理、Green 関数。出版社の目次を確認。 DOI 10.1002/9781118411285。
- 07　Tröltzsch [Optimal Control of Partial Differential Equations: Theory, Methods and Applications](https://doi.org/10.1090/gsm/112)、2010年。第3・5章、§6.2。放物型方程式、随伴、状態制約。AMS の目次を確認。 DOI 10.1090/gsm/112。
- 08　Kondjoyan ほか [Combined heat transfer and kinetic models to predict cooking loss during heat treatment of beef meat](https://pubmed.ncbi.nlm.nih.gov/23747627/)、2013年。熱伝達率、収縮と加熱損失。書誌と抄録を確認。 DOI 10.1016/j.meatsci.2013.04.061。
- 09　Woodbury ほか [Inverse Heat Conduction: Ill-Posed Problems](https://onlinelibrary.wiley.com/doi/book/10.1002/9781119840220)、第2版、2023年。境界の熱流束を内部温度から復元するときの追加資料。出版社の紹介を確認。 DOI 10.1002/9781119840220。

## 各論の参考資料

- 10　柴田（石渡）奈緒美 [畜肉加熱調理過程における熱移動と反応に関する研究](https://www.jstage.jst.go.jp/article/jsfe/21/4/21_20580/_article/-char/ja/)、2020年。§§2.1–2.2。変性度と食感・重量変化。 DOI 10.11301/jsfe.20580。
- 11　ASHRAE [Thermal Properties of Foods](https://handbook.ashrae.org/Handbooks/R26/SI/R26_Ch19/R26_ch19_si.aspx)、2026年。第19章 表7、Beef, chuck と脚注 d。温度域・部位・肉汁の扱いを含めて参照。
- 12　Linge ほか [Diffusion Equations](https://link.springer.com/chapter/10.1007/978-3-319-55456-3_3)、2017年。第3章、pp. 207–322。差分法と誤差評価。 DOI 10.1007/978-3-319-55456-3_3。
- 13　Zorrilla ほか [Dynamic optimization of double-sided cooking of meat patties](https://ri.conicet.gov.ar/server/api/core/bitstreams/5c137757-fc0e-489d-8b0b-d319e1c16590/content)、2003年。加熱面温度を変える最適化の例。対象は冷凍パティであり、食材や条件は転用しない。 DOI 10.1016/S0260-8774(02)00342-4。
- 14　Barnard ほか [L¹ penalization of volumetric dose objectives in optimal control of PDEs](https://arxiv.org/abs/1607.01655)、2017年。領域の測度と超過量への罰則の相違。品質側の評価方法を考える比較資料。 DOI 10.1007/s10589-017-9897-6。
- 15　Gardner [The Brunn-Minkowski inequality](https://sites.stat.washington.edu/jaw/COURSES/520s/523/HO.523.20/Gardner.BullAMS.02.pdf)、2002年。§4 定理4.1。外層を一定厚だけ除いたときの幾何学的な体積上限を検討する。 DOI 10.1090/S0273-0979-02-00941-2。

## 対象と規格の確認

- A　厚生省 [食品、添加物等の規格基準](https://www.mhlw.go.jp/web/t_doc?dataId=78334000&dataType=0&pageNo=59)、1959年。第1 食品 D 各条「生食用食肉」。成分規格、加工・保存・調理基準。
- B　厚生労働省 [生食用食肉（牛肉）の規格基準設定に関するQ＆A](https://www.mhlw.go.jp/topics/syokuchu/dl/110928_01.pdf)。Q3、Q3-2、Q19。対象区分、形状・設備による条件の相違。後続の通知と併読。
- C　厚生労働省 [腸管出血性大腸菌による食中毒防止の徹底について](https://www.mhlw.go.jp/content/000991923.pdf)、2022年。9月16日付薬生食監発0916第1号、記1–3。表面加熱後に冷却した食品の扱いに留意。

## 照合した範囲と次の作業

- 規約の blob は README.md が ebe4b78be469c4543f87c182d5ede09e8456d8ed、AGENTS.md が 1e550c28ba8a43ff6b7f732dd2c7bec99e04787f。policy/production.md、policy/manuscript.md、policy/verification.md、CURRICULUM.md、OPERATIONS.md を参照。
- 既存の「偏微分方程式論Ⅰ」は registry/knowledge/PDE1.json（e3eb141fbdc42fda50f3f34ce1c95ec99b4467ce）の PDE1-P-7.1、PDE1-T-7.4、PDE1-T-9.3 を確認。第7回原稿の blob は baac891d506de44708b404ada5c3e29faffeaa03。熱流束と保存則を仮定した導出を活かす。熱伝達境界条件や材料の物性値は別途導入する。
- 提供文献から Stein・Shakarchi, Fourier Analysis, 第1章 §2.1, pp. 18–20 の小領域の熱収支と、Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, §10.1, pp. 325–327 の冒頭・定理10.1を確認。後者の斉次 Dirichlet 条件を熱伝達境界条件にそのまま適用しない。非公開ファイルや共有先は記録しない。
- Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842（lean-toolchain は Lean 4.36.0）で Analysis/Calculus/Deriv/MeanValue.lean の exists_hasDerivAt_eq_slope、Topology/Order/Compact.lean の IsCompact.exists_isMaxOn、MeasureTheory/OuterMeasure/Basic.lean の MeasureTheory.measure_mono の型・証明を確認。小領域からの極限、閉時間区間での最大値、包含による測度の比較の候補。熱方程式の解や制御問題全体の形式化は未実施。
- 今回は文献案内と書誌データを作成。講義原稿・講義用PDF・知識台帳・先行Lean・独立査読・公開は未着手。調査時の作業環境では dvipdfmx を確認し、platex、lean、lake は PATH 上に見つからなかった。講義原稿のビルド時は再確認する。既設の Build lecture PDFs は講義用。
- 次は第Ⅰ期の前提を確認し、エネルギー保存、熱容量、熱流束、Fourier の法則、熱伝達境界条件の扱いを決める。経験則と数学的帰結を分け、各回の例題・演習および検証対象を定める。
