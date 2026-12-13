# PDE1 第2稿・部分増補記録
初稿 dbf98a4ec4bbb85308e3457d9f29692d1c210e34（20頁）を基準とする。第8回連続初期値・適切性、第9回後退熱方程式、第12回全直線非斉次波動、第14回Harnack・Liouvilleを追加。旧番号を維持。第9回の長いインライン式を独立行に変更。Drive Stein–Shakarchi Fourier Analysis Ch.5 §3.2 pp.156–157の本文を再取得。Fourier変換を避け、Fejér近似と最大値原理から熱方程式の存在を直接証明。固定Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 の UniformLimitsDeriv.lean hasFDerivAt_of_tendstoLocallyUniformlyOn のソースを再確認。個別PDE主定理の直接対応未確認。ローカル platex,dvipdfmx はPATHに存在、lean,lake はPATH上に見つからず。台帳同期、全形式化、独立査読、追加頁数、組版検査は未完。正式公開不可。旧PDFは固定コミットで維持。既設候補ビルドで新版を生成する。

## 第2段階（2026-12-13）
原稿 62b489dd8ce66d28357e964a651db6c237f81df3。前段階のActions run 49015635528、artifact 16634133619 を実際に取得、A4 22頁、PDF blob 267203cb955ab85b761fb1bc8e1a7a0346209938、ログ上Overfull・欠字・未解決参照なし。ローカルでplatex,dvipdfmxのPATH存在を実測、lean,lakeはPATHになく、git直接接続はDNSエラー。GitHub連携で続行。Drive Stein–Shakarchi Fourier Analysis 第4章§4 pp.119–120（周期熱核・級数表示）、第2章§5.2–5.4 pp.53–55（Fejér近似・Poisson積分）本文再取得。Mathlib固定版 AddCircle.lean の hasSum_sq_fourierCoeffOn, tsum_sq_fourierCoeffOn, hasSum_fourier_series_of_summable の定式化・証明を再確認。本文のRiemann積分による証明は既習制約に合わせ独自構成。第2回非線形輸送と特性交差、第6回Poincaréの不等式、第9回連続周期熱核・正値性・時間発展、第10回特性三角形エネルギー、第14回平均値性による調和性、第15回連続境界値と二次元熱方程式を増補。旧148 IDを維持し全169 ID（重複なし）、今回追加21。台帳の形式検証・意味依存監査・独立査読は未完。新版PDFビルドと目視検査、標準頁数の確認は次工程。正式公開不可。

旧第2稿（22頁）を pdftoppm で全頁レンダリングし縮小一覧を目視確認。外観・図版・頁割に明白な破綻なし、全フォント埋込。数式・日本語の詳細全頁査読とは区別する。新原稿のActions run 49045469452 は確認時点で実行中、artifact未生成。旧版の目視結果を新原稿に流用しない。

## 第3段階（2026-12-13）
原稿 56d0997f21070b966985d8f2481b7bc529d3d785。前段階のActions run 49045469452 成功、artifact 16646499401を取得し、pdfinfoでA4 26頁、ログ上Overfull・欠字・未解決参照なしを確認。Drive Stein–Shakarchi Fourier Analysis 第3章§1, §2.1 pp.80–82（Riemann–Lebesgue、Dirichlet核と局所収束）本文を確認。Mathlib固定版AddCircle.leanの hasSum_fourier_series_of_summable と has_pointwise_sum_fourier_series_of_summable のソース・証明を照合。第3回変数係数双曲型・放物型標準形（一般楕円型の局所標準化は未証明と明記）、第5回区分的C1級の点収束・C1周期関数の絶対一様収束、第9回連続Neumann初期値・平均値への指数収束・無限モード非斉次熱方程式とDuhamel原理、第15回無限モードPoisson方程式・Neumann適合条件と余弦展開を追加。Fejér核の分母が零となる全周期点での延長条件も訂正。旧169 IDを維持し全194 ID（重複なし）、追加25。論理接続: 第3回はODE初期値依存性・局所逆関数、第5回は第4回Bessel・既出核、第9回は第6回係数評価・Poincaréと第8回比較原理、第15回は同回二変数Fejér近似・最大値原理を使用。ODEのC2初期値依存性の先行原稿での明示確認は未完、全項目の形式検証・意味依存監査・独立査読は未完。ローカルPATHにplatex,dvipdfmxあり、lean,lakeなし。新版PDFの頁数・全頁検査未確認。正式公開不可。

## 第3段階・組版および依存確認
Actions run 49046430876 成功、artifact 16646929705を取得。PDF blob 8ef5be1ae5f5670e9aefb007a9ca0c8148326f81 と公開前候補パスのblob一致、全16原稿と台帳のsource_files blob一致。A4 31頁（表紙目次1頁・参考文献のみ1頁、本文29頁）、全フォント埋込、Overfull・欠字・未解決参照なし。全31頁をレンダリングし縮小一覧の外観・頁割・図版を確認。最終参考文献頁の余白が大きく、本文の全数式の逐語目視・数学査読は未完。旧第2段階26頁も縮小一覧を確認。
ODE2第6回「初期値に関する微分可能性」「解写像の三変数に関する微分」、第7回「二階変分」の実原稿および台帳を確認（ODE2-T-6.2, ODE2-C-6.10, ODE2-T-7.4）。第3回の特性座標のC2正則性は初期値方向の二階微分とODEから時間方向・混合微分を得るため、既習範囲に収まる。該当参照を台帳候補に追加。本文中の先行科目名明記、参考文献のCh.3追加、全意味依存監査、Lean全対象検証、独立査読は未完。現段階は未公開増補確認版。
