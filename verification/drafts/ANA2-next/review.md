# 解析学 II 基礎事項増補候補（2026-12-11）

## 範囲・原稿と台帳
- 最新 README 640b482f70742870ae11de3fe866b94e68f40601、AGENTS e4ade2bc44262010ccd97cb5b0c4a456ce3c7611 と横断点検記録、ANA2台帳・現行原稿、CAL2台帳の体積公式等を確認。基準 main.tex b29db00fea294b9a93ce4f2015db705eac755e6b、旧台帳 91fa8bd7a1479552daca143db3bf32f6c6095be2。旧225項目・全15章は同一blobを候補ディレクトリに置き、4回分の末尾に別ファイルを挿入。新規38項目（定義7、命題8、定理12、補題2、系2、例題2、問5）、計263項目。候補 main.tex 9b8a543215a8e9ff062a7e5dfa2155d4170dbbba、台帳 7047e41ef66c86734e3fabf875afd54c0e7bc283。保存commit a7eae9b62ccc5fe822852a74ab41ec50fcb00278、台帳commit 23f99ec811fa188fee59ac5e127ece5275b2fe13。新規定理・命題・補題・系は証明を付した。明示的な科目内番号参照3件を解決し前方参照なし。未監査の先行参照、説明による暗黙の依存等は残る。
- 第10回10.17–10.34：一様可積分性、有限・無限測度Vitali型収束、Radon測度、距離空間での閉集合近似、第二可算局所コンパクト距離空間での正則性、測度の台、コンパクト台切断、C_c稠密性、Lusin、局所可積分性。Radon測度はコンパクト有限・全Borel集合の内外正則性と定義し、距離空間を主対象とする。局所コンパクト性と関数の台を本文で再明示し未確定のTOP増補を仮定しない。複素関数の積分と優収束は旧8.1–8.4に存在するので重複させない。
- 第12回12.13–12.20：第二可算空間のBorel積、多次元Lebesgue測度、矩形の一意性、正則性、立方体外測度、Riemann積分との一致、Lipschitz写像の零集合保存。第13回13.14–13.19：完備積測度上のTonelli/Fubini、微分同相の変数変換、アフィン変換、Gauss積分、L1平行移動。第15回15.15–15.20：複素測度・全変動・RN表示・極分解・積分。全変動は有限符号付き測度のRN表示を用いるため第15回に配置。一般の非可逆写像に対する面積公式は今回扱わない。
- FA1、FOU、DIST、SOB、PRO2への基礎補完。後続科目の参照修正は未実施。第10回の配分が大きくなったため、最終版の講義配分は要検討。

## 資料照合
- Google Drive提供 V. I. Bogachev, Measure Theory, Springer, 2007 の実本文を確認（収録ファイルは両巻のテキストを含む）。Vol. I §2.2 定理2.2.10（Lusin）、§3.6 定理3.6.1（像測度）、§3.7 定理3.7.1 pp.194–195（変数変換）、§4.5 定義4.5.1–2、命題4.5.3、定理4.5.4 pp.267–268（一様可積分性とVitali）、Vol. II §7.1 定義7.1.1（Radon測度）。文献のRadonの定義と本稿の局所有限・内外正則性を要求する定義は区別。有限測度Vitaliは例外集合における積分の一様小ささと測度収束から直接証明。LusinはEgorovとコンパクト近似、変数変換は先行CAL2-T-14.1の体積公式と測度の一意性で証明し、Borel版から完備化へ拡張。参考書の文章の転載なし。
- Mathlib固定版 fc4f59e577feb1a4956671bc04ac18aaaf8cd842 の実ソース：
  - MeasureTheory/Function/UniformIntegrable.lean 6e05b0320d9e75aa4d0edddbb1a84e8a6f0e3354 L67–,452–,530–556（UnifIntegrable, UniformIntegrable, tendstoInMeasure_iff_tendsto_Lp_finite）。MathlibのUnifIntegrableは小測度集合での評価を用いる。本稿では有限測度上で尾部積分による定義との同値性を証明。
  - MeasureTheory/Measure/Regular.lean cd52e7522bda9ed3cc1da478f1fca1ad9bfa2863 L211–238（InnerRegularWRT、measure_eq_iSup）。Measure/Support.lean 168de187f782a74ee5070bf731e53f1b5449e89f L63–78,115–133,161–182（mem_support_iff_forall、isClosed_support、補集合零性）。本稿は第二可算性で零開集合の和を可算化。
  - MeasureTheory/Function/LocallyIntegrable.lean 50dba88a6af262d35bebe1c81dfb6df3b6772f8b L50–79（LocallyIntegrableOn）。MeasureTheory/Constructions/BorelSpace/Basic.lean c61726e01b73bd83fda61837e8b110cade48fa0a L406–,639–658（Prod.borelSpace）。後者は一方が第二可算のより一般の条件。本稿では双方第二可算として可算基底で証明。
  - MeasureTheory/Measure/Lebesgue/EqHaar.lean f000b412219f4ec3fc019e3138593a22b8d66a7c L113–120（addHaarMeasure_eq_volume_pi）。MeasureTheory/Function/Jacobian.lean d4d3a3fa06202404b74c37ee0ded0c61dbfb1799 L801–,898–,928–,1033–（像測度とJacobian積分の比較）。Haar測度や一般の微分可能写像を先行知識にせずCAL2の微分同相体積公式を使用。
  - MeasureTheory/Integral/Bochner/Basic.lean f5eb148eafc025f23af275ae0798e06756994fb8 L238–247,981–（integral_add、norm_integral_le_integral_norm）。MeasureTheory/VectorMeasure/Basic.lean 256f0ee38a6c7b3f4af7abd715a0d0ba4f740e2f L49–78（可算加法性と外延性）。複素測度の全変動・極分解の専用形式化は未照合。Lusin専用の試行パスは404、参考書・独立した数学的論証で補う。
- development.lean は3件の未実行の補助的宣言。Lean/lakeはローカルPATHに存在しない。新規全項目のLean対応・公理監査・独立査読は未完。旧正式台帳・公開PDFは変更しない。組版は候補専用Actionsで試行する。

## 2026-12-13 Borel集合・Borel測度の定義補完
- 定義1.6にBorel σ代数の元をBorel集合と呼ぶ旨，定義2.3の末尾に位相空間のBorel σ代数上の測度をBorel測度と呼ぶ旨を追加。既存263 ID・番号・定理・証明を維持。知識台帳の該当本文と全関連source blobを同期。原稿blob ded7cd15a9078d885235b005c7811cbccf04cce0 / a0e8492d0f5ab21a0e474e122deaa9bd20ce8c50。
- Google Drive提供 Bogachev, Measure Theory, Vol. I 定義1.2.10・1.3.6の本文を確認。Mathlib固定版 fc4f59e577feb1a4956671bc04ac18aaaf8cd842 の borel, BorelSpace（Constructions/BorelSpace/Basic.lean）および Measure（Measure/MeasureSpaceDef.lean）の定義を照合。Mathlibでは外測度として全ての集合に値を拡張するが可測集合上で可算加法的であり，本稿ではBorel σ代数上の測度を指す。局所有限性・正則性はBorel測度の定義には要求しない。
- 新規定理はない。Lean実行・独立査読・新PDFの検査は未完。既公開PDFおよび過去の検査記録は保持。候補専用Actionsの起動対象。

## 2026-12-13 修正済みPDFの公開

ユーザーの公開指示に基づき、定義1.6・2.3を補完した増補確認版を公開。正式完成版ではない。原稿20ファイル・共通TeX2ファイルのblobをビルド時点と現行で照合。取得した成果物の全37頁縮小目視、修正頁2・4を140dpiで確認、全フォント埋込、未解決参照・欠字・Overfull/Underfullなし。フォントサイズ代替警告あり。ローカル抽出PDFのSHA256とビルドログの値に不一致があったため、元の成果物ZIPのダイジェストおよび元ビルドログのPDFハッシュをGitHub Actions側で照合してステージした。ローカルのPDF単体とのバイト一致は未確認。全対象Lean検証・独立査読・意味依存監査は未完。

- 元ビルド: [run 49068307193](https://github.com/HaWkoods/tokuron/actions/runs/49068307193)、artifact 16657087189。
- ステージ: [run 49070225808](https://github.com/HaWkoods/tokuron/actions/runs/49070225808)。PDF blob `863f354878f1bcb2d419ff1c2a67bd7bf2d39842`、A4・37頁。旧公開版は固定コミット `5fc3b862c734ec1dfcf7f45df5cfa4c8430837d7` に保持。
