# 定理名の表記改訂（2026-12-12）

規約 README 0edc182c61fdf118cb14a0985e2b7010fbb476d2、AGENTS cf5bf73ba9ae84a9ae9296a548f794f8b340bf6e に従い、既刊22科目と制作中COMMの名称を点検。22科目の台帳とANA1原稿15回を通覧し、以下を名称のみの改訂対象に選定。日本語で定着した定理名と内容を説明するだけの見出しは維持。原稿固定 69a5275179d7fbf0cdb4db8105876656c424b642。

| 知識ID | 旧名称 | 新名称 |
|---|---|---|
| CUR-T-14.1 | Gaussの驚異の定理 | Theorema Egregium |
| MAN2-T-5.7 | 流れ箱定理 | flow-box theorem |
| ODE2-T-15.3 | 正則点での流れの局所直線化 | flow-box theorem（Euclid空間） |
| ANA2-T-13.6 | 層別積分公式 | layer-cake representation |
| NT-L-5.1 | 奇素数における冪の付値 | lifting-the-exponent lemma（奇素数の場合） |
| NT-P-5.12 | 2進付値の差の冪公式 | lifting-the-exponent lemma（2進付値の場合） |

名称の用例：Gauss's Theorema Egregium (https://mathworld.wolfram.com/GausssTheoremaEgregium.html)、Lipschitz Flow-box Theorem (https://www.sciencedirect.com/science/article/pii/S0022247X07007743)、Layer Cake Representation Theorem (https://www.tandfonline.com/doi/full/10.1080/00029890.2025.2583888)、Lifting the Exponent Lemma (https://www.isa-afp.org/browser_info/current/AFP/Lifting_the_Exponent/outline.pdf)。既存の定理文と対応を確認し、命題・証明の数学内容は変えていない。旧名称と知識IDを保持。CUR講義名およびANA2・MAN2の参照表記も同期。

実際の組版 run 48865839894 success、artifact 16565531452。候補PDFを取得し全167頁の縮小外観を確認、フォント全埋込、最終ログに未定義参照・欠字・Overfull/Underfullなし。PDF抽出本文で名称確認（flowの合字はUnicode抽出でﬂ）。PDF blob照合済み。原稿と台帳参照blobの一致を確認。元の正式版と公開確認版は変更なし。全数式の再校正、既存の独立数学査読・Lean全項目検証は別工程であり、今回の名称変更のみから完了とは扱わない。

- CUR: 34頁、200項目、PDF ebbb51ccf3a3cd12c764eded438a3e98b7e78c15
- MAN2: 31頁、219項目、PDF 962e07e6c70b20fe69c0b0f27f385558d24ed39d
- ODE2: 34頁、188項目、PDF ad07b4436af0c46f380f8d0ddde093f527f46cf6
- ANA2: 37頁、263項目、PDF d7153229ce394eaf257cdd470ba114d8a49b5f83
- NT: 31頁、221項目、PDF 74f46d8b856fd450c6ee31f789d2974076f5ee04

COMMは別作業ブランチ draft/comm-001 で名称修正と台帳同期。mainの公開サイトには未反映。
