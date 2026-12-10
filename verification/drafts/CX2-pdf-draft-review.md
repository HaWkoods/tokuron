# 複素解析学 II 初稿確認記録（2026-12-11）

## 規約・先行科目
- README 8f15b5e26c57c6557398f7f9bc2e1d1d3c240591、AGENTS e4ade2bc44262010ccd97cb5b0c4a456ce3c7611、CURRICULUM 27c3c8de6d422bb9d9f1b8ae41cd066d274a0439 を取得確認。CX1の台帳 2c693636c00f0e4f149163d3a5d05da67cd77549 を取得し，全20明示参照IDの実在・先行学期を確認した。ANA1の標準台帳欠落・全暗黙依存の意味監査は未完了。関数解析学IのPages配信48583729050は成功。CX2は未公開候補とする。
- 計画・先行開発コードはコミット 4775e8d73dbf0c9b2638f1b8d3575a44961f17e9、verification/drafts/CX2-plan.md、CX2-development.lean。Lean v4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。platex、dvipdfmx はPATHにあり，lean/lake・~/.elan/bin は見つからなかった。Schwarzの補題の部分的2宣言は未実行。全対象形式化・実行・公理監査・独立数学査読は未完了。既設PDFワークフローは既公開正式版を対象とするためローカル組版。
- CX1の二境界公式、局所原始関数・ホモトピー、巻き数、零点分解、Weierstrass収束定理、開写像・局所逆・対数と根の分枝を再利用。FA1・AT1など同学期科目は前提にしない。Montelは可算稠密集合と対角抽出、Cauchy評価で直接証明。全15回、158項目 {"定義":12,"命題":30,"定理":26,"系":19,"例題":38,"問":30,"補題":3}、各回演習2問。

## Google Drive・Mathlib照合
- J. B. Conway, Functions of One Complex Variable I, 2nd ed., Springer, 1978, Ch. V §1 pp107–108 Laurent展開（二境界積分・幾何級数）、§2 pp112–113 留数（教科書は巻き数による一般Cauchy定理を用いるが、本稿では主要部の広義一様収束とCX1のホモトピー版を利用）、§3 pp125–126 Rouché（教科書の強い不等式ではなく標準版をホモトピーで証明）、Ch. VI §§1–2 pp128–132 最大値・Schwarz（開写像・商の最大値）、Ch. VII §2 pp153–154 Montel（Arzelà–Ascoliを使わず直接対角抽出）、§4 pp160–163 Riemann写像（平方根で単射有界写像を作り、微分を最大化し未到達点を除去する論証）、Ch. IX §1 pp211–212 反射、§3 pp219–221 モノドロミー（接続の局所安定性）、Ch. X §1 pp252–255 調和・平均値、§2 pp256–259 Poisson核とDirichlet問題、Ch. XI §1 pp280–281 Jensen（本稿では円周上非零を仮定し因子除去と平均値で証明）を本文確認。原本は公開しない。Driveの別ファイル Complex Analysis は論文集であると確認し主要参考文献に採らない。
- Mathlib固定版実ソース: Mathlib/Analysis/Complex/RemovableSingularity.lean (58f06c94275dda5ac9278e44da24b787beb77f2f) L36–50,70以降（有界・小oによる除去）、AbsMax.lean (406611eb2da897d8eed6bab58d49a55589b17727) L111以降（Cauchy積分による最大値）、Schwarz.lean (6c26f567bc7fbbc0b17e81bce5eadde560721f98) L215–234,246–265（値・微分評価）、LocallyUniformLimit.lean (3c9d13b9b2599f443617d5550c915a5118f8fdeb) L46–66,91以降（微分の円積分評価と一様極限）、RiemannMapping.lean (9d2e948bf174b11561416e51648bb9ab062ed4d5) L50以降、119以降（単射有界写像の構成、最終定理は当該固定版のファイルでは未収録と明記）、Poisson.lean (1b012ce967be2c857dc1f534d7e4645f332919d7) L57–77,276以降（核の実部表示・正則関数への積分公式）。除去可能性はLaurent係数から導出し、最大値はCX1開写像を利用、Schwarzはスカラーの場合の商の評価、Riemann写像の残部はConwayに沿い極値法を証明。Poissonは一般の連続実境界データを対象とし、核の正値性・質量・集中と正則積分を証明する。全主張の個別資料対応表・形式的意味照合は未完了。
- 書式参考の Analysis1.pdf は表記・定義・証明・問の配置の参考のみ。原本は転載しない。

## 組版・照合
- 共通プリアンブル・レイアウトのblobは 862e56b39be02b6168faec09688a232c9bd5b9fe, b21c84b7a3940f22c1c9ff56be678cc26b07c7de と一致。pLaTeX複数回（目次安定まで）・dvipdfmx -f ptex-haranoaji.map により最終A4縦31頁、409591 bytes、PDF blob cb7cd22f1c25e0e33fd4b1e8d404ade5204f7588、SHA256 dac9c1315a4511af87f147c50263bb593e1939c8c94c907bdb738b44571f4813。初回31頁からJensen公式とLiouville型帰結の補完、参考文献のみの孤立頁を解消（目次下に参考文献を掲載）し31頁に整えた。各講義開始頁 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30、全158番号を抽出本文と照合、ID重複0、演習30件。全フォント埋込、最終ログにOverfull/Underfull・未解決参照・欠字警告なし。フォントサイズ代替警告あり。全31頁85dpi描画を5枚のコンタクトシートと最終頁で目視点検。一部講義末尾に余白・証明が頁をまたぐ箇所あり。独立数学査読とは区別する。
- 原稿16ファイル・知識台帳・候補PDFを保存。ユーザーの公開指示まで閲覧サイト・公開台帳は変更しない。正式完成版ではない。
