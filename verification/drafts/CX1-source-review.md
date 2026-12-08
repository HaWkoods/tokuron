# 複素解析学Ⅰ 参考資料と形式化基礎001（2026-12-09）

## Google Drive本文
検索して次の2資料を取得、pdftotext -layoutで実本文を確認した。原本・非公開共有リンクはリポジトリに格納しない。
- John B. Conway, Functions of One Complex Variable I, 2nd ed., GTM 11, Springer, 1978（第7訂正刷）。Ch. IV §2 Proposition 2.15 p.73 および演習2,3 p.74（原始関数・Cauchy型積分）、§3 Definitions 3.1–3.2, Proposition 3.3, Theorems 3.4–3.5 pp.76–77（零点・Liouville・代数学の基本定理）、§5 Theorem 5.10 p.86（Moreraの原始関数構成）、§6 Definitions 6.1,6.3,6.5, Proposition 6.4 pp.88–89（連続ホモトピーと星形領域）、§8 Goursat's Theorem pp.100–101（三角形の4分割、入れ子、微分近似）を実本文から確認。Goursatの議論を先に置くことで、初等微分→積分公式→解析性→Moreraの非循環な順序に変更する。Ch. IV §§1–8、Ch. IIIの初等関数、Ch. VIIの広義一様収束を今後の精読範囲とする。第15回は零点因数分解・分枝・既習実逆関数定理を接続し、Conway §7の巻き数による開写像の証明とは異なる。
- J. Hersch and A. Huber (eds.), Complex Analysis: Articles dedicated to Albert Pfluger on the occasion of his 80th birthday, Birkhäuser, 1988。取得した資料の表紙・書誌・序を確認した結果、学部基礎教科書ではなく研究論文集であるためⅠの主要数学的根拠に採用しない。未読の論文を参照済みとしない。
- 書式参考 Analysis1.pdf の第1頁を描画して定義・問・定理の配置を確認。公開文献には書式のみの利用として掲載しない。

## 固定Mathlib
Lean leanprover/lean4:v4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。
|主題|実ソース・blob・行|本文への反映|
|---|---|---|
|Cauchy定理・公式|Mathlib/Analysis/Complex/CauchyIntegral.lean 744f5b83b0cc14903679db6666df1e3e9d9d631a L284–318,333–369,448–482,552–603|円周・長方形定理と一点例外を含む版。Mathlibの証明は一般発散定理・Lebesgue積分を使うため、本文ではConwayの三角形GoursatとRiemann積分で別証明。|
|Cauchy核と解析性|同 L680–729,770–786|閉円板からの解析性、Cauchy係数の表示。本文は幾何級数とML評価で証明し、形式多重線形写像を用いない。|
|高階微分公式|同 L1015–1060|iteratedDerivの公式。本文ではTaylor係数と中心移動から導く。|
|Cauchy評価・Liouville|Mathlib/Analysis/Complex/Liouville.lean c8428d9b1621d11c4b851fec2e4cb928b779c928 L45–68,79–110,117–132|円周の評価を半径で割り、導関数0から定数。Conway IV §3と一致。|
|代数学の基本定理|Mathlib/Analysis/Complex/Polynomial/Basic.lean da59eb616eebae98107a02ab0aa7ec7b7ba16a91 L36–48|1/pが無限遠で0に近づくこととLiouville。本文では有限冪和で扱う。|
|一致の定理|Mathlib/Analysis/Analytic/IsolatedZeros.lean 38dfe2d89492b0564d7c8d8a87956c650e084dae L234–260|連結性と集積点を仮定。本文はTaylor展開を使う。|
|広義一様極限|Mathlib/Analysis/Complex/LocallyUniformLimit.lean 3c9d13b9b2599f443617d5550c915a5118f8fdeb L46以降,114–161|閉近傍での一様なCauchy導関数評価。本文は円周積分公式とMoreraを利用。|
|例外点の連続延長|Mathlib/Analysis/Complex/RemovableSingularity.lean 58f06c94275dda5ac9278e44da24b787beb77f2f L36–65|連続延長の正則性は本文の一点例外Goursat＋Moreraと対応する。一般の可除特異点の分類はⅡ。|
|複素指数・対数|Mathlib/Analysis/SpecialFunctions/Complex/Log.lean ce2485bbf60feca82efb66fc98ae658dfcc1e2e0 L41–45|主値logのexp_log。本文は大域連続分枝の存在条件を原始関数で説明し、主値logを全平面で正則としない。|

先行形式化は主要な既存定理の特殊化。一般の曲線積分・Goursatの三角形証明・ホモトピー不変性・巻き数整数性・分枝の存在・局所構造の全対象は未形式化。形式的証明と本文証明の相違を明示する。実行・公理監査は診断結果を取得して記録する。

## 初稿化・追調査（2026-12-09）
Conway Ch. IV §2 pp.68–74（積分記号下の微分、Taylor展開とCauchy評価）、§5 pp.86–87（Morera）、§6 pp.87–89（中間曲線をrectifiableとしないホモトピー）、§8 pp.100–101（三角形の4分割）、Ch. VII §2 pp.151–152（広義一様極限・導関数の収束）を実本文から再確認。Conwayと異なりGoursat→円周公式→解析性→Moreraの順で非循環化。円周積分は人間向けにRiemann積分で定義し、MathlibのLebesgue型積分との形式的な同値性は未照合。局所標準形から開写像定理を導き、後続の留数・偏角原理・最大値原理を前提としない。CAL2現行本文L287–295と台帳に実在するCAL2-T-9.3を照合し、逆関数定理の参照を第9回に訂正。先行Lean診断001の実行成功を確認、台帳の11知識項目に13宣言の関連範囲を部分対応として記録した。追加例・全対象の形式化、全先行参照の個別意味照合、独立数学査読は未完了。

## 第2稿の資料照合（2026-12-09）
Google DriveのConway本文を再確認：Ch. IV §3 pp.79–80（増大度・一致定理の演習）、§5 Theorem 5.6（複数の閉曲線のCauchy積分公式）、§6 pp.91–92（ホモトピー格子分割）、§8 pp.100–101（Goursat）、Ch. V §1 pp.107–108（環状領域内外の円周積分差）、Ch. VII §2 pp.151–152（広義一様収束と導関数、完全性）。本文では一般ホモロジー版を前提とせず環状領域の差商とホモトピーによる二境界公式に特殊化した。連続な道への局所原始関数差による積分拡張、巻き数による一穴平面の閉曲線分類、二乗平均評価、パラメータ積分の無限区間版は既出定理から再構成。Mathlib固定版の Analysis/Complex/CauchyIntegral.lean blob 744f5b83b0cc14903679db6666df1e3e9d9d631a L563–579,669–675,1016–1021 と RemovableSingularity.lean blob 58f06c94275dda5ac9278e44da24b787beb77f2f L47–60 の実ソースを読み、閉円板連続・内部正則の公式と連続延長、核の微分を追加形式化した。Liouville.lean L47–68 の仮定に合わせ評価も弱い境界仮定に統一。一般曲線のRiemann型積分とMathlibの積分の同一視、全追加定理、独立数学査読は未完了。既習参照の明記ID21種類が既存台帳に実在することを確認。個々の使用箇所・すべての暗黙の依存の意味照合は別途必要。17宣言の再診断成功は CX1-verification-002.md。