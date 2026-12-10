# 関数解析学 I 制作計画（2026-12-10）
学部3年次前期。先行科目 ANA2, ANA1, LIN2, TOP および SET（Zorn）。FA2 の一様有界性・開写像・閉グラフ・弱位相・コンパクト作用素・スペクトルは既知としない。
1 ノルム空間 2 Banach空間と級数 3 有界線形作用素 4 閉部分空間と商 5 Hölder・Minkowski 6 Lpの完備性と近似 7 内積空間 8 Hilbert射影 9 正規直交系 10 正規直交基底とFourier係数 11 双対空間とRiesz表現 12 Hahn–Banach実版 13 複素版と分離 14 作用素と随伴 15 逆作用素・Neumann級数と応用。
各回に証明・具体例・2問を配置、A4 30–60頁を目標。一般のLp双対同定、弱位相は後続科目へ。
参考文献: H. Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), §1.1 pp.1–3 の劣線形支配・Zornによる延長を本文確認。Ch.4,5 は追加照合中。
Mathlib 固定版 fc4f59e577feb1a4956671bc04ac18aaaf8cd842、Lean v4.36.0。HahnBanach.lean L43–50,66–79、Projection/Basic.lean L53–59、Projection/Minimal.lean L40以降,237–250、LpSpace/Complete.lean L272–293,370以降、InnerProductSpace/Dual.lean L136以降,175–180 の実際のソースを確認。先行開発コードは FA1-development.lean。PATHにplatex/dvipdfmxあり、lean/lakeなし、~/.elan/binも見つからず、未実行。後続の確認用原稿化を行う。全知識項目の対応表・独立査読未完了。
