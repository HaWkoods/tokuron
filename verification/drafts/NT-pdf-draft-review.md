# 整数論Ⅰ 初稿確認記録（2026-12-10）

- README fadcc422613d9724913d10c6f15948e674b7da29、AGENTS e4ade2bc44262010ccd97cb5b0c4a456ce3c7611、CURRICULUM 27c3c8de6d422bb9d9f1b8ae41cd066d274a0439 を確認。RING 台帳 012b3f11dc464d098dc98ea8bd83ecb14e4f1a18、GRP 3ecb6bf46a1279ed57bc3489a6ffdfe20176ac80 を取得し関連する項目を確認。講義単位の参照候補を台帳に記録。全項目の意味監査は未完了。
- Google Drive の S. Lang, Undergraduate Algebra, 3rd ed. (2005), I §5 pp.14–15（合同式・中国剰余定理・二項係数の演習）、VIII §3 pp.315–316（有限乗法群の巡回性の証明、最大位数と根の個数）および大佐『解析的整数論に関するノート』（2019年9月17日）第2節 pp.2–5（乗法的関数、Euler関数の積公式とEulerの定理）を確認。Langの有限群の議論を指数を実現する元の構成に再編し、Eulerの定理は群論のLagrangeの定理から導く。初等整数論専用の教科書は今回の検索で特定できなかった。Gaussの補題・格子点計数による相互法則、合同式の持ち上げ、二平方和の表示数、連分数、局所大域等は本文内の独自論証で補った。全項目の資料照合は未完了。
- Mathlib固定版 fc4f59e577feb1a4956671bc04ac18aaaf8cd842 の NumberTheory/LegendreSymbol/QuadraticReciprocity.lean 4c295e625eeea187ed38e21bfc86dbe5015bb4c9 L60–84, L107–118（補充法則・相互法則）、NumberTheory/SumTwoSquares.lean 1ebda6b5beb0dadf637fd5cc363ac0ac569529d9 L36–39, L52–64, L147–158（素数の二平方和、積、合成数）、NumberTheory/Pell.lean 2be15df74fdc82f8478735e6f67b4e333c42aed9 L86–94, L324–335, L389–405（ノルム1と有理近似による存在）を確認。相互法則は有限体の指標による形式証明ではなく格子点の証明を採用し、二平方和はGauss整数のEuclid性から、Pell方程式は有理近似と有限剰余類の選択から証明した。先行診断コードは 5c849129ca82082448187cbb44f4dc2fdf21b821 に保存。lean/lake はローカルPATH・~/.elan/bin で見つからず、実行・公理監査未完了。
- 全15回、21→30頁（共通体裁不変）。全221項目、内訳 {'命題': 48, '定義': 14, '系': 17, '例題': 64, '定理': 43, '問': 30, '補題': 5}。演習30問。原始根分類、相互法則、二平方和、負のPell方程式の局所大域反例までを扱う。一般の二次形式の類群、算術級数定理、p進体の構成は範囲外。台帳の原文・行範囲・番号・ID重複を機械照合。独立数学査読・全対象形式検証は未完了。
- pLaTeX二回、dvipdfmx Harano Aji mapで生成。30頁 A4 595.28×841.89 pt、437003 bytes、PDF blob 325f5d3e6db4c0dcd912c235e50b27a0ddcd1e6b、main.tex blob 5e9ed0a3bc10f99640aeae62f9e1fb9f92adc0b7。全30頁75dpi縮小画像を目視確認。最終頁は余白あり。日本語を含む全フォント埋込、Overfull・未解決参照・欠落文字警告なし。フォントサイズ代替警告あり。共通体裁はGitHubと同一blob。サイト・README公開一覧は公開指示まで変更しない。正式完成版ではない。

- 最終固定PDFを再描画し、全30頁の75dpi画像が目視検査時と画素単位で一致することを確認。非公開の一時Drive中継から候補PDF・原稿・台帳をGitHubに転送し、元ファイルのblobを照合する。公開は行わない。

## 初稿確認版の先行公開（2026-12-10）
ユーザーの公開指示に基づき、検査済みの30頁候補PDF（437003 bytes、blob 325f5d3e6db4c0dcd912c235e50b27a0ddcd1e6b）を再組版・改変せず docs/pdf-revised/NT.pdf に配置する。初稿原稿16ファイル、共通組版2ファイル、候補PDF、機械照合済み台帳のblobを照合し、221知識IDの重複がないことを確認した。README・閲覧サイト・台帳の公開状態を同期する。候補PDFは保持し、正式版 docs/pdf/NT.pdf は作成しない。全対象の形式検証・意味照合・独立数学査読は未完了。Pagesの実配信は別途確認する。
