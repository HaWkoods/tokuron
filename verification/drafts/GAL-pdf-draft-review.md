# 体論・Galois理論 初稿確認記録（2026-12-10）

- README e3ddec19406df1f45e1bdb600ff4bebcda1066b8、AGENTS e4ade2bc44262010ccd97cb5b0c4a456ce3c7611、CURRICULUM 27c3c8de6d422bb9d9f1b8ae41cd066d274a0439 を確認。RING 台帳 012b3f11dc464d098dc98ea8bd83ecb14e4f1a18、GRP 3ecb6bf46a1279ed57bc3489a6ffdfe20176ac80、LIN2 1cc0df491ea50565347552a96b2ae86464794133、SET 5ccd6417d3a5d927a342465ed243558eba32f4d9 および LIN1・CAL1 の関連項目の名称・IDを確認。全先行参照の意味監査は未完了。
- Google Drive の S. Lang, Undergraduate Algebra, 3rd ed. (2005), VII §1 pp.258–259 (代数元・最小多項式)、§2 pp.267–270 (埋め込みの延長)、§3 pp.275–277 (分解体)、§4 pp.280–282 (固定体・Galois対応)、§5 pp.292–293 (判別式)、§6 pp.296–297 (円分・冪根)、VIII §3 p.315 (有限乗法群の巡回性) の本文・論証を確認。Lang の標数0に限定したGalois対応を一般標数に拡張し、固定体定理を連立一次方程式の最小台の論証で示す。円分多項式の既約性、トレース形式、Hilbert 90、Artin–Schreier、具体的な五次非可解性等は本文の既出結果に基づく独立論証。全項目の資料照合未完了。
- Mathlib固定版 fc4f59e577feb1a4956671bc04ac18aaaf8cd842 の FieldTheory/Minpoly/Basic.lean bfad5a5745df70d03fa4b087ce27e4d9bb48155d L215–229, L271–280（次数1判定、既約性）、FieldTheory/Galois/Basic.lean c226bf039e200b2e97152eab2861866cc1e42670 L95–117, L219–249, L282–292（自己同型数、固定体次数、包含反転、対応）、FieldTheory/SplittingField/IsSplittingField.lean 1414b350550f8ba2d233d9d0785bdea77efe012f L55–73, L159–180（分解体・中間体での分解）を確認。Mathlibの原始元による自己同型数の議論を、埋め込み数の乗法性から自然に構成し、固定体定理は直接証明した。先行開発コード3宣言は e109c962a850bce90b5f188b16121ac9edef6c1a に保存。ローカルPATHおよび ~/.elan/bin で lean/lake を確認できなかったため実行・公理監査未完了。確認版制作継続の規約を適用した。
- 全15回、22→30頁（共通体裁不変）。全211項目、内訳 {'定義': 16, '命題': 53, '定理': 37, '系': 14, '例題': 58, '問': 30, '補題': 3}。演習30問。無限Galois対応、一般の作図可能性の幾何学的同値性は扱わない。台帳の全原文・行範囲・番号・ID重複を機械照合。講義単位の先行参照候補は記録したが全項目の意味照合・独立数学査読・全対象のLean形式検証は未完了。
- pLaTeX二回、dvipdfmx Harano Aji mapで生成。30頁 A4 595.28×841.89 pt、426604 bytes、PDF blob 855dd9a759bf0fcea6d1f1435a60d20d1b5e6584、main.tex blob 0eafa5033c7747263585cdba188b2bce93820104。全30頁80dpi縮小目視、最後の増補後29・30頁を100dpiで再描画し目視確認。最終頁に余白あり。全フォント埋込、Overfull・未解決参照・欠落文字・コンパイルエラーなし。フォントサイズ代替警告あり。共通プリアンブル・レイアウトはGitHubと同一blob。
- 初稿確認用PDFを候補領域へ保存する。サイトおよびREADME公開一覧は別途公開指示まで変更しない。正式完成版ではない。

- 非公開の一時Drive中継を利用して固定版のTeX・台帳・PDFをGitHubへ転送。最終候補PDFを再描画し，初稿の目視検査画像と1–28頁80dpi・29–30頁100dpiの全画素が一致したことを確認。公開は行わない。

## 初稿確認版の先行公開（2026-12-10）
ユーザーの公開指示に基づき、検査済みの30頁候補PDF（426604 bytes、blob 855dd9a759bf0fcea6d1f1435a60d20d1b5e6584）を再組版・改変せず docs/pdf-revised/GAL.pdf に配置する。初稿原稿16ファイル、共通組版2ファイル、候補PDF、機械照合済み台帳のblobを照合し、211知識IDの重複がないことを確認した。README・閲覧サイト・台帳の公開状態を同期する。候補PDFは保持し、正式版 docs/pdf/GAL.pdf は作成しない。全対象の形式検証・意味照合・独立数学査読は未完了。Pagesの実配信は別途確認する。
