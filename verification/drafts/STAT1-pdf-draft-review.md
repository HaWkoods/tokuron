# 数理統計学Ⅰ 初稿確認記録（2026-12-09）

- README cb839a56b45b02134e159e7613fc0e9b6b481b64、AGENTS e4ade2bc44262010ccd97cb5b0c4a456ce3c7611、CURRICULUM のSTAT1・STAT2欄を確認。2年次後期。PRO1台帳 a8f1071974076ce6ed9f61bfbbd8d9ed10394265 の和の分散・弱法則・密度・単調変換・正規モーメント・Chebyshev不等式・二項分布・Poisson加法性・公平試行のde Moivre–Laplaceの本文・証明を確認。CAL2台帳 313fab39c97affe810d594034351e7158f756ab6 の積分・変数変換等の名称を確認。LIN2参照および全先行参照の意味監査は未完了。
- Google DriveでStatistics、Statistical Inference、Probability、統計を検索。数理統計学専用の教科書は特定できなかった。R. Durrett, Probability: Theory and Examples, Version 5, 2019, Thm 1.2.6, 1.6.4, 2.2.1 と弱法則周辺を実本文で確認。測度論を使う原文の議論を有限和・広義Riemann積分の範囲に限定して再構成した。標本分布・推定・検定・回帰は独自論証で補完。全項目の資料照合は未完了。
- Mathlib固定版 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。Probability/Moments/Variance.lean blob f1b286e7cbc0fcac4d73e59240718fdbb6c8cea4 L207–242, L263–295, L398–406（分散のスカラー倍・平行移動・和、Chebyshev評価）および Probability/Distributions/Gaussian/Real.lean blob 895b69de924438713491cfc0cec81bf1c1b17608 L110–133（Gauss密度の規格化）、Probability/Moments/Basic.lean blob cb1afda7058ca378322e3c06319c71979479deb0 L107–110（中心モーメントと分散）を確認。先行開発3宣言を a99772492e2d6d759e440c5a91bca80d55c9fb06 に保存。ローカルPATHにlean/lakeがなく、実行・公理監査未完了。形式化未完了時の確認用原稿化の規約に従う。
- 全15回、22→27→29→30頁（共通体裁不変）、全185項目、内訳 {'定義': 24, '命題': 47, '例題': 56, '問': 30, '定理': 21, '系': 7}。演習30問。一般の中心極限定理、十分性、推定・検定の一般最適性理論、漸近統計はSTAT2へ委ねる。正規標本、二項・Poisson正確区間、尤度比判定、固定計画の正規線形回帰を扱う。Riemann積分可能な領域・統計量に限定しており、一般可測集合上の分布構成を主張しない。
- pLaTeX二回・dvipdfmx Harano Aji mapで生成。30頁 A4、453371 bytes、PDF blob e2c333930da3ecf7a14aead09c938b8babde763a、main.tex blob 0a7cc281759c96998a7dcd6c6483941704133b1c。全30頁の縮小目視検査、最後の例題追加後の29・30頁の再描画・目視、全フォント埋込、Overfull・欠落文字・未解決参照・コンパイルエラーなし。フォントサイズ代替警告あり。最終頁に余白あり。台帳の全文・行範囲・ID重複を機械照合。全対象形式検証・独立数学査読・意味照合は未完了。
- git ls-remote は Could not resolve host: github.com。非公開のDrive中継経由で原稿・台帳・候補PDFを同一コミットに保存し、候補PDFと各原稿のblobを照合する。公開サイトは別途指示まで変更しない。正式完成版ではない。

## 初稿確認版の先行公開（2026-12-10）
ユーザーの公開指示に基づき、検査済みの30頁候補PDF（453371 bytes、blob e2c333930da3ecf7a14aead09c938b8babde763a）を再組版・改変せず docs/pdf-revised/STAT1.pdf に配置する。初稿の原稿16ファイル、共通組版2ファイル、候補PDF、機械照合済み台帳のblobを照合し、185知識IDの重複がないことを確認した。README・閲覧サイト・台帳の公開状態を同期する。候補PDFは保持し、正式版 docs/pdf/STAT1.pdf は作成しない。全対象の形式検証・意味照合・独立数学査読は未完了。Pagesの実配信は別途確認する。
