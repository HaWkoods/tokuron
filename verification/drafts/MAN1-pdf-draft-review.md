# 多様体論Ⅰ 初稿確認版（2026-12-09）

## 制作状態
全15回・A4 11pt・28頁のPDFをローカルで実生成し、チャットで原稿一式とともに提示。全198項目（定義23、命題48、定理24、系13、例8、例題52、問30）。30頁の標準下限に未達であり、正式完成版ではない。境界のない有限次元実多様体を対象とし、接束・微分形式は次科目へ委ねる。
講義順：位相多様体、可微分構造、多様体の構成と具体例、可微分写像、コンパクトな尽大列と局所有限被覆、1の分割、接空間（曲線）、接空間（導分）、写像の微分、逆写像定理、定階数定理、はめ込みと沈め込み、埋め込みと部分多様体、正則値定理と接空間、行列多様体と制約付き極値。Grassmann、Stiefel、直交群、定階数行列を扱う。

## 根拠・未完了
- README blob 81220cb4b116e145eba6584e9a8fc9bcbd1b5fd7、AGENTS blob e4ade2bc44262010ccd97cb5b0c4a456ce3c7611（再発防止改訂）。
- CAL2、LIN2、TOP、CUR の知識台帳を取得済み。個別参照の意味照合は未完了。
- Google Drive の Lee, Introduction to Smooth Manifolds, 2nd ed. (2013) の本文を取得し、Proposition 1.17、Theorem 2.23、Proposition 3.8、Theorem 4.12、Theorem 5.12 の該当論証を確認。章節全体と全項目の照合は未完了。
- Mathlib 固定コミット fc4f59e577feb1a4956671bc04ac18aaaf8cd842。ContMDiff/Basic.lean blob 4e630e451aa54fd22cdda936c3f62d515a38a9b8 の ContMDiff.comp 等、MFDeriv/Basic.lean blob b4f69de1be66ab4f0ab6a9f59d20a05af59a2b45 の HasMFDerivAt.comp 等、PartitionOfUnity.lean blob 4dfb4c36b1f708500accdb5c027675801492ff39 の SmoothBumpCovering.exists_isSubordinate 等の実ソースを確認。先行Leanコードの整備・実行・公理監査は未完了。Lean/lake はローカルPATH上にない。未検証を理由に原稿・確認用PDFの生成を停止しない新規約を適用した。
- 共通プリアンブル blob 862e56b39be02b6168faec09688a232c9bd5b9fe、共通レイアウト blob b21c84b7a3940f22c1c9ff56be678cc26b07c7de。pLaTeX二回・dvipdfmx Harano Aji mapでビルド成功。全フォント埋込、Overfull・未解決参照・欠落文字警告なし、フォントサイズ代替警告あり。全28頁を縮小画像で目視確認。最終頁の空白が多いので次稿で改善を検討。

## 成果物の所在
チャット添付 MAN1.pdf、MAN1-source.zip（15分割原稿、main.tex、共通依存、暫定知識台帳、制作記録）、MAN1_source.txt（統合TeX原稿）。
統合TeX blob c006e0150f4b47c941d690208899fc0acde2839b、SHA256 a06b0f83d1e8c304cf080365e4136babb065ba991cbb2d255eb8e172906bff8b。
ローカルでgit ls-remoteを実行したところ Could not resolve host: github.com。GitHub連携で本記録を保存するが、ローカルの原稿・PDFの直接転送は未完了。公開サイトは未更新。次の工程は原稿一式をGitHubへ固定・台帳同期、数学的増補、先行形式化と実行監査、独立査読、再組版。