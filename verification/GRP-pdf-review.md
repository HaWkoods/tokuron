# 群論（GRP） PDF公開検査記録

- 2026-12-07 JST。原稿、知識台帳、Leanコードは形式検証012の固定blobと一致。
- 原稿 `4d03664b0a2353e86e99dfd0d84c8af1e418d7ad`、知識台帳 `54438c15ede377ad83f4093e29489e79767e2cfd`、Lean `22d6f9e7d6d9f72a051b7d152cee47b05a29a47e`。
- GitHub Actions: [run 47676589221](https://github.com/HaWkoods/tokuron/actions/runs/47676589221) / job 146167695586 / artifact 15998809707。ビルド対象コミット `3e08e4bfff594e5862ee7c833cdee450678e4454`、候補PDF生成コミット `c92e1db4f1b9c1e7fda4c9381d3f5ddd3582514a`。
- pLaTeX 2回、dvipdfmx。最終ログの未解決参照検査を通過。A4・13ページ、197993 bytes。PDF blob `a87da2b678fba7bce9c92646f57beab10903f277`、SHA256 `5079eb0d8ce22de30ed7ac26ac83ca6383e8671c4603c95e61aae536b9d7068e`。
- Actions成果物を取得し、候補PDFのgit hash-objectがGitHubのblobと一致することを確認。
- pdffontsで全フォント埋め込みを確認（Harano Aji Mincho/Gothic含む）。pdftotextで日本語、96個の項目番号、文字化け置換文字・未解決参照記号なしを確認。
- 全13ページをpdftoppmでレンダリングし目視検査。数式、日本語、行列、目次、通しページ番号、ページ内の収まりを確認。独立図版なし。15講義のしおりと目次を確認。第15回の定理15.3の証明末尾1行が次頁に送られる等、自然な改ページによる分割は残るが、欠落・重なり・判読不能は認めなかった。原稿を変更せず現行体裁を維持。
- 原稿96ラベル、台帳96項目、重複なし、項目の行範囲とラベル一致、原稿内参照先の欠落なし、先行科目の参照先・開講学期整合を確認。
- 既設ワークフローを初回公開候補の作成に対応させ、公開済み6科目も既設手順に従って再ビルドされた。GRPは候補を検査してから同一blobをdocs/pdf/GRP.pdfに配置する。README、閲覧サイト、registry/index.jsonを同期。
- Leanによる数学的主張の検証と原稿の証明手順の逐語的な検証は区別する。未解答の問15件はLean対象外。
