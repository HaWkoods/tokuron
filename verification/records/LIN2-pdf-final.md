# LIN2 最終PDF制作・品質検査記録（2026-12-05）

- 原稿: lectures/LIN2/main.tex、blob 9eadb97ee487cfa2a5af886cbd4936ec7a50e48e
- 知識台帳: registry/knowledge/LIN2.json、blob 95c21a6204f27490b350dbbfd6416879bc1fa563
- Lean: verification/LIN2.lean、blob 2618a6f4eb9efd362c1976742dc7fc39c6512ae9
- Lean実行検証: [LIN2-057-success.md](LIN2-057-success.md)（329件、公理監査成功、終了コード0）
- 上記3つのblobは変更なし。
- ビルドスクリプト改訂: 23165fd97c73f19070e8c2c1fab64c582fe7c01c。LIN2に限り日本語フォントを埋め込み、pdffontsがあれば埋め込み状態を検査する。他科目の組版設定は維持。
- [Actions build run 47531106075](https://github.com/HaWkoods/tokuron/actions/runs/47531106075): 全ステップ成功、artifact 15937840560。
- PDFコミット: a30f05b9a22c7c1731ebfc3bbaaeafdabab09607
- PDF blob: 83775f7184cc136c66cf1ade8fed5f74c5f70230
- PDF SHA256: 9282a9bf08ccd123e2db9e9de67d56ad132141aec9316c4c011ccf71af54774b
- 公開デプロイ: [Pages run 47531272338](https://github.com/HaWkoods/tokuron/actions/runs/47531272338) 成功、上記PDFコミットに対応。

## 検査

Actions成果物ZIPから旧版と新版を取得し、git hash-object によりそれぞれ公開PDFのblobと一致することを確認した。新版はA4、18ページ、247965 bytes。pdffontsで全19フォントの埋め込みを確認（原ノ味明朝・ゴシックを含む）。pdftotext -layout の出力は空白正規化後に旧版と完全一致。全15回の番号付き項目139件をPDFの見出しから抽出し、各回の連番、種別ごとの件数（定義24、命題17、定理33、系13、例2、例題20、問30）が台帳と一致することを確認した。2回目のTeX実行後に未解決参照がないことは既設Actionsの成功条件により確認した。

旧版・新版の全18ページをpdftoppmで画像化し、ページ一覧で数式・日本語・図版・目次・組版の大きな欠落やはみ出しがないことを確認した。証明・解答の一部のページまたぎ、参考文献ページの大きな余白は残るが、既存原稿のページ構成を維持するため変更しない。抽出テキストの一致は数学的内容の完全な再査読を意味しない。別証明の範囲はLIN2-057の記録に従う。

公開URLへの直接接続は実行環境から成功しなかったが、GitHub Actionsの成果物取得とPagesの成功記録、公開blobとの一致により公開を確認した。今後もこの取得経路をREADMEに従って利用する。
