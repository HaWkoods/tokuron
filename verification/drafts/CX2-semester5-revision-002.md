# CX2 横断精査後の第2稿増補記録（2026-12-13）
基点 main 06b482fc993e60b508b3241cca282bf6f8c841a9。第4,5,6,10,11,12回を増補し、系4.3を明確化・証明追加。既存158 ID維持、新例題6、新問6、全170項目（定義12、命題30、定理26、系19、例題44、問36、補題3）。図版は第4,5（2図）、6,12回の計5 TikZ図。番号付き主張は既存の後に追加し、番号を変えない。原稿固定 fabcf67fe580f4f3d7e38c2e8989d8edf6b0e1ec、台帳同期815e59a8ed239564a916641e3304725bc09ea853、索引7801bfd7bdf56fa24322bc554322c8fc516979fc。
## 内容
C-4.3 は有限個の孤立特異点・曲線の区分的C^1・特異点回避を明記し単連結性から零ホモトピーを適用。新項目 W-4.12/Q-4.13 向きと巻き数、W-5.11/Q-5.12 主値と弧の評価、W-6.10/Q-6.11 分枝と半平面、W-10.11/Q-10.12 単射性の極限とHurwitz、W-11.10/Q-11.11 共形半径と極値法、W-12.11/Q-12.12 平方根の芽と道・接続の存在。既習CX1と本稿既出の定理を利用し、同学期のFA1/AT1には依存させない。
## 資料と形式化
Google Drive の Conway, Functions of One Complex Variable I, 2nd ed., Ch.V §2 pp.112–113（留数定理と巻き数の仮定）、Ch.VII §2 pp.152–153（Hurwitz）、§4 pp.160–161（Riemann写像定理と正規化）、Ch.IX §2 p.215（道に沿う接続の一意性）本文を再取得。Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 の LocallyUniformLimit.lean (3c9d13b9b2599f443617d5550c915a5118f8fdeb) の cderiv の評価と TendstoLocallyUniformlyOn.differentiableOn / deriv の証明、RiemannMapping.lean (9d2e948bf174b11561416e51648bb9ab062ed4d5) の exists_injective_not_dense_image_deriv_ne_zero と exists_mapsTo_unitBall_injOn_deriv_ne_zero の証明を再読。CauchyIntegral.lean の概説も確認したが巻き数付き留数定理との直接対応は特定していない。新規例・演習は既出定理による自作であり、個別の全資料意味照合、独立査読、Leanコード・実行・公理監査は未完。lean/lake は現環境PATHにない。
## 組版
候補ブランチ限定・contents read のビルドを追加。初回 build commit 9161b57631bc9998bbc9740648917d884ef7a2a3、run 49063320851、job 150919775417、artifact 16654683043 成功。ZIP SHA256 b44cbac4d5302d46b5a3d5e3257beea89e152e77bbf32b58aae42f4c7761e180、PDF blob 538697586b935e57c7d5bd9249a0c065e48ba4ab（359294 bytes）を取得ZIPから直接再計算して一致。A4 32頁、しおり15、空頁0、ページ外文字ブロック0、全フォント埋込、Overfull/欠字/未解決参照の検査成功、全頁縮小概観を目視。2頁に参考文献の残り1行だけが置かれたため、参考文献を第15回末へ移動（0bd551890a5b98d230f33a925acc13df74ebcd49）、再ビルド run 49063610130 起動済み、台帳・索引同期済み。再ビルドの結果と全頁精査は未完。旧公開版は変更なし。

## 再組版検査完了
再ビルド 49063610130 成功、artifact 16654523837。ZIPのSHA256はActionsログと一致、PDF blob f5801fa71822223a924009a1f9ef66377440f24b（358935 bytes）をZIPから再計算し一致。A4縦31頁、しおり15、空頁0、ページ外テキストブロック0、未埋込フォント0、ビルド時Overfull・欠字・未解決参照の検査成功。全頁の縮小概観を目視。31頁に減少。第2頁から第1回が始まり、参考文献は31頁末。孤立頁解消。 全数式逐字査読・独立数学査読・形式検証・意味依存監査は未完。旧公開PDFは維持。
