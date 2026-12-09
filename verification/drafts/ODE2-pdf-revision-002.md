# 常微分方程式論Ⅱ 第2稿・改訂確認記録（2026-12-09）

- 基準版: 3e129795d5b0c4dcef5828b8b3f0d64b5f19c9be。初稿PDF c8d5c2769f23b763188c98bf0d7ae59c87d5a29b、台帳 46eb810279453d2442977cc28c88ef9cba96235d。現行 README 1d65eed7e8f348209bc0879cfac87c8edfe293fe、AGENTS e4ade2bc44262010ccd97cb5b0c4a456ce3c7611、既設Actionsの設定を再確認。旧稿のローカル原稿と台帳のblobを照合した。
- 初稿で精読したLee, Introduction to Smooth Manifolds (2nd ed.), Ch.9 Theorem 9.12, Appendix D Theorem D.6を引き継ぐ。Mathlib固定版 fc4f59e577feb1a4956671bc04ac18aaaf8cd842: Analysis/ODE/Gronwall.lean L134–139のnorm_le_gronwallBound_of_norm_deriv_right_leの証明（右微分・ノルムの右傾きから比較評価への移行）、Analysis/Normed/Algebra/Exponential.lean L339–353, L520–523（絶対収束・可換和の加法公式）を追加確認した。初稿の有限次元積分評価と行列級数の証明を保持し、移動管の適用仮定等を修正。新規の安定性・Floquet・随伴・軌道安定性等は本文内の既出結果を用いる独立した数学的論証。項目別の外部資料との意味照合・追加資料調査は未完了。
- ローカルPATHでplatex、dvipdfmxを確認、lean/lakeは見つからなかった。初稿の開発Lean3宣言は未実行のまま。中断防止規約により確認用PDFの改訂を継続した。追加主張の先行形式化・全対象のLean実行・公理監査・独立数学査読は未完了。先行科目の全参照箇所の意味監査も未完了。
- 修正：誤差評価の時刻ごとの状態領域、共通管の有限被覆の具体化、初期値a≤0の最大存在時間の例、パラメータ定義域のコンパクト管、指数連続性のt≥0、非可換系の例題名称、線形安定性と作用素ノルムの同値、実不変分解での座標・二次形式、勾配系でのHessian評価、極限集合の列による特徴付け、周期解の角度初期値の明示。
- 追加：初期値集合の一様依存性、固有ベクトルなしの指数計算、時間再尺度化と完全性の反例、解写像の三変数微分、積分型観測量の随伴、実2P周期Floquet分解、吸引域上の一様収束、一様L²評価と一様指数安定性、非退化平衡点の継続、時間依存Lyapunov行列方程式の構成、不変原理による大域漸近安定、帰還乗数と軌道安定性・周期軌道の出現例。一般のPoincaré–Bendixson定理とHopf分岐定理は含めない。
- 全15回、30→34頁（共通体裁不変）、173→188項目、内訳 {'定義': 16, '命題': 46, '定理': 30, '系': 12, '例題': 54, '問': 30}。演習30問維持。全旧IDを新IDに対応付け、変更番号は台帳revision.previous_to_current_idsに記録した。全項目の正確なTeX全文・行範囲・blob・番号・ID重複を機械照合した。意味査読とは別。
- pLaTeX 2回、dvipdfmx（Harano Aji map）成功。A4 595.28×841.89 pt、34頁、479173 bytes、PDF blob 23ba77e6fdcf4186218f8690941aa1feee6d0edb、main.tex blob 2c22a880f01576a7266fe807aab9ec523255c3a1。全34頁を85dpiで描画し縮小画像の目視検査。コンパイルエラー、Overfull、欠落文字、未解決参照なし。全フォント埋込。フォントサイズ代替警告あり。最終頁に余白あり。共通preamble/layoutのblobを維持した。
- 初稿候補PDFは保持。第2稿PDFは候補領域に置き、公開サイトとREADME公開一覧は変更しない。正式完成版ではない。
