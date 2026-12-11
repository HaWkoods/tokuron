# 群論 基礎事項増補候補（2026-12-11）

- README 640b482f70742870ae11de3fe866b94e68f40601、AGENTS e4ade2bc44262010ccd97cb5b0c4a456ce3c7611、横断点検記録を確認。A4改訂確認版 e3b2cbaff9076fe014a6570259f010a18bcfa068 を基準に全15回の既存96項目の番号・本文を維持し39項目追加、計135。候補原稿 6048df81c2efce4cf4274ba9c6bd055b4a3784dd、台帳 2afb5cab754466924a051452333c6ec78680dd83。旧正式版・公開確認版と正式台帳は変更しない。既存未番号項目の行範囲は未更新。明示的内部参照107件を解決し前方参照なし。追加の全命題・定理・系・例題に証明・解答を付した。
- 第5回5.7–5.10：特性部分群、正規閉包。第7回7.7–7.11：半直積、分裂する拡大。第9回9.8–9.12：推移的・自由な作用と剰余類。第13回13.8–13.11：群の指数と有限Abel群の実現元。第14回14.8–14.14：部分正規列、可解群の巡回商、冪零群。第15回15.7–15.20：組成列、有限群のJordan–Hölder、自由群・表示・自由積。後続NT-L-4.1、GAL-L-15.2およびAT1の基盤。既存後続科目の改稿は行わない。第15回の分量配分は再検討対象。
- Google Drive提供 Lang, Undergraduate Algebra, 3rd ed., Springer, 2005, Ch. II（剰余類、準同型）および Lang, Algebra, revised 3rd ed., Springer, 2002, Ch. I §3（半直積、可解群のtower、Zassenhaus補題）、§12 pp.66–67（自由群の普遍性）の実本文を確認。有限群のJordan–Hölderは部分群の積・交わりと第二準同型定理による位数帰納法、指数実現は既習の有限Abel群構造定理から証明。自由群はMathlibの語の商構成に近い構成を用い、標準形は独立した末尾消去アルゴリズムで説明。
- 固定版 Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842: GroupTheory/Exponent.lean 24e016d8b617095c78fb7892000c89ecf109c278 L197–228,232,441以降（指数と位数・実現元）；GroupTheory/SemidirectProduct.lean a7e1e5a2eadab620ed4d9b37cab46578ca482fc9 L69–72,100–127（半直積の積と包含）；GroupTheory/GroupAction/Transitive.lean b016eb141dbeb4a789421956eca20f297c3cd21d L42–55（推移性）；GroupTheory/Solvable.lean 4d3ea37e34c914ff38e5e837ef2acdd808704afa L156以降；GroupTheory/FreeGroup/Basic.lean 25fe03d2bad3dbcd7763ff155e2f7f0edeb75934 L355–,476–,642–,672–（語の関係、単射性、lift）。CompositionSeries.lean の指定パスは404で個別照合未実施。組成列・冪零性・自由積の専用宣言と全主張の完全な対応表は未整備。
- development.lean は4件の再利用宣言。Lean未実行、公理監査・全項目の形式化、独立数学査読、先行参照の版差確認は未完。PDF候補ビルドを公開領域とは分離する。

## 組版実行記録
- 初回run 48782420748 は apt-get update で外部Microsoft配布元が403を返したため失敗。TeXの実行には到達していない。Ubuntu公式配布元に限定して再試行する。
