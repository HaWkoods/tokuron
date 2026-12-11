# AT1 Mathlib 全項目対応調査・第1巡

対象：第2稿260項目、知識台帳 blob b736873ca9cd51a83eaa966cb4dd93efbd62030b、原稿 40bebde4eee29bf4e1660d647035cafc861dd20d。Mathlib 固定版 fc4f59e577feb1a4956671bc04ac18aaaf8cd842（Lean v4.36.0）。

全260 IDに対して実ソース候補・照合上の相違・不足を記録した。内訳：direct_or_equivalent_source_identified 46 / component_sources_identified_bridge_pending 126 / exercise_solution_correspondence_pending 68 / direct_source_not_located 20。

- 直接または同値な対応：宣言の定式化を照合したもの。ただし全形式的橋渡しの実行検証済みではない。
- 部品のみ：全主張を一つの既存宣言で置換できない。追加形式化・証明依存の特定が必要。
- 未特定：実ソース検索で直接宣言を特定できなかった。不存在とは断定しない。
- 演習：解答の実形式化・個別対応は未完。既存宣言または本文依存を記録。

主要な実ソースの発見：Topology/Homotopy/Lifting.lean（道・ホモトピー持ち上げ、モノドロミー、持ち上げ判定）、Topology/Covering/FundamentalGroupCircle.lean（AddCircleの巻き数同型）、FundamentalGroupoid/InducedMaps.lean（正方形の道の関係、群oid同値）、GroupTheory/FreeGroup/NielsenSchreier.lean（自由部分群）、GroupTheory/Schreier.lean（一般群の階数上界のみ）。

規約差：時間変数の位置、基本群の積順序、モノドロミーの左右、加法円の周期、被覆の全射性を明示。基本群のvan Kampen定理と圏論のvan Kampen colimitを混同しない。一般被覆の固定部分群と正規被覆の作用核を混同しない。

未完：全宣言の証明依存を再帰的に照合すること、本文全証明の意味照合・形式化・Lean実行・独立査読。全260項目の対応表作成は形式検証の完了を意味しない。原稿修正候補：3.5/3.9 非空条件、4.15 自然な共役類商、14.12 問の明確化、15.19 仮定を増やさず商作用から直接証明。

## 第3稿候補への反映

原稿固定 c84cc3481705fcbd4ba2418ea43cde20db1cb217。変更された項目：AT1-D-3.3、AT1-P-3.5、AT1-P-3.9、AT1-Q-4.15、AT1-T-6.5、AT1-D-7.1、AT1-T-13.1、AT1-Q-14.12、AT1-C-15.19。全260 ID維持。3.3/3.5/3.9は非空条件をMathlibのPathConnectedSpaceと整合させた。4.15は自然な全射の単射性という問題に限定。6.5は任意のパラメータ空間と連続性、有限積開被覆とLebesgue数による分割を明示。7.1は任意の実数持ち上げの終点差公式を補う。13.1は injective_path_homotopic_map の一般の道類の単射性を先に証明し、固定部分群の像との一致を両方向で記述。14.12の問いを明確化。15.19は fundamentalGroupEquiv の終点対応を本文の積の規約で直接証明し、分類定理の仮定を不要にした。第2稿の公開PDFは変更しない。第3稿は未組版・未公開。台帳は原稿の実ファイルから変更箇所を再抽出した。全依存・全証明の再帰的照合およびLean実行は未完。
