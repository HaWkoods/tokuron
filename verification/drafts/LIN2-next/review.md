# 線形代数学 II 基礎事項増補候補（2026-12-11）

## 範囲と依存関係
- README 640b482f70742870ae11de3fe866b94e68f40601、AGENTS e4ade2bc44262010ccd97cb5b0c4a456ce3c7611 および横断点検記録を確認。公開A4確認版の原稿 blob fafbee7a6bec1cec96f737d2020882654e72e381 を基準とし、verification/drafts/LIN2-next/main.tex（0916406f999235bd1d7ae288bdf09c952096cb0c）を作成。無題の問28件を含め旧139件の番号・環境・本文・順序を維持、新規40件（定義9、命題15、定理5、系4、例題1、問6）、全179件。候補 knowledge.json へ同期し旧台帳139件との主張テキスト一致、明示的内部参照85件の解決と前方参照なし、新規の全定理・命題・系・例題の証明・解答付与を確認。各講義末尾の増補。第2回は増補量が特に大きく、最終的な講義配分は要見直し。
- 第1回1.11–1.16: 任意基底とZorn、線形延長、外部直和と積の普遍性。第2回2.12–2.33: 多重線形・双線形形式、非退化性、交代形式標準形、テンソル積と普遍性・交換結合、外積・基底・引き戻し・外積代数の普遍性。第4回4.11–4.15: トレース、巡回性、特性多項式の係数、ブロック行列。第6回6.9: トレースと固有値。第9回9.9–9.12: 複素化と特性・最小多項式。第10回10.11–10.12: 偏極恒等式。
- 後続 MAN2-D-7.1, MAN2-D-7.2, MAN2-P-7.3, MAN2-T-7.4, MAN2-D-7.6, MAN2-P-7.7, MAN2-P-7.9, MAN2-P-7.10, MAN1-T-15.9, ODE1-T-13.7, FA1-P-7.5, GAL-D-12.1 等の基盤を整える。既存後続科目への参照変更は未実施。
- テンソル積は有限次元の双対上の双線形形式から構成する。一般加群のテンソル積はCOMM/MODへ委ねる。外積の交代性は同一引数で零と定義し、2=0 の場合も正しく扱う。体の標数を前提にせず1+1≠0という条件を用いる。複素内積は旧原稿同様第一変数線形。CAL2とLIN2は同時開講で相互を仮定できないため、トレースはそれぞれ自足的に導入する。

## 出典と形式化
- Google Drive提供 Sheldon Axler, Linear Algebra Done Right, 4th ed., Springer, 2024, §8D (8.47以降、トレース)、§9A (9.1,9.14、双線形・交代形式)、第9章の多重線形形式、§9D (9.71–72, pp.372以降、双対上の双線形形式によるテンソル積)、第1章の複素化の演習を実本文で確認。テンソル積は同書と同じ有限次元構成を採用し普遍性を基底で証明。外積のshuffle表示は独自の補完で、後続MAN2の表記に合わせた。
- Mathlib固定版 fc4f59e577feb1a4956671bc04ac18aaaf8cd842:
  - LinearAlgebra/Basis/VectorSpace.lean 9fa3f5601850b6078f62277c7c9cbce52a7f5ccc L51–77 (Basis.extend, sumExtend)：一般の基底。本文は集合と論理のZornで直接証明。
  - LinearAlgebra/BilinearForm/Basic.lean 73d9d7f81dfcf9be0f4e06c71eb5b4f90 L93–134（双線形形式、flipHom）：双線形形式の構成。
  - LinearAlgebra/TensorProduct/Basic.lean c19497ef6d3e80560630e58a4e6788da55a51ec0 L57–108 (liftAddHom, liftAux)、TensorProduct/Basis.lean 4dc22881462158777dab7706c80eca4b5c6cbae2 L40–59 (Basis.tensorProduct, tensorProduct_apply)：Mathlibは加群を一般に構成するが、有限次元に限定したAxlerの構成で自足的に証明。
  - LinearAlgebra/Alternating/Basic.lean 9c98539c37a1c0ecd2093e86b6a6fb4469a790c3 L68–70,176–190,422–427 (AlternatingMap, map_eq_zero_of_eq, compAlternatingMap)、ExteriorAlgebra/Basic.lean f94a350b31c14ccc345738457940cd52892ce344 L90–118 (ι_sq_zero, lift, lift_ι_apply)：交代性・外積代数の普遍性の照合。本文では有限次元交代形式を利用。
  - LinearAlgebra/Trace.lean 59f6e1bdb1414565fa8c495ef0115eb710ff4e49 L48–80 (traceAux_eq, trace)、Matrix/Trace.lean 48c92ba4036aa6805daa5eb0ee8ee96b702092df (Matrix.trace_mul_comm, trace_mul_cycle)：行列によるトレースの表示・巡回性。
- development.lean は3件のMathlib再利用宣言を保存した未実行の開発コード。新規全40件の形式的主張への対応表・形式化、Lean実行、公理監査、個別の資料照合、独立査読、旧版の先行参照の実在性・版差確認は未完。正式完成版に昇格させない。公開版・正本台帳は維持する。
