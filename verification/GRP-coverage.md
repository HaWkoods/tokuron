# GRP 形式化作業記録（012 実行検証成功）

- 原稿 blob: `4d03664b0a2353e86e99dfd0d84c8af1e418d7ad`
- 知識台帳 blob: `54438c15ede377ad83f4093e29489e79767e2cfd`
- Lean blob: `22d6f9e7d6d9f72a051b7d152cee47b05a29a47e`
- Lean原稿コミット: `df81e47eafe2391856d03cef96fa156541c57215`
- 全15回、形式化対象81項目（未解答の問15項目を除く）。
- 012 の全279宣言が実行検証に成功。現行の対応表は GRP-targets.md。以下の旧版の対応表と作業履歴は歴史的記録。
- 原稿は変更していない。公開PDFは未作成。
- 環境: lean/lake 未導入、コンテナから GitHub への直接接続は DNS エラー。GitHub連携によって原稿とMathlibの現行公開ソースを確認したが、ユーザー環境のMathlib版とは照合できていない。
- 012 には明示的な sorry、admit、独自公理はない。
- 012 の全279件の #print axioms 出力を確認済み。
- Mathlibによる数学的主張の検証を目標とし、印刷原稿と同じ証明過程の検証ではない。

## 旧版の対応表（歴史的記録）

状態: definition = Mathlib 定義対応候補; candidate = 定理・証明候補（未実行）; partial = 一部のみ・補題・未完了; pending = 未着手。candidate は完成や検証済みを意味しない。

| 知識ID | 名称 | 状態 | 備考 |
|---|---|---|---|
| GRP-D-1.1 | 群 | definition |  |
| GRP-P-1.2 | 単位元・逆元と消去律 | candidate |  |
| GRP-P-1.3 | 整数冪 | candidate |  |
| GRP-P-1.4 | 加法群・乗法群・置換群・一般線形群 | candidate |  |
| GRP-W-1.5 | 非可換群の例 | partial | Need lift the two matrices into GL₂ and verify determinant/invertibility. |
| GRP-D-2.1 | 部分群 | definition |  |
| GRP-T-2.2 | 部分群判定法 | candidate |  |
| GRP-D-2.3 | 生成部分群 | definition |  |
| GRP-P-2.4 | 生成部分群の具体形 | partial | Finite signed words representation still needs explicit bridge. |
| GRP-D-2.5 | 中心と中心化群 | definition |  |
| GRP-P-2.6 | 中心化群は部分群 | candidate |  |
| GRP-D-3.1 | 巡回群・元の位数 | definition |  |
| GRP-P-3.2 | 整数の部分群と Bézout の等式 | partial | Nonnegative generator existence/uniqueness needs explicit formulation. |
| GRP-T-3.3 | 冪の一致条件 | candidate |  |
| GRP-T-3.4 | 巡回群の部分群 | partial | Existence proof uses exact? and has not been run. |
| GRP-C-3.5 | 冪の位数 | candidate |  |
| GRP-D-4.1 | 剰余類と指数 | definition |  |
| GRP-P-4.2 | 剰余類分解 | partial | Partition property still requires its own theorem. |
| GRP-T-4.3 | Lagrange の定理 | candidate |  |
| GRP-C-4.4 | 有限群の元の位数 | candidate |  |
| GRP-P-4.5 | 指数の乗法性 | candidate |  |
| GRP-D-5.1 | 正規部分群 | definition |  |
| GRP-P-5.2 | 正規性の判定 | partial | Equality of left and right coset sets not yet stated. |
| GRP-T-5.3 | 商群の構成 | candidate |  |
| GRP-P-5.4 | 中心による商 | candidate |  |
| GRP-W-5.5 | 整数の合同類 | partial | Explicit identification of quotient and class of 1 remains. |
| GRP-D-6.1 | 準同型・核・像 | definition |  |
| GRP-P-6.2 | 準同型の基本性質 | candidate |  |
| GRP-T-6.3 | 商群の普遍性 | candidate |  |
| GRP-T-6.4 | 第一準同型定理 | candidate |  |
| GRP-W-6.5 | 行列式準同型 | partial | Need general field GL determinant, surjectivity and kernel SL quotient. |
| GRP-C-6.6 | 巡回群の同型分類 | candidate |  |
| GRP-T-7.1 | 部分群対応定理 | partial | General surjection reverse composite and normality correspondence need bridge. |
| GRP-T-7.2 | 第二・第三準同型定理 | candidate | Supremum/product identification still to be checked. |
| GRP-D-7.3 | 直積 | definition |  |
| GRP-T-7.4 | 内部直積 | candidate |  |
| GRP-W-7.5 | 中国剰余型の同型 | candidate |  |
| GRP-D-8.1 | 対称群と巡回置換 | definition |  |
| GRP-T-8.2 | 互いに素な巡回置換への分解 | candidate |  |
| GRP-P-8.3 | 互換による生成 | candidate |  |
| GRP-D-8.4 | 符号と交代群 | partial | Determinant of the real permutation matrix has not been connected to sign. |
| GRP-P-8.5 | 符号と三巡回置換 | partial | Sign surjectivity still needs explicit proof. |
| GRP-W-8.6 | 二面体群 | partial | Permutation realization by r(i)=i+1 and s(i)=-i not yet linked. |
| GRP-D-9.1 | 群作用 | definition |  |
| GRP-P-9.2 | 作用と置換準同型 | partial | Inverse correspondence needs round-trip verification. |
| GRP-T-9.3 | Cayley の定理 | candidate |  |
| GRP-D-9.4 | 軌道・固定部分群 | definition |  |
| GRP-T-9.5 | 軌道・固定部分群定理 | partial | Orbit partition and representative-level formula need explicit theorem. |
| GRP-W-9.6 | 剰余類への作用 | candidate |  |
| GRP-D-10.1 | 共役と正規化群 | definition |  |
| GRP-P-10.2 | 共役作用の固定部分群 | partial | Stabilizer equalities for both conjugation actions still missing. |
| GRP-T-10.3 | 類等式 | partial | Need specialize to conjugacy classes and split central from noncentral terms. |
| GRP-P-10.4 | 共役による置換の巡回型 | candidate |  |
| GRP-W-10.5 | 非可換群の共役類 | pending | Three conjugacy classes of sizes 1,3,2 and trivial center require concrete finite enumeration. |
| GRP-D-11.1 | $p$ 群 | definition |  |
| GRP-T-11.2 | 固定点の合同式 | candidate |  |
| GRP-C-11.3 | $p$ 群の中心 | candidate |  |
| GRP-T-11.4 | Cauchy の定理 | candidate |  |
| GRP-T-11.5 | 軌道数公式 | candidate |  |
| GRP-D-12.1 | Sylow 部分群 | definition |  |
| GRP-T-12.2 | Sylow の第一定理 | candidate |  |
| GRP-T-12.3 | Sylow の第二定理 | candidate |  |
| GRP-T-12.4 | Sylow の第三定理 | candidate |  |
| GRP-W-12.5 | 位数15の群 | partial | Group-level cyclicity still needs assembly. |
| GRP-P-13.1 | 互いに素な指数への分解 | partial | Need internal direct product equivalence and Bézout instantiation. |
| GRP-C-13.2 | 素数ごとの分解 | candidate | Mathlib uses all Sylow subgroups; in Abelian case each set is singleton. |
| GRP-T-13.3 | 有限 Abel $p$ 群の巡回分解 | partial | Need eliminate exponent 0 factors and show all remaining primes equal p in a p-group. |
| GRP-T-13.4 | 巡回分解の一意性 | partial | Main uniqueness theorem still missing: torsion cardinality formula and recovery of multiset. |
| GRP-C-13.5 | 有限 Abel 群の基本定理 | partial | This weaker auxiliary statement is not the target: prime-power existence with positive exponents and full uniqueness pending. |
| GRP-W-13.6 | 位数72の Abel 群 | pending | Six isomorphism classes and representatives require the classification theorem and arithmetic. |
| GRP-D-14.1 | 交換子と交換子群 | definition |  |
| GRP-T-14.2 | Abel 化 | candidate |  |
| GRP-D-14.3 | 導来列と可解群 | definition |  |
| GRP-P-14.4 | 可解性と部分群・商・拡大 | candidate |  |
| GRP-C-14.5 | 有限 $p$ 群の可解性 | candidate | Alternative via Mathlib nilpotence. |
| GRP-W-14.6 | 対称群の導来列 | partial | Need exact derived subgroup A₃ and second derived subgroup trivial. |
| GRP-D-15.1 | 単純群 | definition |  |
| GRP-P-15.2 | 有限単純 Abel 群 | candidate |  |
| GRP-T-15.3 | 位数 $p^2$ の群 | partial | Need two concrete isomorphism types. |
| GRP-T-15.4 | $A_5$ の単純性 | candidate | Mathlib general simplicity theorem rather than printed class equation proof. |
| GRP-C-15.5 | 非可解群の存在 | candidate |  |

## 未完了の扱い

提出条件を満たさないため、ユーザーにPowerShellによる検証を依頼しない。特に有限Abel群の正指数素数冪分解・一意性、位数72の分類、位数15および素数平方の群の分類、具体的置換群の実現を完成させる必要がある。原稿の定理を弱めた補助定理は対応表に明示し、主定理の代用にしない。

## 002 の追加作業

正指数素数冪因子への制限、有限Abel群の素数冪分解の存在、および指数の多重集合を min の和から復元する算術補題の候補を追加した。GRP-T-13.3 の p 群の場合の素数一致、GRP-T-13.4 の群の torsion 元の個数と min の和を結び付ける定理、GRP-C-13.5 の全素数にわたる一意性はなお未完成。符号の全射性候補を追加し、Sylowの既存定理呼出しを修正した。いずれも未実行であり、状態区分は保守的に変更しない。

## 003 の追加作業（未実行）

- GRP-T-13.3: 正指数の素数冪因子の位数が群位数を割ることから、p群の場合の素数一致を示す主定理 finite_abelian_p_decomposition を追加。
- GRP-T-13.4 / GRP-C-13.5: 巡回因子の torsion 部分の濃度（gcd）、直積の濃度、素数冪の gcd、指数多重集合の復元を結合した prime_power_factor_uniqueness、finite_abelian_p_exponents_unique、finite_abelian_classification を追加。全素数について正指数の多重集合の一致を要求する（素数冪因子の一意性と同値）。存在にはMathlibの加群論による別証明を利用。
- GRP-W-12.5: Sylow 部分群の位数と正規性から内部直積を経て位数15の群の巡回性を導く主定理候補を追加。
- GRP-P-13.1: 二つの指数核の直積と元の加法群との同型を構成する候補を追加。
- GRP-W-10.5 / GRP-W-14.6: S3 の共役類の大きさ・中心・交換子群・第二導来群について有限計算または交換子生成を使う候補を追加。共役類の正確な個数を明示する橋渡しは残る。
- 新規宣言 21 件の公理依存性監査命令を追加。Lean実行環境がないため、定理名・型・証明タクティクの整合性を実行確認していない。従って全項目の旧状態は保守的に据え置く。
- 原稿と台帳のblobは不変（原稿 4d03664b0a2353e86e99dfd0d84c8af1e418d7ad、台帳 54438c15ede377ad83f4093e29489e79767e2cfd）。正式提出版ではない。位数72、素数平方位数の同型分類、その他の未完了項目の補完が必要。

## 004 の追加作業（未実行）

- GRP-T-15.3: 素数平方位数の場合の可換性を用い、非巡回なら指数pであることからZMod p上の2次元線形空間とみなして二つの同型型を与える prime_square_group_classification を追加。原稿とは別証明。
- GRP-W-13.6: 72の素因数分解と指数多重集合の和を結びつけ、2成分の3通り、3成分の2通り、他素数因子なしを示す order72_factor_patterns を追加。6個の具体的な直積表示への同型と相互非同型の明示的なまとめは未完了。
- GRP-W-1.5: GL2の非可換性を実際の可逆行列で述べる候補を追加。
- GRP-W-6.5: 行列式準同型の全射性、核の記述、商群同型の候補を追加。
- GRP-D-8.4: 置換行列の行列式と符号の対応候補を追加。
- GRP-T-10.3: Mathlibの類等式、共役類と中心化群の指数の対応候補を追加。
- 17宣言の公理依存性監査命令を追加。すべて未実行。現行Mathlibソースを参照したがユーザー環境との版の照合は未実施。残存項目の補完と型検査は引き続き必要。正式な検証提出版ではない。

## 005 の追加作業（未実行）

- GRP-W-13.6: 6つの具体的な素数冪因子リスト、各モデルの位数72、因子を同じ素数・指数ごとに対応させる有限集合の全単射、直積同型、相互非同型を組み合わせ、6つのモデルのうちちょうど一つと同型という主定理 order72_classification の候補を記述した。
- GRP-W-8.6: 二面体群を ZMod n の置換として実現する準同型、単射性、回転と反転による生成、生成群の位数2nの候補を追加。
- GRP-P-2.4 / P-3.2 / P-4.2 / P-5.2: 符号付き有限語、整数部分群の非負生成元、剰余類の分割、正規性と左右剰余類の同値の候補を追加。
- GRP-W-5.5 / T-7.1 / P-9.2 / T-9.5 / P-10.2: 整数商とZMod、部分群対応の両方向と正規性、作用の往復、軌道の分割と代表元、共役による固定部分群の候補を追加。
- 旧版の exact? を5件明示的な定理・証明候補に置換。残存する証明探索の有無と個々の型・証明については別途実行検査が必要。
- 39宣言の監査命令を追加。旧対応表の状態は未検証のため据え置き、追加された候補の範囲はこの追記を参照する。原稿と台帳には手を加えていない。候補コードには型・ライブラリ名・有限計算に関する未確認箇所があり、正式な検証提出版ではない。

005追記：巡回群の位数の書き換え、長さ1の語の所属証明を静的に修正した（未実行）。

## 006 の追加作業（静的査読・未実行）

- 原稿・台帳の全81項目の定式化を再取得して照合した。GRP-T-8.2 の巡回分解の存在、GRP-D-8.4 の置換行列の基底への作用、GRP-T-7.2 の積集合、GRP-P-10.4 の固定点を含む巡回型、GRP-C-11.3 の中心の非自明性、GRP-W-10.5 の具体的な共役類代表、GRP-P-15.2 の巡回性、GRP-P-14.4 の準同型像、GRP-T-14.2 のAbel化の可換性、GRP-W-14.6 の導来列を明示する候補を追加した。
- Mathlibの現行公開ソースを確認し、closure_le の引数、orderOf_pow の引数、commutator_eq_closure の引数、内部直積の積の変形、等式による部分群所属の移送方向、S3の交換子群証明の重複束縛等を修正した。置換行列は原稿とMathlibで向きが異なるため、原稿の定義に沿う lecturePermMatrix を設けた。ただしこの行列について符号との一致を独立に明示する橋は残る。
- 14件の追加宣言を監査対象に含めた。構文・型のコンパイル確認はできていない。Lean/lake の有無を実行環境で再確認したが、いずれも利用できない。ユーザー側の検証提出には至っていない。
- 原稿・台帳は不変。次の重点：共役作用の型タグの整理、有限計算（特にS3と位数72）の実行可能性、有限性の型クラス推論、原稿の記号と定義との残余の橋渡し。以前の対応表は歴史的な初期状態であり、本追記で補完した項目も未実行の候補に留まる。

## 006b の追加作業（未実行）

- 原稿と向きを合わせた置換行列の符号、共役作用の式と部分群全体への作用、中心化群と固定部分群の型タグの移送、固定点を含む巡回型、Burnsideの商表示、Sylowの位数条件の逆方向、巡回群の部分群の存在一意性を記述した。
- S3の位数6の宣言名を s3_group_card に訂正した（共役類の個数ではない）。共役類は s3_representative_unique で各元の代表元の存在一意性を述べる。
- GRP-W-6.5 の原稿本文では n≥1 が解答中に明記されているため、その条件をLeanの行列式全射に用いた。原稿は未変更。
- 9宣言を追加。全て実行確認前。現行対応表を別途 GRP-targets.md に整理する。

## 007 全科目一括検証候補（未実行）

原稿固定のまま、順序付き巡回記法・その回転と一意性、軌道の被覆、Sylowの指数 m、各素数に一つのSylow部分群を選ぶ直積の橋を追加。Mathlibの公開ソースの定理名・引数を参照し、位数15の割り切りの書き換え、有限巡回群の有限性、軌道商の型表記等を修正した。全81項目に対応する主張・証明候補を記述したが、実行による型検査は一度も行えていない。従って正式な検証成功・完成認定ではなく、ユーザーの明示的なコード・コマンド要求に応じた全科目一括の初回実行候補として提示する。とりわけ依存型の積、有限計算、Mathlibの版差の修正が必要になる可能性がある。原稿・台帳の改訂なし。公理依存性の監査は実行ログを確認してから判定する。

## 007 実行結果と 008 修正（再検証待ち）

- 007: Lean 4.37.0-rc2, Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`、ファイル SHA256 `4EBFDDDF6C3BE57EF72C461C45D20650C571F4859EDAE830173DDADC2768EB22`、終了コード1。エラー表示53件、監査出力277件（1件は宣言未生成）、sorryAx依存45件。警告とは区別する。
- 008: ユーザーのMathlibコミットに固定したライブラリソースとログを照合し、中心の可換性、交換子スコープ、交代群の位数、作用の定義、Sylowの定理の引数、数値の素因数分解、torsion subtype、整数倍と自然数倍、有限次元の濃度、二面体群、因子添字の対応、置換行列、共役型と代表元、部分群への作用を修正した。原稿・知識台帳と主張は不変。実行は未確認。
- 修正版コミット `277d4a2dc1c4114530b7ac0057e3c9f4c6dbbdcd`、blob `9f1ca3f003a98500fda70396493863f0011d798c`。全278件の監査命令を保持。次回ログにより型検査・公理依存性を再判定する。

## 008 実行結果・009 修正

008: Lean 4.37.0-rc2、Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`、ファイルSHA256 `A003F7F279429B6D66057204211DABD053D55BA885AFE18CDEFB2D88C6F0BF38`。終了コード1、エラー5件、監査278件、sorryAx依存9件、標準公理のみまたは公理なし269件。修正対象は S3 の交換子群（3乗が1という計算可能な述語に変換）、位数p²の群の分類（有限次元基底の型明示）、因子の直積同型（添字全射性で依存型の輸送を除去）、置換行列（逆置換の表現）、部分群の共役作用（準同型への明示的変換）。宣言278件・原稿・知識台帳を保持。009は未実行。

009 コミット `cf3ecd160d512e79df2a6b6bf77c52329bfe03e3`、blob `70f164154ef0da2cded0321b5d1b142cd77497ec`。

## 009 実行結果・010 修正

009: Lean 4.37.0-rc2、Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`、SHA256 `34BC0039AEC406BB6C54F02960904B40DC1F51A00BCB2A764705DB55C84D5562`。終了コード1、エラー2件、監査278件、sorryAx依存4件（s3_derived_group, s3_second_derived_group, s3_derived_series_start, prime_square_group_classification）、標準公理のみまたは公理なし274件。010では orderOf の等式を逆向きrwで使用せず順方向のsimpで指数だけ書き換え、位数p²の群の分類では既に得ているFiniteDimensionalを再利用しModule.Freeの型を明示した。原稿・台帳・278宣言の主張は変更していない。010は未実行。

010 コミット `0cf080ace15bd5a441278ae53b062f38a9d37be4`、blob `e29986b416240883548ab1313bae2d45455ab05a`。

## 010 実行結果・011 修正

010: Lean 4.37.0-rc2、Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`、SHA256 `39F98FA31F8C8E87DE719D5B49B5A26EF67DB01E5548E135E07D5897DE1E2097`。終了コード1、エラー1件、監査278件、sorryAx依存1件（prime_square_group_classification）、標準公理のみまたは公理なし277件。011では同じMathlibコミットの Mathlib/LinearAlgebra/Basis/VectorSpace.lean で確認した Module.Free.of_divisionRing K V を明示的に適用し、自由加群の型クラス探索を回避する。原稿・台帳・278宣言の主張は変更していない。011は未実行。

011 コミット `cb28a6685793735a40f9131150593a03cb5eb685`、blob `93999e7c01e7ff611c468f439699d8e9370030c2`。

## 011 実行結果・012 修正

011: Lean 4.37.0-rc2、Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`、SHA256 `6B82FD6C5A8657085C71DA91170E7015567D1B89F7A4E4807C83955BC2A94461`。終了コード1、エラー1件、監査278件、sorryAx依存1件（prime_square_group_classification）、標準公理のみまたは公理なし277件。012では任意の有限 ZMod p ベクトル空間に対する補題 zmod_rank_two_add_equiv に基底構成を分離し、有限生成性を finrank > 0 から明示的に構成する。補題の公理監査を追加して計279件。既存278宣言の主張、原稿・台帳は変更なし。012は未実行。

012 コミット `df81e47eafe2391856d03cef96fa156541c57215`、blob `22d6f9e7d6d9f72a051b7d152cee47b05a29a47e`。

## 012 実行検証成功（確定）

ユーザー提出の GRP_result012.txt を全件確認。ファイルSHA256（ログ記載値とGitHub固定コミットの実データを独立に計算して一致確認）: `D9DE54909E616360B15111AD5AA4B2C701CF846703000888BD36561AE11FBE4D`。

- Lean 4.37.0-rc2 / Windows x86_64 / Lean commit `97c12b4b3a30da846df0acb6ea9bedffa21428ea`
- Mathlib commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`
- Lean固定コミット `df81e47eafe2391856d03cef96fa156541c57215`、blob `22d6f9e7d6d9f72a051b7d152cee47b05a29a47e`
- 原稿 blob `4d03664b0a2353e86e99dfd0d84c8af1e418d7ad`、台帳 blob `54438c15ede377ad83f4093e29489e79767e2cfd`。現行版と一致。
- 終了コード0、終端マーカー END GRP Verification 012、エラー0、警告59件。
- 監査279件、名前の重複0、全 #print axioms 宣言名集合とログ名集合の一致をSHA256で確認（private名は末尾名に正規化）。
- 公理なし18宣言。公理依存は propext（258件）、Classical.choice（209件）、Quot.sound（232件）のみ（件数は重複あり）。sorryAx・独自公理0件。
- ログ原本のSHA256 `31ab60a0fc4e16c99c0bb54175f1f2cc781fcb42d9dface5cfabcad7485436ab`。
- 対応表81件の各宣言は監査対象に含まれる。問15件（未解答）は対象外。別証明を含む数学的主張の形式検証であり、原稿の全証明手順の逐語的な検証ではない。
- 警告は主にclass定義のreducibility、未使用の引数・simp引数、letIのスタイル等。成功版を固定し、不要な修正・再検証は行わない。PDF組版・公開は未実施。
