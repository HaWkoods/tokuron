# CAT1 制作状況
全15回、181知識項目（定義39、例題39、命題44、問45、定理7、系7）。原稿固定 5d2d77664e4b8dca3caff032c2a18dfb87536729。全原稿から台帳抽出。Mac Lane 第I–III章、IV.4（圏同値）、V.2（積・等化子による極限）の実本文を参照。固定Mathlibの20実ソースファイルを参照し、主要宣言の仮定・証明本体（Yoneda、自然同型、極限の一意性、積と等化子による極限）を比較。先行Lean5宣言を保存（未実行）。個別全項目の対応・意味照合・再帰的依存監査・独立数学査読は未完。サイズの明示、圏同値の三角恒等式・随伴はCAT2に委ねる。公開前の初稿。標準30〜60頁への適合は実PDFで判定。

## 初稿PDF検査
Actions run 48901406363 成功、artifact 16583347377、PDF blob ed0a97ace7552baf2c1047f058873fc1d0fa74af、A4 20頁、248196 bytes。全16 TeX原稿の取得成果物・台帳ハッシュ一致、181 ID重複なし。全20頁の縮小外観を確認。日本語を含む全フォント埋込、最終ログにoverfull/underfull、欠字、未定義参照なし。標準分量30〜60頁未達のため未完成の初稿とする。追加ソース照合を計画に追記し実ソース27ファイル。増補候補：コンマ圏・スライス圏、群作用の関手表示、自然変換の具体計算、普遍射の例、部分対象、積・余積の計算、図式の形、関手圏での点ごとの極限、具体的な逆極限・順極限。全項目個別対応と証明依存監査、Lean実行、独立査読、正式公開は未完。

## 図式増補第2稿

# CAT1 図式増補改訂記録
対象：初稿20頁、181知識項目。原稿 4bad7c1295fb8e64ceb4c0d4efbc4de88b229ed3。
ユーザー指示により圏論では図式を説明の中心に据える。TikZ-cd の可換図式を全15回に 72 個追加（63 項目）。実線・破線・存在一意記号、モノ射・エピ射の矢印を説明。特にYonedaの自然性、圏同値の構成、普遍射、積・余積、等化子・余等化子、引き戻し・押し出し、錐・余錐、極限構成と比較射を明示。既存181 ID維持。11.10の射の表記を修正。新規図式は既存の数学的定義・論証を図に移したものであり、既存出典（Mac Lane I–III、IV.4、V.2、Mathlib固定版 fc4f59e577feb1a4956671bc04ac18aaaf8cd842 の実ソース27ファイル）を再利用した。個別の形式化・依存照合・独立査読は未完。PDF検査後に分量と公開を判定。

## 公開版

全15回、31頁、181項目、72図式。原稿 1db752482d5ccd86f6163220598f56cb7cb0bfa6、PDF f120c6c3f8e5cbe9c3dca59f346d75032e93f9bf。公開・検査の詳細は CAT1-pdf-revision-002.md。正式完成条件未充足。

## 第3稿精査増補

# CAT1 第3稿 精査・増補記録（2026-12-12）

対象は main 公開PDF blob f120c6c3f8e5cbe9c3dca59f346d75032e93f9bf（Actions成果物16590765083、A4 31頁）、原稿1db752482d5ccd86f6163220598f56cb7cb0bfa6。成果物の全16原稿と台帳ハッシュ一致を確認し、PDFの抽出本文および全31頁の縮小外観を再点検。チャット添付の別バイナリではなく公開blobと一致する成果物を正本とした。

## 主な修正
- 1.6：図式内の頂点の区別、可換性の意味を明確化。1.4：下側の射の記述。
- 5.10：連結な始域圏の非空条件を明示（空圏では自然変換は常に一つ）。
- 9.10：曖昧な空写像の問いをYonedaの補題による自然変換の不存在条件と具体的帰結へ改訂。
- 14.5：引き戻しから等化子の一意性を得る推論を補足。14.6：余積の入射を定義。
- 15.2：比較射の一意性は錐の射影との両立条件のもとで成立することを明示。15.4：適合する族が部分群となる証明に恒等元の存在を補足。15.9：p進整数環のpを素数と明示、射影記号を整理。
- 既存15講義・181 ID維持。10講義に31項目を追加、全212項目、図式84個。原稿709f0e2bd90aa260609b490035ab02aba66275ed。

## 追加の出典照合
Mac Lane, Categories for the Working Mathematician, 2nd ed., pp.46–47, Comma Categories の実本文を Google Driveで再取得し、対象・射の可換正方形と合成、定値関手による特殊化を照合。
固定版Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 の追加実ソースを確認：
- CategoryTheory/Comma/Basic.lean dfb8f13ba86493c60d9e36f5c9cc5977570bd6ed: Comma, CommaMorphism.w, commaCategory（可換式、成分ごとの合成）
- CategoryTheory/Comma/Over/Basic.lean caf83d98962b706dab7241aabe9838c643600d59: Over, Over.Hom.w, Over.homMk
- CategoryTheory/Action/Basic.lean 4d034c47b24133146ca0b10726b4209b25fcb5c0: Action, Hom, FunctorCategoryEquivalence.functor, inverse（関手表示）
- CategoryTheory/Limits/Shapes/RegularMono.lean 0cfd0aeb4b825f368cda8b1b634ef867e4073cd0: RegularMono, RegularMono.mono, RegularMono.ofIsSplitMono（1とretraction後の合成の等化子）
- CategoryTheory/Limits/FunctorCategory/Basic.lean 1624b2f6cb3b93956eff17066f5e201d2bd65b2a: combineCones, combinedIsLimit, combineCocones, combinedIsColimit（各点のlift・hom_extから関手と自然変換を構成）
- CategoryTheory/Limits/Preserves/Basic.lean 8aaed8ae3f80b9539e67516c7e95a65387553758: ReflectsLimit, ReflectsColimit
- CategoryTheory/Limits/Preserves/Yoneda.lean f712e407627d0f6ad150a1e2521a1f0c90283883: yonedaYonedaColimit と PreservesColimit のinstance（前層の点ごとの余極限とYoneda、演習15の帰結）
- CategoryTheory/Limits/Shapes/ZeroObjects.lean 3c633fc5a2f4d2d5d8635b09c41c22ebd9746150: IsZero
- CategoryTheory/Limits/Preserves/Shapes/Products.lean f30a3f89a64cc42c73195bd0505509475b90905b
- CategoryTheory/Limits/Preserves/Shapes/Pullbacks.lean 3e6865a2bf62d8b4dfea7bb719d2ae62020c68fc
- CategoryTheory/Limits/Preserves/Shapes/Terminal.lean 1a36880f1b0f2f2366b04a35dbd19cf1744bc6c8
- CategoryTheory/Limits/Preserves/Shapes/Equalizers.lean 9a4559ff9a5d93ffe73dd4c24a91f26ed680a294
- CategoryTheory/Limits/Preserves/FunctorCategory.lean 115c2a8597d4620f1e2ddce1c0ecf20eba458203
主要な証明は実ソースの構成・普遍性を人間向けに再構成した。Mathlibの全宣言の個別対応、仮定・結論の形式的橋渡し・再帰的依存監査、先行Leanの実行・公理監査、独立査読は未完。新規項目のすべてについて一対一対応を確定したとは扱わない。現環境にはlean/lakeなし。公開中の第2稿を維持し、第3稿を検査候補とする。

# CAT1 第3稿 精査増補確認版 公開記録
最終原稿 950088d23cc6eefc03775c800f8f358b55ca4ef7。Actions run 48935894618 成功、artifact 16600471505、PDF blob 45c58a8274af8000280d113c66f650af0a9e8b85、350506 bytes、A4 36頁。全26原稿の取得成果物のgit hashが台帳と一致。全212 ID重複なし、84図式。全36頁の縮小外観を再点検、目次1頁、補足見出しの孤立を解消。全フォント埋込、最終ログにOverfull/Underfull・欠字・未定義参照なし。旧第2稿は候補履歴に保持。ユーザー指示により公開。全項目形式検証・依存監査・独立査読は未完。正式完成版ではない。
