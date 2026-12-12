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

最終原稿 950088d23cc6eefc03775c800f8f358b55ca4ef7。公開記録は CAT1-pdf-revision-003.md。
