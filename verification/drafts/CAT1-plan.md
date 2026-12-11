# CAT1 圏論Ⅰ 制作計画・先行照合
全15回、学部3年次前期。前提 SET/GRP/RING/TOP。COMM、AT1、GAL、LOG は同時開講なので前提にしない。随伴・モナド・表現可能性の一般論は CAT2 に委ねる。Yoneda補題の記述に必要なHom関手はCAT1で構成する。
1 圏とサイズ 2 同型・単射・全射 3 双対圏と部分圏 4 関手 5 自然変換 6 関手圏と自然同型 7 忠実・充満と圏同値 8 Hom関手と普遍性 9 Yoneda補題 10 始対象・終対象・積と余積 11 等化子と余等化子 12 引き戻しと押し出し 13 錐・余錐と極限・余極限 14 積・等化子による極限構成 15 具体圏の極限・余極限と保存。
参考資料本文：Saunders Mac Lane, Categories for the Working Mathematician, 2nd ed., Springer, 1998, I.1（圏公理）、III.1（普遍射）、III のYoneda・極限の節（評価と自然性、錐・余錐）、V.2（積と等化子：該当節の更なる精読を行う）。Google Driveから実本文を取得した。公開には原本・非公開URLを含めない。
先行台帳 SET-D-5.3, SET-T-8.6, SET-D-9.1, SET-D-9.3, GRP-T-6.3, GRP-D-7.3, RING-D-10.5, RING-D-11.1, TOP-T-7.3, TOP-T-8.3 を存在確認。本文で使う際には主張の意味を確認する。
固定Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。実ソース（blob・対応宣言）：
CategoryTheory/Category/Basic.lean 47dd3cb61b76327b11bb26d4598617961b8df46b CategoryStruct,Category,Mono,Epi,cancel_epi
CategoryTheory/Iso.lean 86c396e01326897331b481b12ed59c6baf4f1a1a Iso, Iso.symm, Iso.trans, Iso.hom_comp_eq_id
CategoryTheory/EpiMono.lean 775d22a80f96a974d092b3fea2f796cb1021df9b SplitMono,SplitEpi,isIso_of_mono_of_isSplitEpi
CategoryTheory/Opposites.lean 0032b93d260da5443ee447b8dbb1058cf9b265f3 Category.opposite,op_comp,op_epi_iff（後者はEpiMono）
CategoryTheory/Functor/Basic.lean a255c896b12ae30f37d02842c573c7f938c0fce2 Functor,Functor.comp,Functor.id
CategoryTheory/NatTrans.lean b2af44fcf6ab7bfcd83c67ff178e6dc878a1b17b NatTrans,NatTrans.vcomp,NatTrans.id
CategoryTheory/Functor/Category.lean 6e515e24410163e29d8da710d19dcb4bf62a549d 関手圏
CategoryTheory/NatIso.lean 1fd48742789e9c07640d6e2d4efc913f7767f43c NatIso.ofComponents,NatTrans.isIso_iff_isIso_app（逆成分の自然性を合成で証明）
CategoryTheory/Functor/FullyFaithful.lean 2fb1e497cd60b8eb01c592e8839599aff53ec697 Functor.Full,Faithful,FullyFaithful.homEquiv,preimageIso
CategoryTheory/Equivalence.lean 99844f415b3d7a523ef51c80a2779a7c8e624759 Equivalence.mk は通常の同値から三角条件を補正する。本文では随伴を仮定しない。
CategoryTheory/Yoneda.lean 1537a4f88ece68146488aab17675515a61e1c794 yonedaEquiv,yonedaEquiv_naturality,yonedaEquiv_comp,Yoneda.fullyFaithful（恒等射で評価、逆写像はF.map、自然性から両逆）
CategoryTheory/Limits/Cones.lean 8def6c298c2b39358bed719c2e50f1b0393b809e Cone,Cocone,Cone.w
CategoryTheory/Limits/IsLimit.lean bab346584dd36f2f1492cc02c62d70c74edfd4d0 IsLimit,IsColimit,IsLimit.hom_ext,conePointUniqueUpToIso（普遍射の一意性）
CategoryTheory/Limits/Shapes/Terminal.lean d4de2fcc0295bea23bfddd77a973f62cfad0fb43 terminalIsTerminal
CategoryTheory/Limits/Shapes/Products.lean 96f45523369c35ff59944a5fcc23f0ad275859b9 Fan.IsLimit.mk,Pi.lift,Pi.hom_ext
CategoryTheory/Limits/Shapes/Equalizers.lean fc890bc379fad8c4026108f6b2b252f4f5a35158 Fork.IsLimit.mk,Fork.IsLimit.mono
CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean 74063c9054a9fe40c910e94b47be4f1a5df9fe5e IsPullback.mono_fst_of_mono,of_is_product
CategoryTheory/Limits/Constructions/LimitsOfProductsAndEqualizers.lean c340d263209f1caba1c72cb8aaed200bf5615a7a buildLimit,buildIsLimit,hasLimit_of_equalizer_and_product（対象添字積、射添字積、等化子、lift/uniq）
CategoryTheory/Limits/Types/Limits.lean 02c5d0ef050e685abb6a1754be7563346d83cb48 limitConeIsLimit,limitEquivSections
CategoryTheory/Limits/Types/Colimits.lean 3db1f04343a8ee22a2a02ca1527059b2981bd5eb colimitCoconeIsColimit,colimitEquivColimitType
規約差：Mathlib は f ≫ g（左から右）、本文は g∘f とする。対象・射の宇宙は別々。本文では集合のサイズを固定し、上位の型を使う。Equivalence の三角恒等式の補正はCAT2。小圏の全極限と任意の大きな図式を混同しない。
環境調査：platex/dvipdfmxあり、lean/lakeはPATHに存在しない。先行Leanは未実行。全形式化・全証明依存照合・独立査読未完。
## 追加の実ソース照合
Mac Lane V.2 Theorems 1–2（対象添字積・射添字積・等化子）および Corollary 1（有限極限）を実本文で確認。IV.4 の圏同値・骨格の議論も実本文で確認。追加の固定版ソース7ファイル：
- Functor/Hom.lean e3734e0f84f81dfd8ef8d94bb568bf6c06210309: Functor.hom。第8回の二変数Hom関手。
- Whiskering.lean a542c17691979033640610c32c01cef5d758cce4: whiskerLeft, whiskerRight, whiskerLeft_comp, whiskerRight_comp, NatTrans.hcomp_eq_whiskerLeft_comp_whiskerRight。第6回の前・後合成と横合成。
- Category/Preorder.lean 8003e330888e3990fe5a52babdf0f32ed4b23573: Preorder.smallCategory, subsingleton_hom, Monotone.functor, Functor.monotone。第1・4回の順序圏。
- Limits/Preserves/Basic.lean 8aaed8ae3f80b9539e67516c7e95a65387553758: PreservesLimit, PreservesColimit, isLimitOfPreserves, comp_preservesLimit。第15回の保存。
- EssentialImage.lean f00e504e9e74b097b9140c1f4a881b60f9a19053: Functor.EssSurj, objPreimage, objObjPreimageIso。第7回の本質的全射の型と選択。
- ConcreteCategory/Basic.lean 1ee156e90bfa9199226d0a9daee3d75055466141: ConcreteCategory.hom_ext, coe_comp, NatTrans.naturality_apply。具体圏の成分計算。
- Types/Basic.lean 04edadba19982c3f0e72f59ddd76788c974d9be8: CategoryTheory.types, TypeCat.homEquiv, types_comp。集合値関手をTypeと写像に対応させる。
実ソース合計27ファイル。全181項目の個別対応・証明依存監査と実行検証は未完了。初稿の全回原稿および台帳を保存済み。ビルド run 48901406363 起動確認（成功未確認）。
