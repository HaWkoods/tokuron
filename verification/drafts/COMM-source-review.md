# 可換環論 COMM 初稿制作・照合記録

2026-12-12（JST）。状態：初稿候補、公開前。制作規約 README 7bc7f40352bc1accfc974bef0bd4da601e1c2d19 / AGENTS e4ade2bc44262010ccd97cb5b0c4a456ce3c7611、CURRICULUM 27c3c8de6d422bb9d9f1b8ae41cd066d274a0439 を取得して確認した。

## 原稿と設計
第5学期、全15回、A4 32頁。初稿157項目から85項目増補して242項目（定義32、命題47、例題45、定理45、問45、系21、補題7）。初稿番号維持。原稿固定コミット 35eada2fe3e5057c5ba4b07f267cc6fd7627733f。知識台帳 registry/knowledge/COMM.json の同期コミット 05526a23d15bb85788748cd3e462de15ada75871。明示参照8件は先行RING最新台帳4c7147ca86d79aaf29a7e0574e417af8e1a1044a と実原稿の参照先を照合。暗黙依存・全項目の意味照合は未完。同時開講のGalois理論・圏論を前提にしない。添付解析学参考PDFの体裁を参照した。

## 参考文献実本文
Google Drive の提供PDF本文を取得して確認。Atiyah–Macdonald (1969), Ch.1 局所環・Jacobson根基、Prop.2.4–2.8 中山、2.12,2.14,2.18 テンソル積、3.3,3.5,3.11 局所化、Thm.4.5, Prop.4.8–4.9 準素分解、5.1,5.10–5.11 整拡大、7.5 Hilbert基底、8.5 Artin環、9.2–9.4 DVRとDedekind、10.9–10.10 Artin–Rees。Eisenbud (1995), §3.2 Lemma 3.3 素イデアル回避、§13.1 Thm.13.1, Lemma 13.2 次元とモニック化。独自に日本語の証明を構成した。全242項目の文献別厳密照合は未完。

## Mathlib 固定版ソース確認
commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842（Lean v4.36.0）。以下 Mathlib/ 以下の実ファイルを取得して宣言・証明の一部を確認した（依存全体の形式検証を意味しない）。
- RingTheory/Localization/Defs.lean 81acd31971105fd35d6d752d8c6b0bb8494a3f79 L98–142
- LinearAlgebra/TensorProduct/Basic.lean c19497ef6d3e80560630e58a4e6788da55a51ec0 L57–67,98–134
- LinearAlgebra/TensorProduct/RightExactness.lean c9c52dff03a239772e651bb10073b8a8f49b8385 L116–156
- RingTheory/Localization/Ideal.lean 8665d0021eb0f447412c95f603e0ff03bf83df86 L37–68
- RingTheory/Nakayama.lean 60a3b931a7a52a37b6f78794fd34470ecc5ac52b L60–90
- RingTheory/Noetherian/Basic.lean 2c3596c0a7f184cf2c5e5124468cee685bc9579a L154–165,312–324
- RingTheory/Noetherian/Defs.lean 0bf9f53d18ff72091660d7e5dfdcdc4b7ad6608b L61–86
- RingTheory/IntegralClosure/IsIntegral/Basic.lean add8a1c3303018dd3339f8ec487885b74125dd4e L33–51,82–94
- RingTheory/Ideal/GoingUp.lean c50cea319d50794585ecc53a8a7d7c57171e567b L308–341,364–375
- RingTheory/Artinian/Ring.lean 3c73de09f30e55e623893084b325c3bed656b719 L54–77
- RingTheory/KrullDimension/Basic.lean ff41ef7c42a86aec0934a9e0c3fad3c533de63ac L29–58（零環の次元表現には差異）
- RingTheory/Ideal/IsPrimary.lean e478d6e32434cb98106e3b5de9be634f02747454 L35–55
- RingTheory/DiscreteValuationRing/TFAE.lean 4899fe5bd3b947222ace6a881a152f5a52a576d5 L166–177,208–220,237以降
- RingTheory/NoetherNormalization.lean b7e889e5fe05a87926486d512a807c378cadbcc7 L243–255,279–297
- RingTheory/Nullstellensatz.lean e3892249ca92e861ae3da4020fa752d3aea711da L39–79（零点と消滅イデアル）
- RingTheory/ReesAlgebra.lean bba6dfb39c0980d7a94aed64d8eaa7e4bcd1d916 L38–63,100–130（Rees代数の有限生成・Noether性）
- RingTheory/DedekindDomain/Factorization.lean d77cc79f0fb9631f604dd76710e50b250d918110 L74–98,195以降,229–252
- RingTheory/DedekindDomain/Dvr.lean 1be7366257801362a918867fd4007702bf5bb838 L64–92,112以降
- RingTheory/Spectrum/Prime/Topology.lean 804ee07f60d80f65ae1b2443afbbfd03b3ff0783 L124–174

先行Lean開発コード3宣言を verification/drafts/COMM-development.lean に保存した。ローカルPATHにlean/lakeなし、git直接接続DNS失敗。Lean実行・公理監査・全項目対応・独立数学査読は未完。上記ソース調査を個別Lean検証済みとは扱わない。

## 組版
Actions run 48854069682 初回20頁、48854452887 修正初回成功、48855613838 増補版32頁成功（artifact 16559214958）。増補後、参考文献ハッシュ折返しと尖点の核・整閉包の証明を補った。修正原稿はローカル2回pLaTeX、dvipdfmx -f ptex-haranoaji.map で実際に組版、A4 32頁、全フォント埋込、最終ログにoverfull/underfull・欠落文字・未定義参照なし。フォントサイズ代替警告あり。全32頁の縮小画像で外観確認。ローカルPDF SHA256 6dbca28230f10603ea29e62b9cebeb8080805d2b552a74eb29964ccaffa9e084。修正後のリモート候補ビルド run 48856277103 成功（artifact 16561211062）。確認版であって公開版ではない。公開用ファイル・閲覧サイトには未反映。
