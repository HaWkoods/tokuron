# 数理論理学　用語・定義の改訂（2026年12月16日）

全15回、215項目のうち本文または証明・解答を169項目改訂し、46項目は維持した。問50問を含む全ID・番号を維持した。改訂確認版。サイト上の確認版とは別。

## 点検した箇所

初出時の用語の意味、記号が指す対象、対象言語とメタ言語、帰納法の条件と変数の範囲を点検した。独立査読、全ての局所量化・意味依存の監査、全項目の形式化と公理依存検査は未完。変更なしはこの目的で改稿しなかったことを表す。

## 版の対応

- 着手時の正本は [b13ecc6](https://github.com/HaWkoods/tokuron/commit/b13ecc629b6b223f22cf3ff9f0b66f73c529ea9c)。この版の README.md、AGENTS.md、policy/production.md、policy/manuscript.md、policy/verification.md、OPERATIONS.md、カリキュラム、制作計画、原稿対応表、LOG の原稿16ファイル・台帳・検証索引を照合した。直前の公開確認版は docs/pdf-clarity/LOG.pdf（blob 4a91a50c4f129280fd8fab9f18755f3dfb51a7e0、35頁）。今回の改訂でサイトのPDFは変更していない。
- [先行開発](https://github.com/HaWkoods/tokuron/commit/56e838b8a068f8efbac128c9ba5b7bbfd1ece928) → [全15回の改訂](https://github.com/HaWkoods/tokuron/commit/29bbb6815f1b7c1187b95e9776742ce224be743f) → [同じ式での真偽の比較・構文木の補足を含む組版対象](https://github.com/HaWkoods/tokuron/tree/ec5995653b85ebcbadcb84fda4d24cd9e1916742/lectures/LOG) → [同期後の台帳](https://github.com/HaWkoods/tokuron/blob/867682263d30220d9ee293fd17b97096a999e861/registry/knowledge/LOG.json)。main.tex の blob は 5df8a9afe6af86491af7322a5f8a275e66d19fa2。分割原稿の版は台帳の source_files を併用する。

## 主な改訂と根拠

| 範囲 | 用語の導入と論証の点検 |
| --- | --- |
| 1.1–1.10 | 集合と論理の定義1.3、定義3.2、公理3.4から、条件を満たす対象全体を部分集合で表した。定理1.3は部分集合の閉性として定式化し、強い帰納法（集合と論理 系2.9）で示した。命題1.4では二写像が一致する式全体を実際に取る。定義1.7では含意記号の出現と評価値を同じ式で比較した。 |
| 2.1–5.9 | 充足不能、反例、空の仮定、節、制限した評価の延長、規則の前提と適用条件、仮定の解消、木の高さ、有限支持集合を明記。系5.8は命題3.4を用いて文脈を縮めた導出の存在を保証する。 |
| 6.1–6.9 | 項数、非論理記号、項と部分項、原子式、作用域を導入。6.4の定数は項数0として帰納法の基底に含める。6.5は原子式も論理式であることを生成規則に明記。6.6での帰納法は式の木だけをたどる。6.9で一項関係記号と第1回のメタ言語の述語を区別した。 |
| 7.1–8.15 | 変数名と個々の出現、最も内側の束縛、同時代入、捕獲、改名、開論理式と文、割当ての定義域、式集合の充足を明記した。8.8と8.10は割当て全体を量化して帰納する。 |
| 9.1–11.14 | 有限充足可能性、理論の完全性、式の同値と構造の初等同値を区別。固有変数条件とその役割、任意の仮定からの導出、言語の添字、新定数を加える際の保守性を明示した。 |
| 12.1–13.16 | 定義12.1は閉項による証人性を許す。定数という追加条件は12.4の構成、12.8、13.15で必要な箇所に限定した。13.7、13.10、13.16の「定数」を「閉項」に修正。例えば領域が0と1、唯一の定数が0、関数が両元を交換する場合、両元は閉項で表せるが1を指す定数はない。13.8では変数列・閉項列・割当て全体が帰納法の対象である。 |
| 14.1–15.21 | 開論理式を文にする操作の像と仮定の取り方、完全性定理と完全理論の区別、非標準モデル、初等拡大、元を式に記す略記、歩道と直径を補足した。 |

## 今回照合した資料

- 先行科目「集合と論理」（第1学期）の現行確認版と台帳。述語・強い帰納法・分出・包含、商集合、順序、可算性、選択公理、Zornの補題を参照。対象科目は第5学期。書式参考資料は冒頭の定義・問の配置だけを参照した。
- D. Marker, *An Invitation to Mathematical Logic*, GTM 301, 2024, corrected 2025。第1章 pp.5–9（補題1.4、定義1.5、1.7–1.9）、付録B pp.336–337（補題B.4）、第2章 pp.38–39（定理2.18–2.19）、第3章 pp.44–46（定義3.1と推論規則）、第4章 pp.54–57（補題4.3、定義4.4、定理4.8）、第5章 定理5.1・系5.2、第7章 演習7.38を確認。第1章の複雑さに関する帰納法を、本文の基本記号に合わせた。第3章の有限列と本講義の導出木、第4章の定数の商と本講義の閉項の商は区別した。旧稿の Schütte の対応は再判定していない。
- Lean v4.36.0、Mathlib [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib)。Data/Set/Defs.lean の Set.ofPred、Set.Mem、Set.ext を1.1・1.3に照合。ModelTheory/Syntax.lean の Term、BoundedFormula、subst、Formula、Sentence、Theory と Semantics.lean の Realize、項と式の realize_subst を第6–9回に照合。束縛変数を添字で扱う実装と本文の名前付き変数は表現が異なる。Satisfiability.lean の isSatisfiable_iff_isFinitelySatisfiable は超積による別証明。14.4では本講義内で得た完全性と導出の有限性を使う。ElementaryMaps.lean の isElementary_of_exists、elementaryDiagram、ofModelsElementaryDiagram を15.8、15.15、15.17に対応させた。
- [Lean開発稿](LOG-development.lean) に form_induction、form_closed、formFold、form_recursion、term_closed、bounded_closed と公理表示を追加。1.3–1.4は構文木での定式化、6.4は帰納法の部分、6.6は束縛変数を添字で持つ類例である。記号列の一意可読性や名前付き構文との対応、自然演繹の完全性の検証までは含まない。手元では lean、lake が見つからず、実行と公理依存の検査は未完。LOG用のLean実行ワークフローはない。

## 照合と組版

- 全16ファイルのblob、215件の原稿行・全TeX・種別・知識ID・講義別一覧を照合し、番号を維持した。本文149件、証明・解答78件、重複を除いて169件の変更。各回に例題と問がある。定義33、命題51、定理28、系14、例題39、問50。検索・検証索引の再生成後に scripts/update-indexes.py --check を実行し、差異は0件。明示的な番号参照の照合は、全ての意味依存の検査とは別である。
- 命題変数2個と偽を葉とし、含意の出現数が0から4までの構文木3,873個について、括弧付き記号列からの再構成と葉数を確認。出現変数上で一致する評価の対19,984件で真理値が一致した。有限例の確認であり、一般の主張の証明は本文にある。
- 手元で bash scripts/build-pdf.sh LOG を試みたところ、platex: command not found で停止した。数式の構文は別途確認。日本語を含むPDFの組版と検査には次の GitHub Actions の成果物を使った。
- [GitHub Actions 49749991259](https://github.com/HaWkoods/tokuron/actions/runs/49749991259) で LOG の current 版の組版に成功。成果物 lecture-LOG-current（ID 16976895091）の SHA-256 は `2028e18a02dd89330ffdb170f90c23072d9f0e8badd5a397232e9e2dc6d1d00a`。build-info.txt と照合した PDF は 401,842 バイト、blob `d5cacbbca6ea73b31a275cf91e1f61acf8694640`、SHA-256 は `3ce7a1999b1e88c78af70555f0482dac2f6e6bb9fc93cc9c63af57289213b908`。
- A4縦41頁。15回分のしおり、全215項目の種別と番号、全23フォントの埋込みを確認した。空白頁、用紙外のテキスト領域、欠字、未解決の参照、行や段のはみ出しの警告はなかった。欧文・数式フォントのサイズ代替の警告（最大1.14001pt）は残る。
- 全頁を画像で確認し、2–4頁を拡大して定義1.1の例、定理1.3の三条件と次頁の証明、命題1.4の適用例、例題1.5の構文木、定義1.7の計算を照合した。記号の欠落、図と本文の重なり、数式の切れは見当たらなかった。この検査は組版の確認であり、独立査読や形式検証は未完である。

## 項目別の記録

| 知識ID | 原稿行 | 今回の変更 |
| --- | --- | --- |
| LOG-D-1.1 | [4–14](../../lectures/LOG/01.tex#L4-L14) | 本文 |
| LOG-P-1.2 | [15–16](../../lectures/LOG/01.tex#L15-L16) | 本文・証明・解答 |
| LOG-T-1.3 | [17–24](../../lectures/LOG/01.tex#L17-L24) | 本文・証明・解答 |
| LOG-P-1.4 | [25–36](../../lectures/LOG/01.tex#L25-L36) | 本文・証明・解答 |
| LOG-W-1.5 | [37–50](../../lectures/LOG/01.tex#L37-L50) | 本文・証明・解答 |
| LOG-D-1.6 | [51–58](../../lectures/LOG/01.tex#L51-L58) | 本文 |
| LOG-D-1.7 | [59–71](../../lectures/LOG/01.tex#L59-L71) | 本文 |
| LOG-P-1.8 | [72–78](../../lectures/LOG/01.tex#L72-L78) | 本文 |
| LOG-D-1.9 | [79–79](../../lectures/LOG/01.tex#L79-L79) | 本文 |
| LOG-P-1.10 | [80–81](../../lectures/LOG/01.tex#L80-L81) | 本文・証明・解答 |
| LOG-Q-1.11 | [82–82](../../lectures/LOG/01.tex#L82-L82) | 変更なし |
| LOG-Q-1.12 | [83–83](../../lectures/LOG/01.tex#L83-L83) | 変更なし |
| LOG-Q-1.13 | [84–84](../../lectures/LOG/01.tex#L84-L84) | 変更なし |
| LOG-D-2.1 | [2–8](../../lectures/LOG/02.tex#L2-L8) | 本文 |
| LOG-P-2.2 | [9–15](../../lectures/LOG/02.tex#L9-L15) | 本文 |
| LOG-P-2.3 | [16–22](../../lectures/LOG/02.tex#L16-L22) | 本文 |
| LOG-W-2.4 | [23–24](../../lectures/LOG/02.tex#L23-L24) | 証明・解答 |
| LOG-D-2.5 | [25–27](../../lectures/LOG/02.tex#L25-L27) | 本文 |
| LOG-T-2.6 | [28–43](../../lectures/LOG/02.tex#L28-L43) | 証明・解答 |
| LOG-W-2.7 | [44–45](../../lectures/LOG/02.tex#L44-L45) | 証明・解答 |
| LOG-C-2.8 | [46–47](../../lectures/LOG/02.tex#L46-L47) | 変更なし |
| LOG-W-2.9 | [48–49](../../lectures/LOG/02.tex#L48-L49) | 変更なし |
| LOG-Q-2.10 | [50–50](../../lectures/LOG/02.tex#L50-L50) | 変更なし |
| LOG-Q-2.11 | [51–51](../../lectures/LOG/02.tex#L51-L51) | 変更なし |
| LOG-Q-2.12 | [52–52](../../lectures/LOG/02.tex#L52-L52) | 本文 |
| LOG-D-3.1 | [3–18](../../lectures/LOG/03.tex#L3-L18) | 本文 |
| LOG-W-3.2 | [19–28](../../lectures/LOG/03.tex#L19-L28) | 変更なし |
| LOG-P-3.3 | [29–30](../../lectures/LOG/03.tex#L29-L30) | 証明・解答 |
| LOG-P-3.4 | [31–32](../../lectures/LOG/03.tex#L31-L32) | 本文・証明・解答 |
| LOG-P-3.5 | [33–34](../../lectures/LOG/03.tex#L33-L34) | 本文 |
| LOG-P-3.6 | [35–36](../../lectures/LOG/03.tex#L35-L36) | 本文 |
| LOG-C-3.7 | [37–38](../../lectures/LOG/03.tex#L37-L38) | 本文 |
| LOG-P-3.8 | [39–40](../../lectures/LOG/03.tex#L39-L40) | 本文 |
| LOG-W-3.9 | [41–42](../../lectures/LOG/03.tex#L41-L42) | 本文 |
| LOG-Q-3.10 | [43–43](../../lectures/LOG/03.tex#L43-L43) | 本文 |
| LOG-Q-3.11 | [44–44](../../lectures/LOG/03.tex#L44-L44) | 本文 |
| LOG-Q-3.12 | [45–45](../../lectures/LOG/03.tex#L45-L45) | 本文 |
| LOG-T-4.1 | [2–3](../../lectures/LOG/04.tex#L2-L3) | 証明・解答 |
| LOG-D-4.2 | [4–8](../../lectures/LOG/04.tex#L4-L8) | 本文 |
| LOG-P-4.3 | [9–16](../../lectures/LOG/04.tex#L9-L16) | 本文 |
| LOG-T-4.4 | [17–19](../../lectures/LOG/04.tex#L17-L19) | 本文・証明・解答 |
| LOG-C-4.5 | [20–25](../../lectures/LOG/04.tex#L20-L25) | 本文・証明・解答 |
| LOG-W-4.6 | [26–27](../../lectures/LOG/04.tex#L26-L27) | 証明・解答 |
| LOG-P-4.7 | [28–29](../../lectures/LOG/04.tex#L28-L29) | 本文 |
| LOG-Q-4.8 | [30–30](../../lectures/LOG/04.tex#L30-L30) | 変更なし |
| LOG-Q-4.9 | [31–31](../../lectures/LOG/04.tex#L31-L31) | 変更なし |
| LOG-Q-4.10 | [32–32](../../lectures/LOG/04.tex#L32-L32) | 変更なし |
| LOG-D-5.1 | [3–3](../../lectures/LOG/05.tex#L3-L3) | 本文 |
| LOG-P-5.2 | [4–5](../../lectures/LOG/05.tex#L4-L5) | 変更なし |
| LOG-T-5.3 | [6–7](../../lectures/LOG/05.tex#L6-L7) | 本文・証明・解答 |
| LOG-P-5.4 | [8–16](../../lectures/LOG/05.tex#L8-L16) | 本文 |
| LOG-T-5.5 | [17–26](../../lectures/LOG/05.tex#L17-L26) | 本文・証明・解答 |
| LOG-T-5.6 | [27–28](../../lectures/LOG/05.tex#L27-L28) | 本文 |
| LOG-T-5.7 | [29–30](../../lectures/LOG/05.tex#L29-L30) | 変更なし |
| LOG-C-5.8 | [31–32](../../lectures/LOG/05.tex#L31-L32) | 本文・証明・解答 |
| LOG-W-5.9 | [33–34](../../lectures/LOG/05.tex#L33-L34) | 証明・解答 |
| LOG-Q-5.10 | [35–35](../../lectures/LOG/05.tex#L35-L35) | 変更なし |
| LOG-Q-5.11 | [36–36](../../lectures/LOG/05.tex#L36-L36) | 変更なし |
| LOG-Q-5.12 | [37–37](../../lectures/LOG/05.tex#L37-L37) | 変更なし |
| LOG-D-6.1 | [3–7](../../lectures/LOG/06.tex#L3-L7) | 本文 |
| LOG-W-6.2 | [8–9](../../lectures/LOG/06.tex#L8-L9) | 本文・証明・解答 |
| LOG-D-6.3 | [10–15](../../lectures/LOG/06.tex#L10-L15) | 本文 |
| LOG-P-6.4 | [16–27](../../lectures/LOG/06.tex#L16-L27) | 本文・証明・解答 |
| LOG-D-6.5 | [28–36](../../lectures/LOG/06.tex#L28-L36) | 本文 |
| LOG-P-6.6 | [37–43](../../lectures/LOG/06.tex#L37-L43) | 本文・証明・解答 |
| LOG-W-6.7 | [44–51](../../lectures/LOG/06.tex#L44-L51) | 証明・解答 |
| LOG-P-6.8 | [52–53](../../lectures/LOG/06.tex#L52-L53) | 証明・解答 |
| LOG-W-6.9 | [54–55](../../lectures/LOG/06.tex#L54-L55) | 本文・証明・解答 |
| LOG-Q-6.10 | [56–56](../../lectures/LOG/06.tex#L56-L56) | 本文 |
| LOG-Q-6.11 | [57–57](../../lectures/LOG/06.tex#L57-L57) | 変更なし |
| LOG-Q-6.12 | [58–58](../../lectures/LOG/06.tex#L58-L58) | 変更なし |
| LOG-D-7.1 | [2–12](../../lectures/LOG/07.tex#L2-L12) | 本文 |
| LOG-W-7.2 | [13–14](../../lectures/LOG/07.tex#L13-L14) | 本文 |
| LOG-D-7.3 | [15–20](../../lectures/LOG/07.tex#L15-L20) | 本文 |
| LOG-P-7.4 | [21–22](../../lectures/LOG/07.tex#L21-L22) | 変更なし |
| LOG-W-7.5 | [23–24](../../lectures/LOG/07.tex#L23-L24) | 本文 |
| LOG-D-7.6 | [25–25](../../lectures/LOG/07.tex#L25-L25) | 本文 |
| LOG-W-7.7 | [26–27](../../lectures/LOG/07.tex#L26-L27) | 本文・証明・解答 |
| LOG-D-7.8 | [28–28](../../lectures/LOG/07.tex#L28-L28) | 本文 |
| LOG-P-7.9 | [29–31](../../lectures/LOG/07.tex#L29-L31) | 本文・証明・解答 |
| LOG-P-7.10 | [32–40](../../lectures/LOG/07.tex#L32-L40) | 本文 |
| LOG-W-7.11 | [41–42](../../lectures/LOG/07.tex#L41-L42) | 証明・解答 |
| LOG-Q-7.12 | [43–43](../../lectures/LOG/07.tex#L43-L43) | 本文 |
| LOG-Q-7.13 | [44–44](../../lectures/LOG/07.tex#L44-L44) | 本文 |
| LOG-Q-7.14 | [45–45](../../lectures/LOG/07.tex#L45-L45) | 本文 |
| LOG-D-8.1 | [2–7](../../lectures/LOG/08.tex#L2-L7) | 本文 |
| LOG-W-8.2 | [8–9](../../lectures/LOG/08.tex#L8-L9) | 証明・解答 |
| LOG-D-8.3 | [10–15](../../lectures/LOG/08.tex#L10-L15) | 本文 |
| LOG-P-8.4 | [16–17](../../lectures/LOG/08.tex#L16-L17) | 変更なし |
| LOG-T-8.5 | [18–23](../../lectures/LOG/08.tex#L18-L23) | 本文 |
| LOG-D-8.6 | [24–35](../../lectures/LOG/08.tex#L24-L35) | 本文 |
| LOG-P-8.7 | [36–37](../../lectures/LOG/08.tex#L36-L37) | 本文 |
| LOG-T-8.8 | [38–42](../../lectures/LOG/08.tex#L38-L42) | 本文・証明・解答 |
| LOG-C-8.9 | [43–44](../../lectures/LOG/08.tex#L43-L44) | 本文 |
| LOG-T-8.10 | [45–59](../../lectures/LOG/08.tex#L45-L59) | 本文・証明・解答 |
| LOG-C-8.11 | [60–66](../../lectures/LOG/08.tex#L60-L66) | 証明・解答 |
| LOG-W-8.12 | [67–68](../../lectures/LOG/08.tex#L67-L68) | 本文 |
| LOG-Q-8.13 | [69–69](../../lectures/LOG/08.tex#L69-L69) | 本文 |
| LOG-Q-8.14 | [70–70](../../lectures/LOG/08.tex#L70-L70) | 本文 |
| LOG-Q-8.15 | [71–71](../../lectures/LOG/08.tex#L71-L71) | 本文 |
| LOG-D-9.1 | [2–6](../../lectures/LOG/09.tex#L2-L6) | 本文 |
| LOG-W-9.2 | [7–14](../../lectures/LOG/09.tex#L7-L14) | 本文・証明・解答 |
| LOG-P-9.3 | [15–16](../../lectures/LOG/09.tex#L15-L16) | 変更なし |
| LOG-D-9.4 | [17–17](../../lectures/LOG/09.tex#L17-L17) | 本文 |
| LOG-P-9.5 | [18–19](../../lectures/LOG/09.tex#L18-L19) | 本文 |
| LOG-D-9.6 | [20–25](../../lectures/LOG/09.tex#L20-L25) | 本文 |
| LOG-T-9.7 | [26–34](../../lectures/LOG/09.tex#L26-L34) | 本文 |
| LOG-D-9.8 | [35–35](../../lectures/LOG/09.tex#L35-L35) | 本文 |
| LOG-P-9.9 | [36–37](../../lectures/LOG/09.tex#L36-L37) | 本文・証明・解答 |
| LOG-D-9.10 | [38–44](../../lectures/LOG/09.tex#L38-L44) | 本文 |
| LOG-P-9.11 | [45–46](../../lectures/LOG/09.tex#L45-L46) | 本文・証明・解答 |
| LOG-W-9.12 | [47–48](../../lectures/LOG/09.tex#L47-L48) | 本文 |
| LOG-Q-9.13 | [49–49](../../lectures/LOG/09.tex#L49-L49) | 変更なし |
| LOG-Q-9.14 | [50–50](../../lectures/LOG/09.tex#L50-L50) | 変更なし |
| LOG-Q-9.15 | [51–51](../../lectures/LOG/09.tex#L51-L51) | 本文 |
| LOG-D-9.16 | [55–59](../../lectures/LOG/09.tex#L55-L59) | 本文 |
| LOG-T-9.17 | [60–66](../../lectures/LOG/09.tex#L60-L66) | 本文 |
| LOG-P-9.18 | [67–72](../../lectures/LOG/09.tex#L67-L72) | 本文・証明・解答 |
| LOG-T-9.19 | [73–85](../../lectures/LOG/09.tex#L73-L85) | 証明・解答 |
| LOG-W-9.20 | [86–94](../../lectures/LOG/09.tex#L86-L94) | 本文 |
| LOG-Q-9.21 | [95–95](../../lectures/LOG/09.tex#L95-L95) | 変更なし |
| LOG-Q-9.22 | [96–96](../../lectures/LOG/09.tex#L96-L96) | 変更なし |
| LOG-D-10.1 | [3–18](../../lectures/LOG/10.tex#L3-L18) | 本文 |
| LOG-D-10.2 | [19–19](../../lectures/LOG/10.tex#L19-L19) | 本文 |
| LOG-P-10.3 | [20–26](../../lectures/LOG/10.tex#L20-L26) | 変更なし |
| LOG-P-10.4 | [27–28](../../lectures/LOG/10.tex#L27-L28) | 本文 |
| LOG-W-10.5 | [29–30](../../lectures/LOG/10.tex#L29-L30) | 本文・証明・解答 |
| LOG-P-10.6 | [31–32](../../lectures/LOG/10.tex#L31-L32) | 本文 |
| LOG-P-10.7 | [33–38](../../lectures/LOG/10.tex#L33-L38) | 本文・証明・解答 |
| LOG-P-10.8 | [39–40](../../lectures/LOG/10.tex#L39-L40) | 本文・証明・解答 |
| LOG-P-10.9 | [41–42](../../lectures/LOG/10.tex#L41-L42) | 本文 |
| LOG-W-10.10 | [43–50](../../lectures/LOG/10.tex#L43-L50) | 本文・証明・解答 |
| LOG-Q-10.11 | [51–51](../../lectures/LOG/10.tex#L51-L51) | 本文 |
| LOG-Q-10.12 | [52–52](../../lectures/LOG/10.tex#L52-L52) | 本文 |
| LOG-Q-10.13 | [53–53](../../lectures/LOG/10.tex#L53-L53) | 本文 |
| LOG-W-10.14 | [55–66](../../lectures/LOG/10.tex#L55-L66) | 本文・証明・解答 |
| LOG-W-10.15 | [67–73](../../lectures/LOG/10.tex#L67-L73) | 本文・証明・解答 |
| LOG-T-11.1 | [2–18](../../lectures/LOG/11.tex#L2-L18) | 本文・証明・解答 |
| LOG-D-11.2 | [19–19](../../lectures/LOG/11.tex#L19-L19) | 本文 |
| LOG-C-11.3 | [20–21](../../lectures/LOG/11.tex#L20-L21) | 変更なし |
| LOG-P-11.4 | [22–27](../../lectures/LOG/11.tex#L22-L27) | 変更なし |
| LOG-P-11.5 | [28–29](../../lectures/LOG/11.tex#L28-L29) | 本文・証明・解答 |
| LOG-C-11.6 | [30–31](../../lectures/LOG/11.tex#L30-L31) | 変更なし |
| LOG-W-11.7 | [32–36](../../lectures/LOG/11.tex#L32-L36) | 本文・証明・解答 |
| LOG-P-11.8 | [37–40](../../lectures/LOG/11.tex#L37-L40) | 本文・証明・解答 |
| LOG-T-11.9 | [41–46](../../lectures/LOG/11.tex#L41-L46) | 本文 |
| LOG-W-11.10 | [47–48](../../lectures/LOG/11.tex#L47-L48) | 本文・証明・解答 |
| LOG-Q-11.11 | [49–49](../../lectures/LOG/11.tex#L49-L49) | 本文 |
| LOG-Q-11.12 | [50–50](../../lectures/LOG/11.tex#L50-L50) | 本文 |
| LOG-Q-11.13 | [51–51](../../lectures/LOG/11.tex#L51-L51) | 変更なし |
| LOG-W-11.14 | [53–62](../../lectures/LOG/11.tex#L53-L62) | 本文 |
| LOG-D-12.1 | [3–7](../../lectures/LOG/12.tex#L3-L7) | 本文 |
| LOG-P-12.2 | [8–17](../../lectures/LOG/12.tex#L8-L17) | 本文・証明・解答 |
| LOG-P-12.3 | [18–24](../../lectures/LOG/12.tex#L18-L24) | 本文・証明・解答 |
| LOG-T-12.4 | [25–32](../../lectures/LOG/12.tex#L25-L32) | 本文・証明・解答 |
| LOG-W-12.5 | [33–34](../../lectures/LOG/12.tex#L33-L34) | 証明・解答 |
| LOG-T-12.6 | [35–36](../../lectures/LOG/12.tex#L35-L36) | 変更なし |
| LOG-P-12.7 | [37–45](../../lectures/LOG/12.tex#L37-L45) | 本文・証明・解答 |
| LOG-C-12.8 | [46–47](../../lectures/LOG/12.tex#L46-L47) | 本文・証明・解答 |
| LOG-Q-12.9 | [48–48](../../lectures/LOG/12.tex#L48-L48) | 変更なし |
| LOG-Q-12.10 | [49–49](../../lectures/LOG/12.tex#L49-L49) | 変更なし |
| LOG-Q-12.11 | [50–50](../../lectures/LOG/12.tex#L50-L50) | 本文 |
| LOG-W-12.12 | [53–54](../../lectures/LOG/12.tex#L53-L54) | 証明・解答 |
| LOG-P-12.13 | [56–62](../../lectures/LOG/12.tex#L56-L62) | 本文 |
| LOG-W-12.14 | [63–74](../../lectures/LOG/12.tex#L63-L74) | 本文・証明・解答 |
| LOG-D-13.1 | [3–7](../../lectures/LOG/13.tex#L3-L7) | 本文 |
| LOG-P-13.2 | [8–13](../../lectures/LOG/13.tex#L8-L13) | 本文 |
| LOG-D-13.3 | [14–23](../../lectures/LOG/13.tex#L14-L23) | 本文 |
| LOG-P-13.4 | [24–25](../../lectures/LOG/13.tex#L24-L25) | 変更なし |
| LOG-W-13.5 | [26–27](../../lectures/LOG/13.tex#L26-L27) | 本文 |
| LOG-P-13.6 | [28–40](../../lectures/LOG/13.tex#L28-L40) | 本文・証明・解答 |
| LOG-P-13.7 | [41–45](../../lectures/LOG/13.tex#L41-L45) | 本文・証明・解答 |
| LOG-T-13.8 | [46–70](../../lectures/LOG/13.tex#L46-L70) | 本文・証明・解答 |
| LOG-C-13.9 | [71–76](../../lectures/LOG/13.tex#L71-L76) | 変更なし |
| LOG-W-13.10 | [77–78](../../lectures/LOG/13.tex#L77-L78) | 本文・証明・解答 |
| LOG-P-13.11 | [79–80](../../lectures/LOG/13.tex#L79-L80) | 証明・解答 |
| LOG-Q-13.12 | [81–81](../../lectures/LOG/13.tex#L81-L81) | 本文 |
| LOG-Q-13.13 | [82–82](../../lectures/LOG/13.tex#L82-L82) | 本文 |
| LOG-Q-13.14 | [83–83](../../lectures/LOG/13.tex#L83-L83) | 変更なし |
| LOG-P-13.15 | [85–86](../../lectures/LOG/13.tex#L85-L86) | 本文・証明・解答 |
| LOG-W-13.16 | [87–88](../../lectures/LOG/13.tex#L87-L88) | 本文・証明・解答 |
| LOG-T-14.1 | [2–8](../../lectures/LOG/14.tex#L2-L8) | 変更なし |
| LOG-T-14.2 | [9–22](../../lectures/LOG/14.tex#L9-L22) | 証明・解答 |
| LOG-C-14.3 | [23–35](../../lectures/LOG/14.tex#L23-L35) | 本文・証明・解答 |
| LOG-T-14.4 | [36–37](../../lectures/LOG/14.tex#L36-L37) | 本文 |
| LOG-C-14.5 | [38–39](../../lectures/LOG/14.tex#L38-L39) | 本文 |
| LOG-C-14.6 | [40–41](../../lectures/LOG/14.tex#L40-L41) | 証明・解答 |
| LOG-W-14.7 | [42–47](../../lectures/LOG/14.tex#L42-L47) | 本文・証明・解答 |
| LOG-P-14.8 | [48–50](../../lectures/LOG/14.tex#L48-L50) | 本文・証明・解答 |
| LOG-Q-14.9 | [51–51](../../lectures/LOG/14.tex#L51-L51) | 変更なし |
| LOG-Q-14.10 | [52–52](../../lectures/LOG/14.tex#L52-L52) | 変更なし |
| LOG-Q-14.11 | [53–53](../../lectures/LOG/14.tex#L53-L53) | 変更なし |
| LOG-W-14.12 | [55–72](../../lectures/LOG/14.tex#L55-L72) | 本文・証明・解答 |
| LOG-Q-14.13 | [73–73](../../lectures/LOG/14.tex#L73-L73) | 本文 |
| LOG-T-15.1 | [2–7](../../lectures/LOG/15.tex#L2-L7) | 本文 |
| LOG-C-15.2 | [8–9](../../lectures/LOG/15.tex#L8-L9) | 本文 |
| LOG-W-15.3 | [10–11](../../lectures/LOG/15.tex#L10-L11) | 変更なし |
| LOG-T-15.4 | [12–17](../../lectures/LOG/15.tex#L12-L17) | 証明・解答 |
| LOG-W-15.5 | [18–23](../../lectures/LOG/15.tex#L18-L23) | 本文・証明・解答 |
| LOG-D-15.6 | [24–28](../../lectures/LOG/15.tex#L24-L28) | 本文 |
| LOG-P-15.7 | [29–30](../../lectures/LOG/15.tex#L29-L30) | 本文・証明・解答 |
| LOG-T-15.8 | [31–41](../../lectures/LOG/15.tex#L31-L41) | 本文・証明・解答 |
| LOG-T-15.9 | [42–50](../../lectures/LOG/15.tex#L42-L50) | 証明・解答 |
| LOG-W-15.10 | [51–54](../../lectures/LOG/15.tex#L51-L54) | 本文・証明・解答 |
| LOG-P-15.11 | [55–62](../../lectures/LOG/15.tex#L55-L62) | 本文・証明・解答 |
| LOG-Q-15.12 | [63–63](../../lectures/LOG/15.tex#L63-L63) | 変更なし |
| LOG-Q-15.13 | [64–64](../../lectures/LOG/15.tex#L64-L64) | 本文 |
| LOG-Q-15.14 | [65–65](../../lectures/LOG/15.tex#L65-L65) | 変更なし |
| LOG-D-15.15 | [68–73](../../lectures/LOG/15.tex#L68-L73) | 本文 |
| LOG-P-15.16 | [74–75](../../lectures/LOG/15.tex#L74-L75) | 本文・証明・解答 |
| LOG-T-15.17 | [76–85](../../lectures/LOG/15.tex#L76-L85) | 本文・証明・解答 |
| LOG-T-15.18 | [86–94](../../lectures/LOG/15.tex#L86-L94) | 本文・証明・解答 |
| LOG-W-15.19 | [95–96](../../lectures/LOG/15.tex#L95-L96) | 変更なし |
| LOG-Q-15.20 | [97–97](../../lectures/LOG/15.tex#L97-L97) | 変更なし |
| LOG-Q-15.21 | [98–98](../../lectures/LOG/15.tex#L98-L98) | 変更なし |
