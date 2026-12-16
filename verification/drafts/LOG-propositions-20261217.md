# 数理論理学　第3稿　命題・論理式・証明の改訂（2026年12月17日）

[LOG.pdf](https://github.com/HaWkoods/tokuron/blob/749f667bd38d55fbd49b11041426b75f6c3e155a/build/LOG.pdf) は全15回、A4縦49頁の改訂確認版。第1回から第15回の結びまで同じ例を追い、式と、その読み方と、式について数学で証明する命題の関係を解説した。本文の通読と検討に使える段階。全項目の形式検証と独立査読は未完。ユーザーの指示により改訂確認版として公開。正式完成判定は保留。

## 2026年12月17日のサイト掲載

[学部数学カリキュラムの数理論理学](https://hawkoods.github.io/tokuron/#LOG) から [第3稿](https://hawkoods.github.io/tokuron/pdf-clarity/LOG-rev3.pdf) を閲覧・ダウンロードできるようにした。掲載先は `docs/pdf-clarity/LOG-rev3.pdf`。第3稿の組版・点検後に原稿やPDFの変更はない。[掲載前の台帳](https://github.com/HaWkoods/tokuron/blob/d6a36955b8bca0cf162143005c2343af0265646e/registry/knowledge/LOG.json) の218件を維持した。[12月15日版](../../docs/pdf-clarity/LOG.pdf) と [第2稿](../../docs/pdf-revised/LOG.pdf) は既存のURLを保ち、校正画面でも版ごとに選択できる。

## 読み方と主張の点検

| 頁 | 対象 | 本文で確認できること |
| --- | --- | --- |
| 2–3 | 第1回の前提、定義1.1、命題1.2 | 普段の数学での真偽を出発点とし、命題、対象を指定すると命題になる条件、対象言語、メタ言語、メタ理論を導入した。見出しの「命題」は記号列の一意可読性という数学的主張を指す。式の性質を条件と部分集合で説明した。 |
| 5–6 | 定義1.7、命題1.14、例題1.15、定義2.1 | 読み方は各命題変数に何を言わせるかを指定する。評価は真理値を記録する。式に現れる変数の上で双方が整合するとき、評価値が1であることと読み下した命題の同値を構造帰納法で示した。同じ式で、読み下した命題が偽でも含意記号の出現は真となる。 |
| 8–13 | 定義3.1、定理4.1、例題4.11 | 判断、導出木、木の存在を主張する命題、全評価にわたる主張を区別した。背理法の規則を調べるためにメタ理論でどの推論を認めているかを明記した。証明可能性を一文字で表したときに失われる情報を問う。 |
| 13–20 | 第5–7回 | 否定したのが木の存在か、式集合への所属か、どの変数が束縛されるかを明示した。述語と、それを表すために言語に加える関係記号の使い分けを述べた。 |
| 21–24 | 第8回、定義9.1 | 同じ記号で表す二つの等号と二つの含意を、充足の定義の左右で読み分けた。自由変数の割当てから独立な文でも、構造を変えれば真偽は変わり得る。非負整数全体と二元集合による例を空理論の二つの反例に使った。 |
| 26–39 | 定義9.10、第10–13回 | 理論の完全性、規則の適用条件、仮定を満たす割当て、置換、証人となる閉項、項モデルでの真と文の所属の関係を見直した。 |
| 41–43 | 定理14.2と直後の補足、例題14.7、例題14.12 | 完全性定理で全ての言語・理論・文にわたり主張する同値を日本語で書いた。各添字についての導出の存在から、対象言語での全称文の導出は直ちには得られない。 |
| 45、49 | 例題15.5、結び | 自然数の構造とその言語を区別した。冒頭の命題、文の形についての主張、指定した構造での真偽、完全性定理を同じ例から読み直した。 |

## 版と検証範囲

- [着手時の原稿](https://github.com/HaWkoods/tokuron/tree/7576b1492aebf5a756dd440a80834c752b8b6a90/lectures/LOG) は45頁版（main.tex の blob `df078a2824c9c9fe96c54384a7824036adbba533`）。着手時の[台帳](https://github.com/HaWkoods/tokuron/blob/7576b1492aebf5a756dd440a80834c752b8b6a90/registry/knowledge/LOG.json) は blob `c523b69283f66bb330bd94dfb31e4ecd397fc5dd` で、さらに前の main.tex（`5df8a9afe6af86491af7322a5f8a275e66d19fa2`）に対応していた。下表ではこの二つとの差分を分けた。
- [先行するLean開発稿](https://github.com/HaWkoods/tokuron/commit/3d382c51e32045de2a93555933361ebbd288adb6)、[原稿改訂](https://github.com/HaWkoods/tokuron/commit/180dc61a88b6d02c85cc24bd7c457fdf9b143802)、[最終組版の原稿16ファイル](https://github.com/HaWkoods/tokuron/tree/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG) の順に保存した。main.tex の blob は `3bb56cf91ab9f5ec886d15a4e3679efac1c523ef`。分割した各回の blob と行は[台帳](../../registry/knowledge/LOG.json)に保存。組版時のコミットで16ファイルを照合した。
- 既存215項目の番号とIDを維持し、命題1.14、例題1.15、例題4.11を追加。計218項目（定義33、命題52、定理28、系14、例題41、問50）。135項目に証明または例題の解答がある。全15回に例題と問がある。問は未解答として扱う。
- 直前の原稿の番号付き項目では29件を変更し、186件を維持。別に冒頭・各回の導入・定理14.2の証明直後・結びなど11区画を記録した。14.2直後の解説と図式は証明から切り分けた。名称のない6項目に検索用の短い名称を付け、本文の見出しと区別した。
- 全ID、種別、本文と証明・解答、原稿行、講義回ごとの一覧、先行科目の学期を照合した。番号を記した参照は166箇所（例題14.12の図式の11箇所を含む）。冒頭の命題1.2は予告。参照先の確認と、暗黙の依存も含む数学的な査読とは区別する。scripts/update-indexes.py で対象科目の索引を再生成し、LOGに限定した --check で差異ゼロを確認。全科目一括の検査は行っていない。

## 参照した資料

- 先行科目「集合と論理」（第1学期）の[確認版](https://github.com/HaWkoods/tokuron/blob/7576b1492aebf5a756dd440a80834c752b8b6a90/lectures/SET/preview.tex) と台帳を照合した。主な箇所は定義1.1・1.3、命題1.2・1.4・2.2、系2.9、定義3.2、公理3.4、定義6.1・6.3・9.3、系13.4、定理14.5。数理論理学は第5学期。組版は指定の書式参考資料の冒頭を参照した。
- D. Marker, *An Invitation to Mathematical Logic*, GTM 301, Springer, 2024 (corrected 2025)。序論、第1章 pp.4–10（補題1.4、定義1.5・1.7・1.9、注意1.10）、第3章の定義3.1、定理3.14・定義3.15、第4章冒頭の定理4.1を確認。構造・割当て・充足、証明の有限性と完全性を照合した。原典の証明列と講義の自然演繹の木を分けて扱う。前稿の全参考文献を再査読したものではない。
- [固定版Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib) では Data/Set/Defs.lean の Set.Mem、Set.ofPred、Set.ext と、ModelTheory/Basic.lean の Language と Structure、Syntax.lean の Term、BoundedFormula、Formula、Sentence、Theory、Semantics.lean の Realize と量化・二項関係の簡約、Satisfiability.lean のコンパクト性を参照した。添字で束縛変数を管理する実装と本文の名前を使う表記は区別した。

## 形式検証と有限例

- [実行記録](https://github.com/HaWkoods/tokuron/actions/runs/49854947557)、[公理依存の抜粋](LOG-propositions-lean-20261217.txt)。Lean 4.36.0、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。LOG-development.lean と LOG-henkin-revision-development.lean を別々に実行し、ともに終了コード0。ファイルのSHA-256を照合した。公理表示は77件、異なる宣言名76個（semantic_compactness が両ファイルにある）。今回追加した表示は13件。依存は propext、Classical.choice、Quot.sound の範囲で、表示に sorryAx はない。旧ファイルの実行前コメントと過去の未実行記録は当時の状態を述べる。
- [命題1.14と関連例](https://github.com/HaWkoods/tokuron/blob/3d382c51e32045de2a93555933361ebbd288adb6/verification/drafts/LOG-development.lean#L586-L627) は木に対する reading と holds_iff_reading を使う。本文の偽の命題「0=1」に対応して Lean では False を用いた。二重否定と構文上の区別、恒等式の導出と妥当性、一つの評価で真でも恒真とは限らない例も実行した。[例題8.12](https://github.com/HaWkoods/tokuron/blob/3d382c51e32045de2a93555933361ebbd288adb6/verification/drafts/LOG-development.lean#L633-L675) では Mathlib の一つの閉文を Nat と Fin 2 で解釈した。例題の量化を逆順にした文まで機械検証したという意味ではない。
- 命題変数2個と偽を葉とし、含意記号0–4個の木3,873個について、読み方の真偽の組と評価の組を独立に列挙した。出現する変数上で一致する19,984組で命題1.14の左右が一致した。例題14.7では二元集合上の定数2通り、関数4通り、述語4通りの計32通りを調べた。仮定を満たす12通りでは定数から関数で到達できる元が全て述語を満たし、うち4通りでは全称文が偽になる。本文の反例を含む。有限例の検算は一般の証明と区別した。
- 未完の作業は、記号列と木の対応、名前付き構文の変数条件、独自の一階自然演繹全体とHenkin構成による完全性の形式検証、各IDとLean宣言の意味の照合、全証明の独立査読。Mathlibの超積によるコンパクト性の検証は本文のHenkin構成の検証を兼ねない。台帳の候補名は部分的な対応先も含む。

## PDF検査

- ローカルで bash scripts/build-pdf.sh LOG を試行し、platex が見つからず停止した。[GitHub Actions](https://github.com/HaWkoods/tokuron/actions/runs/49858192869) の同一手順で pLaTeX と dvipdfmx による組版に成功。成果物 lecture-LOG-current（ID 17026329476）は SHA-256 `02fb57cf83d3c403b6209ac83c7c5fbc6ee405e70a7e761434945483f61167d7`。build-info.txt の入力コミット、原稿とPDFのblobを照合した。
- PDFは 460,212 バイト、blob `f5196ee3e0f1f0021a7ad283465c6b03e3803442`、SHA-256 `8c2e9333062798f80c13cc2d5ad44958c4835b7a4ef5726ee984f76535872efc`。全49頁を画像で確認した。特に2–3、6、9、11、13、22–24、41–43、49頁で記号、図式、例と解答、本文の流れを拡大確認。全頁A4縦、しおり15件、23フォント全て埋込み。最終ログに未解決参照、欠字、はみ出し、フォントサイズ代替の警告はない。空白頁・用紙外の文字領域は検出されなかった。
- 見出しの書体と番号で全218件の順序が台帳と一致した。別途テキスト抽出では行頭の参照「命題5.4」「例題8.12」「命題12.7」も拾うため、3件を本文参照と確認した。確認版PDFを revision/log-propositions-20261217 の build/ に保存し、GitHubから取得し直したバイト列が一致した。前の確認版 docs/pdf-clarity/LOG.pdf（35頁、blob `4a91a50c4f129280fd8fab9f18755f3dfb51a7e0`）は維持した。

## 項目ごとの照合

頁は見出しのある頁。原稿との差は直前の45頁版との比較で、改行・連続空白を正規化した。旧台帳との差には前稿で未反映の変更と検索用名称の整備も含む。「維持」は当該部分を改稿しなかったという意味であり、独立査読の判定ではない。

| 知識ID | 頁 | 原稿行 | 直前の原稿との差 | 旧台帳との差 |
| --- | ---: | --- | --- | --- |
| LOG-D-1.1 | 2 | [16–28](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/01.tex#L16-L28) | 本文 | 本文 |
| LOG-P-1.2 | 3 | [29–30](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/01.tex#L29-L30) | 維持 | 維持 |
| LOG-T-1.3 | 3 | [31–38](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/01.tex#L31-L38) | 維持 | 本文 |
| LOG-P-1.4 | 4 | [39–50](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/01.tex#L39-L50) | 維持 | 本文・証明・解答 |
| LOG-W-1.5 | 4 | [51–64](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/01.tex#L51-L64) | 維持 | 本文 |
| LOG-D-1.6 | 4 | [65–72](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/01.tex#L65-L72) | 維持 | 本文 |
| LOG-D-1.7 | 5 | [73–85](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/01.tex#L73-L85) | 本文 | 本文 |
| LOG-P-1.8 | 5 | [86–92](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/01.tex#L86-L92) | 証明・解答 | 証明・解答 |
| LOG-D-1.9 | 5 | [93–93](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/01.tex#L93-L93) | 維持 | 本文 |
| LOG-P-1.10 | 5 | [94–95](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/01.tex#L94-L95) | 維持 | 本文・証明・解答 |
| LOG-Q-1.11 | 5 | [96–96](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/01.tex#L96-L96) | 維持 | 維持 |
| LOG-Q-1.12 | 5 | [97–97](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/01.tex#L97-L97) | 維持 | 見出し・本文 |
| LOG-Q-1.13 | 6 | [98–98](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/01.tex#L98-L98) | 維持 | 見出し・本文 |
| LOG-P-1.14 | 6 | [100–110](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/01.tex#L100-L110) | 新規 | 新規 |
| LOG-W-1.15 | 6 | [111–112](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/01.tex#L111-L112) | 新規 | 新規 |
| LOG-D-2.1 | 6 | [2–13](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/02.tex#L2-L13) | 本文 | 本文 |
| LOG-P-2.2 | 7 | [14–20](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/02.tex#L14-L20) | 維持 | 証明・解答 |
| LOG-P-2.3 | 7 | [21–27](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/02.tex#L21-L27) | 維持 | 証明・解答 |
| LOG-W-2.4 | 7 | [28–29](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/02.tex#L28-L29) | 維持 | 本文・証明・解答 |
| LOG-D-2.5 | 7 | [30–32](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/02.tex#L30-L32) | 本文 | 本文 |
| LOG-T-2.6 | 7 | [33–48](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/02.tex#L33-L48) | 維持 | 証明・解答 |
| LOG-W-2.7 | 8 | [49–50](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/02.tex#L49-L50) | 証明・解答 | 本文・証明・解答 |
| LOG-C-2.8 | 8 | [51–52](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/02.tex#L51-L52) | 維持 | 本文・証明・解答 |
| LOG-W-2.9 | 8 | [53–54](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/02.tex#L53-L54) | 維持 | 証明・解答 |
| LOG-Q-2.10 | 8 | [55–55](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/02.tex#L55-L55) | 維持 | 維持 |
| LOG-Q-2.11 | 8 | [56–56](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/02.tex#L56-L56) | 維持 | 維持 |
| LOG-Q-2.12 | 8 | [57–57](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/02.tex#L57-L57) | 維持 | 維持 |
| LOG-D-3.1 | 8 | [3–28](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/03.tex#L3-L28) | 本文 | 本文 |
| LOG-W-3.2 | 9 | [29–38](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/03.tex#L29-L38) | 維持 | 証明・解答 |
| LOG-P-3.3 | 9 | [39–40](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/03.tex#L39-L40) | 維持 | 証明・解答 |
| LOG-P-3.4 | 9 | [41–48](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/03.tex#L41-L48) | 維持 | 証明・解答 |
| LOG-P-3.5 | 10 | [49–50](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/03.tex#L49-L50) | 維持 | 証明・解答 |
| LOG-P-3.6 | 10 | [51–52](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/03.tex#L51-L52) | 維持 | 証明・解答 |
| LOG-C-3.7 | 10 | [53–54](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/03.tex#L53-L54) | 維持 | 維持 |
| LOG-P-3.8 | 10 | [55–56](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/03.tex#L55-L56) | 維持 | 証明・解答 |
| LOG-W-3.9 | 10 | [57–58](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/03.tex#L57-L58) | 維持 | 本文・証明・解答 |
| LOG-Q-3.10 | 10 | [59–59](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/03.tex#L59-L59) | 維持 | 維持 |
| LOG-Q-3.11 | 10 | [60–60](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/03.tex#L60-L60) | 維持 | 維持 |
| LOG-Q-3.12 | 10 | [61–61](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/03.tex#L61-L61) | 維持 | 維持 |
| LOG-T-4.1 | 11 | [5–6](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/04.tex#L5-L6) | 証明・解答 | 証明・解答 |
| LOG-D-4.2 | 11 | [7–11](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/04.tex#L7-L11) | 維持 | 本文 |
| LOG-P-4.3 | 11 | [12–19](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/04.tex#L12-L19) | 維持 | 証明・解答 |
| LOG-T-4.4 | 12 | [20–26](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/04.tex#L20-L26) | 維持 | 証明・解答 |
| LOG-C-4.5 | 12 | [27–32](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/04.tex#L27-L32) | 維持 | 証明・解答 |
| LOG-W-4.6 | 12 | [33–34](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/04.tex#L33-L34) | 維持 | 本文・証明・解答 |
| LOG-P-4.7 | 12 | [35–36](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/04.tex#L35-L36) | 維持 | 証明・解答 |
| LOG-Q-4.8 | 12 | [37–37](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/04.tex#L37-L37) | 維持 | 維持 |
| LOG-Q-4.9 | 12 | [38–38](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/04.tex#L38-L38) | 維持 | 見出し・本文 |
| LOG-Q-4.10 | 12 | [39–39](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/04.tex#L39-L39) | 維持 | 維持 |
| LOG-W-4.11 | 13 | [42–45](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/04.tex#L42-L45) | 新規 | 新規 |
| LOG-D-5.1 | 13 | [3–3](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/05.tex#L3-L3) | 維持 | 本文 |
| LOG-P-5.2 | 13 | [4–5](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/05.tex#L4-L5) | 維持 | 証明・解答 |
| LOG-T-5.3 | 13 | [6–15](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/05.tex#L6-L15) | 維持 | 証明・解答 |
| LOG-P-5.4 | 14 | [16–24](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/05.tex#L16-L24) | 証明・解答 | 本文・証明・解答 |
| LOG-T-5.5 | 14 | [25–34](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/05.tex#L25-L34) | 証明・解答 | 本文・証明・解答 |
| LOG-T-5.6 | 14 | [35–36](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/05.tex#L35-L36) | 維持 | 証明・解答 |
| LOG-T-5.7 | 14 | [37–38](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/05.tex#L37-L38) | 維持 | 本文・証明・解答 |
| LOG-C-5.8 | 15 | [39–40](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/05.tex#L39-L40) | 維持 | 証明・解答 |
| LOG-W-5.9 | 15 | [41–44](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/05.tex#L41-L44) | 維持 | 本文・証明・解答 |
| LOG-Q-5.10 | 15 | [45–45](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/05.tex#L45-L45) | 維持 | 見出し・本文 |
| LOG-Q-5.11 | 15 | [46–46](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/05.tex#L46-L46) | 維持 | 維持 |
| LOG-Q-5.12 | 15 | [47–47](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/05.tex#L47-L47) | 維持 | 見出し・本文 |
| LOG-D-6.1 | 15 | [3–7](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/06.tex#L3-L7) | 維持 | 本文 |
| LOG-W-6.2 | 16 | [8–9](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/06.tex#L8-L9) | 維持 | 本文 |
| LOG-D-6.3 | 16 | [10–15](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/06.tex#L10-L15) | 維持 | 本文 |
| LOG-P-6.4 | 16 | [16–27](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/06.tex#L16-L27) | 維持 | 証明・解答 |
| LOG-D-6.5 | 16 | [28–36](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/06.tex#L28-L36) | 維持 | 本文 |
| LOG-P-6.6 | 17 | [37–43](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/06.tex#L37-L43) | 維持 | 維持 |
| LOG-W-6.7 | 17 | [44–51](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/06.tex#L44-L51) | 証明・解答 | 本文・証明・解答 |
| LOG-P-6.8 | 17 | [52–53](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/06.tex#L52-L53) | 維持 | 本文・証明・解答 |
| LOG-W-6.9 | 18 | [54–55](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/06.tex#L54-L55) | 証明・解答 | 証明・解答 |
| LOG-Q-6.10 | 18 | [56–56](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/06.tex#L56-L56) | 維持 | 維持 |
| LOG-Q-6.11 | 18 | [57–57](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/06.tex#L57-L57) | 見出し・本文 | 見出し・本文 |
| LOG-Q-6.12 | 18 | [58–58](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/06.tex#L58-L58) | 維持 | 維持 |
| LOG-D-7.1 | 18 | [2–14](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/07.tex#L2-L14) | 本文 | 本文 |
| LOG-W-7.2 | 19 | [15–16](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/07.tex#L15-L16) | 維持 | 維持 |
| LOG-D-7.3 | 19 | [17–22](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/07.tex#L17-L22) | 維持 | 維持 |
| LOG-P-7.4 | 19 | [23–24](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/07.tex#L23-L24) | 維持 | 証明・解答 |
| LOG-W-7.5 | 19 | [25–26](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/07.tex#L25-L26) | 維持 | 本文 |
| LOG-D-7.6 | 19 | [27–27](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/07.tex#L27-L27) | 維持 | 維持 |
| LOG-W-7.7 | 19 | [28–29](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/07.tex#L28-L29) | 維持 | 本文 |
| LOG-D-7.8 | 19 | [30–30](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/07.tex#L30-L30) | 維持 | 本文 |
| LOG-P-7.9 | 20 | [31–33](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/07.tex#L31-L33) | 維持 | 証明・解答 |
| LOG-P-7.10 | 20 | [34–42](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/07.tex#L34-L42) | 維持 | 証明・解答 |
| LOG-W-7.11 | 20 | [43–44](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/07.tex#L43-L44) | 維持 | 本文・証明・解答 |
| LOG-Q-7.12 | 20 | [45–45](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/07.tex#L45-L45) | 維持 | 維持 |
| LOG-Q-7.13 | 20 | [46–46](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/07.tex#L46-L46) | 維持 | 見出し |
| LOG-Q-7.14 | 20 | [47–47](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/07.tex#L47-L47) | 維持 | 見出し |
| LOG-D-8.1 | 21 | [2–7](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/08.tex#L2-L7) | 本文 | 本文 |
| LOG-W-8.2 | 21 | [8–9](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/08.tex#L8-L9) | 維持 | 本文・証明・解答 |
| LOG-D-8.3 | 21 | [10–16](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/08.tex#L10-L16) | 維持 | 本文 |
| LOG-P-8.4 | 21 | [17–18](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/08.tex#L17-L18) | 維持 | 証明・解答 |
| LOG-T-8.5 | 21 | [19–24](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/08.tex#L19-L24) | 維持 | 本文・証明・解答 |
| LOG-D-8.6 | 22 | [25–40](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/08.tex#L25-L40) | 本文 | 本文 |
| LOG-P-8.7 | 22 | [41–42](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/08.tex#L41-L42) | 証明・解答 | 証明・解答 |
| LOG-T-8.8 | 22 | [43–47](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/08.tex#L43-L47) | 維持 | 証明・解答 |
| LOG-C-8.9 | 22 | [48–49](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/08.tex#L48-L49) | 本文 | 見出し・本文・証明・解答 |
| LOG-T-8.10 | 23 | [50–64](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/08.tex#L50-L64) | 維持 | 証明・解答 |
| LOG-C-8.11 | 23 | [65–71](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/08.tex#L65-L71) | 維持 | 本文 |
| LOG-W-8.12 | 23 | [72–89](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/08.tex#L72-L89) | 見出し・本文・証明・解答 | 見出し・本文・証明・解答 |
| LOG-Q-8.13 | 24 | [90–90](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/08.tex#L90-L90) | 維持 | 見出し |
| LOG-Q-8.14 | 24 | [91–91](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/08.tex#L91-L91) | 維持 | 見出し・本文 |
| LOG-Q-8.15 | 24 | [92–92](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/08.tex#L92-L92) | 維持 | 見出し・本文 |
| LOG-D-9.1 | 24 | [2–16](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L2-L16) | 本文 | 本文 |
| LOG-W-9.2 | 24 | [17–24](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L17-L24) | 維持 | 本文 |
| LOG-P-9.3 | 25 | [25–26](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L25-L26) | 維持 | 証明・解答 |
| LOG-D-9.4 | 25 | [27–27](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L27-L27) | 維持 | 維持 |
| LOG-P-9.5 | 25 | [28–29](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L28-L29) | 維持 | 証明・解答 |
| LOG-D-9.6 | 25 | [30–35](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L30-L35) | 維持 | 本文 |
| LOG-T-9.7 | 25 | [36–44](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L36-L44) | 維持 | 証明・解答 |
| LOG-D-9.8 | 25 | [45–45](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L45-L45) | 維持 | 維持 |
| LOG-P-9.9 | 26 | [46–47](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L46-L47) | 維持 | 本文 |
| LOG-D-9.10 | 26 | [48–54](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L48-L54) | 本文 | 本文 |
| LOG-P-9.11 | 26 | [55–56](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L55-L56) | 維持 | 見出し・本文 |
| LOG-W-9.12 | 26 | [57–58](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L57-L58) | 維持 | 本文・証明・解答 |
| LOG-Q-9.13 | 26 | [59–59](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L59-L59) | 維持 | 維持 |
| LOG-Q-9.14 | 26 | [60–60](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L60-L60) | 維持 | 維持 |
| LOG-Q-9.15 | 26 | [61–64](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L61-L64) | 維持 | 見出し・本文 |
| LOG-D-9.16 | 26 | [65–69](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L65-L69) | 維持 | 本文 |
| LOG-T-9.17 | 27 | [70–76](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L70-L76) | 維持 | 証明・解答 |
| LOG-P-9.18 | 27 | [77–82](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L77-L82) | 維持 | 維持 |
| LOG-T-9.19 | 27 | [83–95](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L83-L95) | 維持 | 証明・解答 |
| LOG-W-9.20 | 28 | [96–104](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L96-L104) | 維持 | 本文 |
| LOG-Q-9.21 | 28 | [105–105](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L105-L105) | 維持 | 維持 |
| LOG-Q-9.22 | 28 | [106–106](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/09.tex#L106-L106) | 維持 | 維持 |
| LOG-D-10.1 | 28 | [3–18](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/10.tex#L3-L18) | 本文 | 本文 |
| LOG-D-10.2 | 29 | [19–19](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/10.tex#L19-L19) | 維持 | 本文 |
| LOG-P-10.3 | 29 | [20–26](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/10.tex#L20-L26) | 維持 | 証明・解答 |
| LOG-P-10.4 | 29 | [27–28](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/10.tex#L27-L28) | 維持 | 証明・解答 |
| LOG-W-10.5 | 29 | [29–30](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/10.tex#L29-L30) | 維持 | 本文 |
| LOG-P-10.6 | 29 | [31–32](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/10.tex#L31-L32) | 維持 | 証明・解答 |
| LOG-P-10.7 | 29 | [33–38](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/10.tex#L33-L38) | 維持 | 証明・解答 |
| LOG-P-10.8 | 30 | [39–40](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/10.tex#L39-L40) | 維持 | 証明・解答 |
| LOG-P-10.9 | 30 | [41–46](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/10.tex#L41-L46) | 維持 | 本文・証明・解答 |
| LOG-W-10.10 | 30 | [47–54](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/10.tex#L47-L54) | 維持 | 本文・証明・解答 |
| LOG-Q-10.11 | 30 | [55–55](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/10.tex#L55-L55) | 維持 | 維持 |
| LOG-Q-10.12 | 30 | [56–56](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/10.tex#L56-L56) | 維持 | 維持 |
| LOG-Q-10.13 | 30 | [57–57](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/10.tex#L57-L57) | 維持 | 維持 |
| LOG-W-10.14 | 30 | [59–70](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/10.tex#L59-L70) | 維持 | 本文 |
| LOG-W-10.15 | 31 | [71–77](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/10.tex#L71-L77) | 維持 | 証明・解答 |
| LOG-T-11.1 | 31 | [2–18](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/11.tex#L2-L18) | 本文 | 本文・証明・解答 |
| LOG-D-11.2 | 31 | [19–19](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/11.tex#L19-L19) | 維持 | 維持 |
| LOG-C-11.3 | 31 | [20–21](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/11.tex#L20-L21) | 維持 | 見出し・本文・証明・解答 |
| LOG-P-11.4 | 32 | [22–27](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/11.tex#L22-L27) | 維持 | 本文 |
| LOG-P-11.5 | 32 | [28–29](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/11.tex#L28-L29) | 維持 | 証明・解答 |
| LOG-C-11.6 | 32 | [30–31](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/11.tex#L30-L31) | 証明・解答 | 見出し・証明・解答 |
| LOG-W-11.7 | 32 | [32–36](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/11.tex#L32-L36) | 維持 | 証明・解答 |
| LOG-P-11.8 | 32 | [37–40](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/11.tex#L37-L40) | 維持 | 証明・解答 |
| LOG-T-11.9 | 33 | [41–46](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/11.tex#L41-L46) | 維持 | 証明・解答 |
| LOG-W-11.10 | 33 | [47–48](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/11.tex#L47-L48) | 維持 | 証明・解答 |
| LOG-Q-11.11 | 33 | [49–49](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/11.tex#L49-L49) | 維持 | 維持 |
| LOG-Q-11.12 | 33 | [50–50](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/11.tex#L50-L50) | 維持 | 維持 |
| LOG-Q-11.13 | 33 | [51–51](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/11.tex#L51-L51) | 維持 | 維持 |
| LOG-W-11.14 | 33 | [53–62](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/11.tex#L53-L62) | 維持 | 維持 |
| LOG-D-12.1 | 34 | [3–7](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/12.tex#L3-L7) | 本文 | 本文 |
| LOG-P-12.2 | 34 | [8–17](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/12.tex#L8-L17) | 証明・解答 | 証明・解答 |
| LOG-P-12.3 | 34 | [18–24](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/12.tex#L18-L24) | 維持 | 証明・解答 |
| LOG-T-12.4 | 35 | [25–32](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/12.tex#L25-L32) | 維持 | 証明・解答 |
| LOG-W-12.5 | 35 | [33–38](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/12.tex#L33-L38) | 維持 | 本文・証明・解答 |
| LOG-T-12.6 | 35 | [39–40](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/12.tex#L39-L40) | 維持 | 証明・解答 |
| LOG-P-12.7 | 36 | [41–49](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/12.tex#L41-L49) | 維持 | 証明・解答 |
| LOG-C-12.8 | 36 | [50–51](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/12.tex#L50-L51) | 維持 | 証明・解答 |
| LOG-Q-12.9 | 36 | [52–52](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/12.tex#L52-L52) | 維持 | 見出し・本文 |
| LOG-Q-12.10 | 36 | [53–53](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/12.tex#L53-L53) | 維持 | 見出し・本文 |
| LOG-Q-12.11 | 36 | [54–54](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/12.tex#L54-L54) | 維持 | 維持 |
| LOG-W-12.12 | 36 | [57–58](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/12.tex#L57-L58) | 維持 | 本文 |
| LOG-P-12.13 | 36 | [60–66](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/12.tex#L60-L66) | 維持 | 維持 |
| LOG-W-12.14 | 37 | [67–78](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/12.tex#L67-L78) | 維持 | 本文 |
| LOG-D-13.1 | 37 | [3–7](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/13.tex#L3-L7) | 維持 | 維持 |
| LOG-P-13.2 | 37 | [8–13](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/13.tex#L8-L13) | 維持 | 見出し・証明・解答 |
| LOG-D-13.3 | 38 | [14–23](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/13.tex#L14-L23) | 維持 | 本文 |
| LOG-P-13.4 | 38 | [24–25](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/13.tex#L24-L25) | 維持 | 見出し・本文 |
| LOG-W-13.5 | 38 | [26–27](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/13.tex#L26-L27) | 維持 | 本文 |
| LOG-P-13.6 | 38 | [28–40](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/13.tex#L28-L40) | 維持 | 本文・証明・解答 |
| LOG-P-13.7 | 38 | [41–45](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/13.tex#L41-L45) | 維持 | 証明・解答 |
| LOG-T-13.8 | 39 | [46–70](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/13.tex#L46-L70) | 維持 | 本文・証明・解答 |
| LOG-C-13.9 | 39 | [71–76](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/13.tex#L71-L76) | 本文 | 本文・証明・解答 |
| LOG-W-13.10 | 39 | [77–78](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/13.tex#L77-L78) | 維持 | 本文 |
| LOG-P-13.11 | 40 | [79–80](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/13.tex#L79-L80) | 維持 | 証明・解答 |
| LOG-Q-13.12 | 40 | [81–81](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/13.tex#L81-L81) | 維持 | 見出し |
| LOG-Q-13.13 | 40 | [82–82](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/13.tex#L82-L82) | 維持 | 維持 |
| LOG-Q-13.14 | 40 | [83–83](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/13.tex#L83-L83) | 維持 | 維持 |
| LOG-P-13.15 | 40 | [85–86](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/13.tex#L85-L86) | 維持 | 証明・解答 |
| LOG-W-13.16 | 40 | [87–88](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/13.tex#L87-L88) | 維持 | 本文 |
| LOG-T-14.1 | 40 | [2–8](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/14.tex#L2-L8) | 維持 | 証明・解答 |
| LOG-T-14.2 | 41 | [9–13](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/14.tex#L9-L13) | 維持 | 証明・解答 |
| LOG-C-14.3 | 41 | [32–44](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/14.tex#L32-L44) | 維持 | 本文・証明・解答 |
| LOG-T-14.4 | 42 | [45–46](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/14.tex#L45-L46) | 維持 | 証明・解答 |
| LOG-C-14.5 | 42 | [47–48](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/14.tex#L47-L48) | 維持 | 証明・解答 |
| LOG-C-14.6 | 42 | [49–50](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/14.tex#L49-L50) | 維持 | 本文・証明・解答 |
| LOG-W-14.7 | 42 | [51–58](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/14.tex#L51-L58) | 証明・解答 | 本文・証明・解答 |
| LOG-P-14.8 | 42 | [59–61](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/14.tex#L59-L61) | 維持 | 証明・解答 |
| LOG-Q-14.9 | 43 | [62–62](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/14.tex#L62-L62) | 維持 | 見出し・本文 |
| LOG-Q-14.10 | 43 | [63–63](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/14.tex#L63-L63) | 維持 | 見出し・本文 |
| LOG-Q-14.11 | 43 | [64–64](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/14.tex#L64-L64) | 維持 | 見出し・本文 |
| LOG-W-14.12 | 43 | [66–83](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/14.tex#L66-L83) | 維持 | 見出し・本文・証明・解答 |
| LOG-Q-14.13 | 43 | [84–84](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/14.tex#L84-L84) | 維持 | 維持 |
| LOG-T-15.1 | 44 | [2–7](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L2-L7) | 維持 | 証明・解答 |
| LOG-C-15.2 | 44 | [8–9](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L8-L9) | 維持 | 証明・解答 |
| LOG-W-15.3 | 44 | [10–11](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L10-L11) | 維持 | 本文・証明・解答 |
| LOG-T-15.4 | 44 | [12–17](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L12-L17) | 維持 | 証明・解答 |
| LOG-W-15.5 | 45 | [18–23](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L18-L23) | 本文 | 本文・証明・解答 |
| LOG-D-15.6 | 45 | [24–28](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L24-L28) | 維持 | 本文 |
| LOG-P-15.7 | 45 | [29–30](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L29-L30) | 維持 | 本文・証明・解答 |
| LOG-T-15.8 | 45 | [31–41](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L31-L41) | 維持 | 証明・解答 |
| LOG-T-15.9 | 46 | [42–50](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L42-L50) | 維持 | 本文・証明・解答 |
| LOG-W-15.10 | 46 | [51–54](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L51-L54) | 維持 | 本文・証明・解答 |
| LOG-P-15.11 | 47 | [55–62](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L55-L62) | 維持 | 本文・証明・解答 |
| LOG-Q-15.12 | 47 | [63–63](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L63-L63) | 維持 | 見出し・本文 |
| LOG-Q-15.13 | 47 | [64–64](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L64-L64) | 維持 | 維持 |
| LOG-Q-15.14 | 47 | [65–67](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L65-L67) | 維持 | 見出し・本文 |
| LOG-D-15.15 | 47 | [68–73](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L68-L73) | 維持 | 維持 |
| LOG-P-15.16 | 48 | [74–75](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L74-L75) | 維持 | 本文・証明・解答 |
| LOG-T-15.17 | 48 | [76–85](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L76-L85) | 維持 | 維持 |
| LOG-T-15.18 | 48 | [86–94](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L86-L94) | 維持 | 本文・証明・解答 |
| LOG-W-15.19 | 49 | [95–96](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L95-L96) | 維持 | 本文 |
| LOG-Q-15.20 | 49 | [97–97](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L97-L97) | 維持 | 見出し・本文 |
| LOG-Q-15.21 | 49 | [98–98](https://github.com/HaWkoods/tokuron/blob/c3eee9f0d4a5f01837ac5e219f8638c920d30374/lectures/LOG/15.tex#L98-L98) | 維持 | 維持 |
