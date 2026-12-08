# RING 参考資料と形式化基礎 001（2026-12-09）

## Google Drive
取得したPDFの実本文をpdftotextで抽出し、以下を確認した。著作権のある原本・非公開共有リンクは保存しない。
- Serge Lang, Undergraduate Algebra, 3rd ed., Springer, 2005. Ch. III §§1–4 (pp.83–104)、Ch. IV §§1–3,5–7 (pp.105–128,136–158)、Ch. V §§4–7 (pp.192–213)を基本参照範囲とする。今回実際に確認したのは目次、Ch. IV §6 pp.143–145 の命題6.1・定理6.2（gcdを生成イデアルから得る、PIDの昇鎖停止による因数分解）および Ch. V §7 pp.210–211 の定理7.1–7.2冒頭（巡回加群、消去元、素冪成分分解）。Langはprimeの語を既約性に用いる箇所がある。本稿はprime=素元、irreducible=既約元を区別する。
- Serge Lang, Algebra, revised 3rd ed., Springer, 2002. Ch. III §7 pp.146–148、特に定理7.3（有限生成加群のねじれ部分と自由部分への分裂、ねじれなし商の自由性の証明冒頭）を確認。第13・15回の証明方針に採用。体の場合を含め基底数一意性を扱う。
- M. F. Atiyah, I. G. Macdonald, Introduction to Commutative Algebra, Addison-Wesley, 1969. Ch.1 pp.2–4（命題1.1,1.2、定理1.3、系1.4,1.5）の本文：イデアル対応、剰余環、体の特徴づけ、極大イデアルの存在。Ch.2 pp.22–23（完全列、命題2.9の証明）を確認。第2〜4・12回の骨格に採用。可換環に限るという仮定を維持し、非可換環の両側イデアルの場合は別に論証する。未精読の節は今後該当主張の制作時に取得したPDFから照合する。

## Mathlibの固定版（実ソース）
Lean leanprover/lean4:v4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。lean-toolchain blob 00f848359b1cdaf7c12cd6b7acc5b4364752e154 確認。
|主題|Mathlib/ 以下の固定ソース・blob・行|採用方針|
|---|---|---|
|剰余環と素・極大イデアル|RingTheory/Ideal/Quotient/Basic.lean 75a3a6969b886703cf0d2509203cecbeb189c13e L74–99,150–169|eq_zero_iff_dvd, isDomain_iff_prime, maximal_ideal_iff_isField_quotient。剰余類代表元の積、零類の判定、逆元を用いる証明を本文では群論・AMから構成。|
|環の準同型定理・CRT|RingTheory/Ideal/Quotient/Operations.lean 76c3e23e7677d22ea6ca1ea08cff7fe5a07a7522 L66–117,286–294,324–329|quotientKerEquivRange, quotientKerEquivOfSurjective, quotientInfEquivQuotientProd, quotientMulEquivQuotientProd。原稿のCRTはまず二つの互いに素なイデアルに対し1の分解で全射性を証明する。|
|Euclid整域→PID→UFD|RingTheory/PrincipalIdealDomain.lean 80c5e8c2dd0b0320f1a9206f4a264a4bd4459f57 L89–101,129–141,256–264,287–302,369–371|主イデアルの生成元による整除、Euclid関係の極小元と余り、既約と素の同値。Langの昇鎖停止の証明を採用し一般Noether理論は導入しない。|
|Gaussの補題|RingTheory/Polynomial/GaussLemma.lean 5648c320cd6b1481529910eb24ed887eda09570c L114–129,136–138,146–155,235–260,296–310|IsPrimitive.irreducible_iff_irreducible_map_fraction_map はGCD整域を含む一般定理。本文ではUFD上で内容を定義し原始多項式の積・分母払いを直接証明する。単なる名称一致でなく実際の仮定（原始性・商体）を守る。|
|PID上の自由性|LinearAlgebra/FreeModule/PID.lean 88848449b79f40895a96a8f7d20e3cbe01f40940 L277–299,320–360,370–373|Submodule.nonempty_basis_of_pid, Module.basisOfFiniteTypeTorsionFree', Module.free_iff_isTorsionFree。有限生成の仮定とねじれなし条件を明記。|
|対角表示|同上 L380–394,451–477,488–517|Submodule.exists_smith_normal_form_of_le と Basis.SmithNormalForm の本体は包含の対角表示を提供する。構造体のフィールドには対角要素の整除順序が含まれないため、整除鎖・不変因子一意性を別の数学的・形式的主張として扱う。|

## 先行形式化
RING-development.lean は上記の剰余環・準同型定理・CRT・PID・自由部分加群を再利用する開発コード。原稿全体の形式化・実行・公理監査は未完了。ローカルにはleanコマンドがないため、固定版を用いたGitHub Actions診断を設定する。初回の定理宣言群のみ対象。数学的な意味照合・独立査読・PDFは今後の工程。

## 診断001・追加形式化（2026-12-09）
run 48099779535 / job 147595604513 のログ確認。12宣言中11件の公理依存は propext, Classical.choice, Quot.sound のみ。quotient_field_iff_maximal は Ideal.maximal_ideal_iff_isField_quotient が未知の定数（sorryAx発生）となり診断失敗。固定ソース Basic.lean L163–169 は namespace Ideal.Quotient 内にあるので修正。追加で Ideal/Maximal.lean 32bd6d53fb3a1693ae9130e9a34ac21c7efe743a L79–89、Polynomial/Content.lean 65f3fc05f0b45f5c01697e8d3e62441e9628c570 L42–68,212–240,318以降、GaussLemma.lean L257–280、FreeModule/PID.lean L372–373 を確認。極大イデアル、monicの原始性、商体への既約性移行、自由性の同値を開発コードに追加した。再診断結果は未確認。

## 初稿の作成と再診断（2026-12-09）
- run 48100407617 / job 147597906264 の実ログ確認。固定開発版 blob edf61f5b8c127473088bc34640750e4f11948e48、exit 0、16宣言全て propext, Classical.choice, Quot.sound のみ。初回の名前空間エラーは解消。原稿全件の形式化成功ではない。
- Google Driveの3冊の本文を再精読。Lang Undergraduate Algebra Ch. IV §5 pp.136–138（係数還元、原始多項式の積、分母払い）、§6 pp.143–145（Bézout等式・PID→UFD）、Algebra Ch. III §7 pp.147–151（有限生成ねじれなし加群、分母払いによる自由性、分裂、素冪成分）、Atiyah–Macdonald Ch.1 pp.1–11（イデアルの対応・CRT、根基、Jacobson根基、問2の単元・冪零元・零因子・原始性）、Ch.2 pp.22–24（完全列と両側Hom）を実本文から確認。各著作の文章を転載せず本講義の順序に再構成。
- 原稿ではAMの係数イデアル原始性とMathlib IsPrimitive（全定数因子が単元）の意味を区別。一般可換環の原始性、UFD上のGaussの補題、内容積公式を順に証明する。Euclid整域の原稿の定義は自然数値の除法関数を用いる初等的な形でありMathlibのクラスとの厳密な同値性は未照合。PID一般で最大主イデアルを選ぶBézout操作によるSmith標準形の存在と小行列式イデアルによる一意性は独自再構成。既存Mathlibの対角表示とは区別し、整除鎖の検証は未完了。構造定理の一意性は自由階数と素冪層の次元から証明。作用素の表示行列XI-Aの余核を明示的に構成する。
