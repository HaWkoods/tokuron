import Mathlib

/- GRP verification candidate 012.
Source manuscript blob: 4d03664b0a2353e86e99dfd0d84c8af1e418d7ad
Knowledge registry blob: 54438c15ede377ad83f4093e29489e79767e2cfd
Revision after the 011 run (1 error, 1 sorryAx dependency, exit code 1); not verified. No Lean executable was available in the authoring environment.
Mathlib alternative proofs are allowed. Coverage is described in GRP-coverage.md.
-/
set_option maxErrors 300
set_option maxHeartbeats 800000
open scoped BigOperators DirectSum commutatorElement Matrix
open Subgroup MulAction
namespace Tokuron.GRP
noncomputable section
variable {G H : Type*} [Group G] [Group H]

-- GRP-D-1.1 群 [definition]
abbrev LectureGroup (G : Type*) := Group G
abbrev LectureAbelian (G : Type*) := CommGroup G
noncomputable abbrev groupOrder (G : Type*) := Nat.card G

-- GRP-P-1.2 単位元・逆元と消去律 [candidate]
theorem unit_unique (e : G) (h : ∀ a : G, e * a = a ∧ a * e = a) : e = 1 := by
  simpa using (h 1).1
theorem inverse_unique (a b : G) (h : a * b = 1) : b = a⁻¹ := by
  calc
    b = a⁻¹ * (a * b) := by group
    _ = a⁻¹ := by rw [h, mul_one]
theorem inverse_product (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := mul_inv_rev a b
theorem cancellation (a b c : G) :
    (a * b = a * c → b = c) ∧ (b * a = c * a → b = c) :=
  ⟨fun h => mul_left_cancel h, fun h => mul_right_cancel h⟩

-- GRP-P-1.3 整数冪 [candidate]
theorem integer_powers (a : G) (m n : ℤ) :
    a ^ m * a ^ n = a ^ (m + n) ∧ (a ^ m) ^ n = a ^ (m * n) :=
  ⟨(zpow_add a m n).symm, (zpow_mul a m n).symm⟩
theorem power_recursion (a : G) (n : ℕ) :
    a ^ (0 : ℕ) = 1 ∧ a ^ (n+1) = a ^ n * a ∧ a ^ (-(n : ℤ)) = (a ^ (n : ℤ))⁻¹ := by
  simp [pow_succ]

-- GRP-P-1.4 加法群・乗法群・置換群・一般線形群 [candidate]
def integer_group : AddCommGroup ℤ := inferInstance
def vector_group (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : AddCommGroup V := inferInstance
def field_units_group (K : Type*) [Field K] : CommGroup Kˣ := inferInstance
def permutation_group (X : Type*) : Group (Equiv.Perm X) := inferInstance
def matrix_group (K : Type*) [Field K] (n : ℕ) : Group (Matrix.GeneralLinearGroup (Fin n) K) := inferInstance
def linear_automorphism_group (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Group (V ≃ₗ[K] V) := inferInstance

-- GRP-W-1.5 非可換群の例 [partial]
-- Need lift the two matrices into GL₂ and verify determinant/invertibility.
theorem real_matrix_noncommute :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 1, 1] ≠
      (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 1; 0, 1] := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

-- GRP-D-2.1 部分群 [definition]
abbrev LectureSubgroup (G : Type*) [Group G] := Subgroup G

-- GRP-T-2.2 部分群判定法 [candidate]
theorem subgroup_criterion (S : Set G) :
    (∃ H : Subgroup G, (H : Set G) = S) ↔
      S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, a * b⁻¹ ∈ S := by
  constructor
  · rintro ⟨H,rfl⟩
    exact ⟨⟨1,H.one_mem⟩,fun a ha b hb => H.mul_mem ha (H.inv_mem hb)⟩
  · rintro ⟨⟨a,ha⟩,h⟩
    have h1 : (1 : G) ∈ S := by simpa using h a ha a ha
    have hi : ∀ b ∈ S, b⁻¹ ∈ S := fun b hb => by simpa using h 1 h1 b hb
    refine ⟨{ carrier := S, one_mem' := h1, inv_mem' := fun hb => hi _ hb,
              mul_mem' := fun hx hy => ?_ },rfl⟩
    simpa using h _ hx _ (hi _ hy)

-- GRP-D-2.3 生成部分群 [definition]
abbrev generated (S : Set G) := Subgroup.closure S
theorem generated_le_iff (S : Set G) (H : Subgroup G) :
    generated S ≤ H ↔ S ⊆ (H : Set G) := Subgroup.closure_le H

-- GRP-P-2.4 生成部分群の具体形 [partial]
-- Finite signed words representation still needs explicit bridge.
theorem subgroup_intersection {ι : Type*} (H : ι → Subgroup G) (g : G) :
    g ∈ (⨅ i, H i) ↔ ∀ i, g ∈ H i := by simp
theorem generated_as_intersection (S : Set G) :
    generated S = sInf {H : Subgroup G | S ⊆ (H : Set G)} := by
  apply le_antisymm
  · apply le_sInf
    intro H hH
    exact (Subgroup.closure_le H).mpr hH
  · exact sInf_le (show S ⊆ (Subgroup.closure S : Set G) from Subgroup.subset_closure)

-- GRP-D-2.5 中心と中心化群 [definition]
abbrev centerOf (G : Type*) [Group G] := Subgroup.center G
abbrev centralizerOf (S : Set G) := Subgroup.centralizer S

-- GRP-P-2.6 中心化群は部分群 [candidate]
theorem center_commutative (a b : Subgroup.center G) : a * b = b * a := by
  apply Subtype.ext
  exact Subgroup.mem_center_iff.mp b.property a.val
theorem centralizer_membership (S : Set G) (g : G) :
    g ∈ Subgroup.centralizer S ↔ ∀ s ∈ S, g * s = s * g := by
  simp [Subgroup.mem_centralizer_iff, eq_comm]

-- GRP-D-3.1 巡回群・元の位数 [definition]
abbrev generatedBy (a : G) := Subgroup.zpowers a
abbrev elementOrder (a : G) := orderOf a
abbrev LectureCyclic (G : Type*) [Group G] := IsCyclic G
theorem powers_membership (a g : G) :
    g ∈ generatedBy a ↔ ∃ n : ℤ, a ^ n = g := Iff.rfl

-- GRP-P-3.2 整数の部分群と Bézout の等式 [partial]
-- Nonnegative generator existence/uniqueness needs explicit formulation.
theorem integer_subgroup_cyclic (H : AddSubgroup ℤ) : IsAddCyclic H := H.isAddCyclic
theorem bezout_integer (m n : ℤ) :
    (Int.gcd m n : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
  exact Int.gcd_eq_gcd_ab m n

-- GRP-T-3.3 冪の一致条件 [candidate]
theorem zpow_eq_iff_order_dvd (a : G) (m n : ℤ) :
    a ^ m = a ^ n ↔ (orderOf a : ℤ) ∣ m - n :=
  orderOf_dvd_sub_iff_zpow_eq_zpow.symm
theorem cyclic_order (a : G) : Nat.card (Subgroup.zpowers a) = orderOf a := Nat.card_zpowers a
theorem infinite_order_powers (a : G) (ha : orderOf a = 0) :
    Function.Injective (fun n : ℤ => a ^ n) := by
  intro m n h
  have hd := (zpow_eq_iff_order_dvd a m n).mp h
  simpa [ha, sub_eq_zero] using hd

-- GRP-T-3.4 巡回群の部分群 [partial]
-- Existence proof uses exact? and has not been run.
theorem cyclic_subgroup [IsCyclic G] (H : Subgroup G) : IsCyclic H := inferInstance
theorem cyclic_subgroup_unique [IsCyclic G] [Finite G] (H K : Subgroup G)
    (h : Nat.card H = Nat.card K) : H = K := IsCyclic.subgroup_eq_iff_card_eq.mpr h
theorem cyclic_subgroup_exists [IsCyclic G] [Finite G] (d : ℕ)
    (hd : d ∣ Nat.card G) : ∃ H : Subgroup G, Nat.card H = d := by
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic G)
  have hgo : orderOf g ≠ 0 := by rw [hg]; exact Nat.card_pos.ne'
  have hdiv : d ∣ orderOf g := by rw [hg]; exact hd
  refine ⟨Subgroup.zpowers (g ^ (orderOf g / d)),?_⟩
  rw [Nat.card_zpowers,orderOf_pow_orderOf_div hgo hdiv]

-- GRP-C-3.5 冪の位数 [candidate]
theorem order_of_power (a : G) (k : ℕ) (ha : IsOfFinOrder a) :
    orderOf (a ^ k) = orderOf a / Nat.gcd (orderOf a) k := ha.orderOf_pow a k
theorem order_of_integer_power (a : G) (k : ℤ) (ha : IsOfFinOrder a) :
    orderOf (a ^ k) = orderOf a / Nat.gcd (orderOf a) k.natAbs := by
  rw [← orderOf_pow_natAbs]
  exact ha.orderOf_pow a k.natAbs

-- GRP-D-4.1 剰余類と指数 [definition]
def leftCosetSet (H : Subgroup G) (a : G) : Set G := {x | ∃ h ∈ H, a * h = x}
def rightCosetSet (H : Subgroup G) (a : G) : Set G := {x | ∃ h ∈ H, h * a = x}
noncomputable abbrev cosetIndex (H : Subgroup G) := H.index

-- GRP-P-4.2 剰余類分解 [partial]
-- Partition property still requires its own theorem.
theorem coset_membership_equiv (H : Subgroup G) (a x : G) :
    x ∈ leftCosetSet H a ↔ a⁻¹ * x ∈ H := by
  constructor
  · rintro ⟨h,hh,rfl⟩
    simpa using hh
  · intro hx
    exact ⟨a⁻¹*x,hx,by group⟩
theorem coset_equal_iff (H : Subgroup G) (a b : G) :
    leftCosetSet H a = leftCosetSet H b ↔ a⁻¹*b ∈ H := by
  constructor
  · intro h
    have hb : b ∈ leftCosetSet H b := ⟨1,H.one_mem,mul_one b⟩
    rw [← h] at hb
    exact (coset_membership_equiv H a b).mp hb
  · intro hab
    ext x
    rw [coset_membership_equiv,coset_membership_equiv]
    constructor
    · intro hx
      have hi := H.mul_mem (H.inv_mem hab) hx
      convert hi using 1 <;> group
    · intro hx
      have hi := H.mul_mem hab hx
      convert hi using 1 <;> group
noncomputable def coset_equiv (H : Subgroup G) (a : G) :
    H ≃ ↥(leftCosetSet H a) where
  toFun h := ⟨a*h,⟨h,h.property,rfl⟩⟩
  invFun x := ⟨a⁻¹*x,(coset_membership_equiv H a x).mp x.property⟩
  left_inv h := by ext; simp
  right_inv x := by ext; simp

-- GRP-T-4.3 Lagrange の定理 [candidate]
theorem lagrange (H : Subgroup G) [Finite G] :
    Nat.card G = H.index * Nat.card H ∧ Nat.card H ∣ Nat.card G := by
  refine ⟨H.index_mul_card.symm,?_⟩
  exact ⟨H.index,H.card_mul_index.symm⟩

-- GRP-C-4.4 有限群の元の位数 [candidate]
theorem element_order_divides [Finite G] (a : G) :
    orderOf a ∣ Nat.card G ∧ a ^ Nat.card G = 1 := by
  exact ⟨orderOf_dvd_natCard a,orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard a)⟩
theorem prime_order_cyclic [Finite G] (h : (Nat.card G).Prime) : IsCyclic G := by
  letI : Fact (Nat.card G).Prime := ⟨h⟩
  exact isCyclic_of_prime_card rfl

-- GRP-P-4.5 指数の乗法性 [candidate]
theorem index_multiplicative (K H : Subgroup G) (h : K ≤ H) :
    K.index = H.index * K.relIndex H := by
  rw [mul_comm]
  exact (Subgroup.relIndex_mul_index h).symm

-- GRP-D-5.1 正規部分群 [definition]
abbrev LectureNormal (N : Subgroup G) := N.Normal

-- GRP-P-5.2 正規性の判定 [partial]
-- Equality of left and right coset sets not yet stated.
theorem normal_conjugation (H : Subgroup G) :
    H.Normal ↔ ∀ g : G, ∀ x ∈ H, g*x*g⁻¹ ∈ H := by
  constructor
  · intro h g x hx
    exact h.conj_mem x hx g
  · intro h
    exact ⟨fun x hx g => h g x hx⟩
theorem normal_index_two (H : Subgroup G) (h : H.index = 2) : H.Normal := Subgroup.normal_of_index_eq_two h

-- GRP-T-5.3 商群の構成 [candidate]
def quotient_group (N : Subgroup G) [N.Normal] : Group (G ⧸ N) := inferInstance
theorem quotient_operations (N : Subgroup G) [N.Normal] (a b : G) :
    QuotientGroup.mk' N (a*b) = QuotientGroup.mk' N a * QuotientGroup.mk' N b ∧
    QuotientGroup.mk' N (1 : G) = 1 ∧
    QuotientGroup.mk' N a⁻¹ = (QuotientGroup.mk' N a)⁻¹ := by simp

-- GRP-P-5.4 中心による商 [candidate]
theorem center_normal : (Subgroup.center G).Normal := inferInstance
theorem cyclic_center_quotient_comm [IsCyclic (G ⧸ Subgroup.center G)] :
    IsMulCommutative G := isMulCommutative_of_isCyclic_quotient_center_self G

-- GRP-W-5.5 整数の合同類 [partial]
-- Explicit identification of quotient and class of 1 remains.
theorem zmod_cyclic (n : ℕ) : IsAddCyclic (ZMod n) := inferInstance
theorem zmod_card (n : ℕ) [NeZero n] : Nat.card (ZMod n) = n := by
  rw [Nat.card_eq_fintype_card,ZMod.card]

-- GRP-D-6.1 準同型・核・像 [definition]
abbrev LectureHom (G H : Type*) [Group G] [Group H] := G →* H
abbrev LectureIso (G H : Type*) [Group G] [Group H] := G ≃* H
abbrev homKernel (f : G →* H) := f.ker
abbrev homImage (f : G →* H) := f.range

-- GRP-P-6.2 準同型の基本性質 [candidate]
theorem hom_one_inv (f : G →* H) (a : G) :
    f 1 = 1 ∧ f a⁻¹ = (f a)⁻¹ := by simp
theorem hom_kernel_normal (f : G →* H) : f.ker.Normal := inferInstance
theorem hom_injective_iff (f : G →* H) : Function.Injective f ↔ f.ker = ⊥ := (MonoidHom.ker_eq_bot_iff f).symm
theorem inverse_iso_mul (e : G ≃* H) (a b : H) :
    e.symm (a*b) = e.symm a * e.symm b := map_mul e.symm a b

-- GRP-T-6.3 商群の普遍性 [candidate]
theorem quotient_universal (N : Subgroup G) [N.Normal] (f : G →* H) :
    N ≤ f.ker ↔ ∃! g : G ⧸ N →* H, g.comp (QuotientGroup.mk' N) = f := by
  constructor
  · intro h
    refine ⟨QuotientGroup.lift N f h, QuotientGroup.lift_comp_mk' N f h,?_⟩
    intro g hg
    apply QuotientGroup.monoidHom_ext
    rw [hg, QuotientGroup.lift_comp_mk']
  · rintro ⟨g,hg,_⟩ x hx
    have hq : QuotientGroup.mk' N x = 1 := by
      change x ∈ (QuotientGroup.mk' N).ker
      simpa [QuotientGroup.ker_mk'] using hx
    change f x = 1
    rw [← hg,MonoidHom.comp_apply,hq,map_one]

-- GRP-T-6.4 第一準同型定理 [candidate]
noncomputable def first_isomorphism (f : G →* H) :
    G ⧸ f.ker ≃* f.range := QuotientGroup.quotientKerEquivRange f

-- GRP-W-6.5 行列式準同型 [partial]
-- Need general field GL determinant, surjectivity and kernel SL quotient.
theorem determinant_multiplicative {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A*B).det = A.det * B.det := Matrix.det_mul A B

-- GRP-C-6.6 巡回群の同型分類 [candidate]
noncomputable def finite_cyclic_model [Finite G] [IsCyclic G] :
    Multiplicative (ZMod (Nat.card G)) ≃* G := zmodCyclicMulEquiv ‹IsCyclic G›
noncomputable def infinite_cyclic_model [IsCyclic G] [Infinite G] :
    Multiplicative ℤ ≃* G := intCyclicMulEquiv

-- GRP-T-7.1 部分群対応定理 [partial]
-- General surjection reverse composite and normality correspondence need bridge.
noncomputable def quotient_subgroup_correspondence (N : Subgroup G) [N.Normal] :
    Subgroup (G ⧸ N) ≃o Set.Ici N := QuotientGroup.comapMk'OrderIso N
theorem correspondence_map_comap (f : G →* H) (hf : Function.Surjective f) (L : Subgroup H) :
    (L.comap f).map f = L := Subgroup.map_comap_eq_self_of_surjective hf L

-- GRP-T-7.2 第二・第三準同型定理 [candidate]
-- Supremum/product identification still to be checked.
noncomputable def second_isomorphism (A N : Subgroup G) [N.Normal] :
    A ⧸ N.subgroupOf A ≃* (A ⊔ N : Subgroup G) ⧸ N.subgroupOf (A ⊔ N) :=
  QuotientGroup.quotientInfEquivProdNormalQuotient A N
noncomputable def third_isomorphism (N M : Subgroup G) [N.Normal] [M.Normal] (h : N ≤ M) :
    (G ⧸ N) ⧸ M.map (QuotientGroup.mk' N) ≃* G ⧸ M :=
  QuotientGroup.quotientQuotientEquivQuotient N M h

-- GRP-D-7.3 直積 [definition]
def product_group {ι : Type*} (A : ι → Type*) [∀ i, Group (A i)] :
    Group (∀ i, A i) := inferInstance
def product_projection {ι : Type*} (A : ι → Type*) [∀ i, Group (A i)] (i : ι) :
    (∀ j, A j) →* A i where
  toFun f := f i
  map_one' := rfl
  map_mul' _ _ := rfl

-- GRP-T-7.4 内部直積 [candidate]
noncomputable def internal_direct_product (A B : Subgroup G) [A.Normal] [B.Normal]
    (hi : A ⊓ B = ⊥) (hs : A ⊔ B = ⊤) : A × B ≃* G := by
  have hc : ∀ a : A, ∀ b : B, Commute (a : G) (b : G) := by
    intro a b
    have h : ⁅(a : G),(b : G)⁆ ∈ ⁅A,B⁆ := Subgroup.commutator_mem_commutator a.property b.property
    have hh : ⁅(a : G),(b : G)⁆ ∈ A ⊓ B := (Subgroup.commutator_le_inf (H₁ := A) (H₂ := B)) h
    rw [hi,Subgroup.mem_bot] at hh
    exact commutatorElement_eq_one_iff_commute.mp hh
  let f : A × B →* G :=
    { toFun := fun x => (x.1 : G) * (x.2 : G)
      map_one' := by simp
      map_mul' := by
        intro x y
        change ((x.1 : G) * (y.1 : G)) * ((x.2 : G) * (y.2 : G)) =
          ((x.1 : G) * (x.2 : G)) * ((y.1 : G) * (y.2 : G))
        calc
          ((x.1 : G) * (y.1 : G)) * ((x.2 : G) * (y.2 : G)) =
            (x.1 : G) * ((y.1 : G) * (x.2 : G)) * (y.2 : G) := by simp [mul_assoc]
          _ = ((x.1 : G) * (x.2 : G)) * ((y.1 : G) * (y.2 : G)) := by
            rw [(hc y.1 x.2).eq]
            simp [mul_assoc] }
  apply MulEquiv.ofBijective f
  constructor
  · intro x y h
    have hxy : (y.1 : G)⁻¹ * x.1 = (y.2 : G) * (x.2 : G)⁻¹ := by
      change (x.1 : G) * x.2 = (y.1 : G) * y.2 at h
      calc
        (y.1 : G)⁻¹ * x.1 = (y.1 : G)⁻¹ * ((x.1 : G) * x.2) * (x.2 : G)⁻¹ := by group
        _ = (y.2 : G) * (x.2 : G)⁻¹ := by rw [h]; group
    have hm : (y.1 : G)⁻¹ * x.1 ∈ A ⊓ B := ⟨A.mul_mem (A.inv_mem y.1.property) x.1.property,
      hxy.symm ▸ B.mul_mem y.2.property (B.inv_mem x.2.property)⟩
    rw [hi,Subgroup.mem_bot] at hm
    have h1 : (x.1 : G) = y.1 := by
      calc
        (x.1 : G) = y.1 * ((y.1 : G)⁻¹ * x.1) := by group
        _ = y.1 := by rw [hm,mul_one]
    change (x.1 : G) * x.2 = (y.1 : G) * y.2 at h
    rw [h1] at h
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (mul_left_cancel h))
  · intro g
    have hg : g ∈ A ⊔ B := by rw [hs]; exact Subgroup.mem_top g
    obtain ⟨a,ha,b,hb,hab⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),hab⟩

-- GRP-W-7.5 中国剰余型の同型 [candidate]
noncomputable def chinese_remainder (m n : ℕ) (h : Nat.Coprime m n) :
    ZMod (m*n) ≃+ ZMod m × ZMod n :=
  (ZMod.chineseRemainder h).toAddEquiv

-- GRP-D-8.1 対称群と巡回置換 [definition]
abbrev Symmetric (n : ℕ) := Equiv.Perm (Fin n)
abbrev transposition {n : ℕ} (a b : Fin n) := Equiv.swap a b
abbrev cyclicPermutation {n : ℕ} (σ : Symmetric n) := σ.IsCycle

-- GRP-T-8.2 互いに素な巡回置換への分解 [candidate]
theorem cycle_factor_unique {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) (l : List (Equiv.Perm X)) (hn : l.Nodup) :
    σ.cycleFactorsFinset = l.toFinset ↔
      (∀ f ∈ l, Equiv.Perm.IsCycle f) ∧ l.Pairwise Equiv.Perm.Disjoint ∧ l.prod = σ :=
  Equiv.Perm.cycleFactorsFinset_eq_list_toFinset hn
theorem permutation_order_lcm {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) :
    σ.cycleType.lcm = orderOf σ := Equiv.Perm.lcm_cycleType σ

-- GRP-P-8.3 互換による生成 [candidate]
theorem swaps_generate (n : ℕ) :
    Subgroup.closure {σ : Symmetric n | σ.IsSwap} = ⊤ := Equiv.Perm.closure_isSwap

-- GRP-D-8.4 符号と交代群 [partial]
-- Determinant of the real permutation matrix has not been connected to sign.
abbrev permSign (n : ℕ) := Equiv.Perm.sign (α := Fin n)
abbrev Alternating (n : ℕ) := alternatingGroup (Fin n)
theorem alternating_kernel (n : ℕ) :
    Alternating n = (permSign n).ker := alternatingGroup_eq_sign_ker

-- GRP-P-8.5 符号と三巡回置換 [partial]
-- Sign surjectivity still needs explicit proof.
theorem alternating_card (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Alternating n) = n.factorial / 2 := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  simpa using (nat_card_alternatingGroup (α := Fin n))
theorem three_cycles_generate (n : ℕ) :
    Subgroup.closure {σ : Symmetric n | σ.IsThreeCycle} = Alternating n :=
  Equiv.Perm.closure_three_cycles_eq_alternating

-- GRP-W-8.6 二面体群 [partial]
-- Permutation realization by r(i)=i+1 and s(i)=-i not yet linked.
theorem dihedral_card (n : ℕ) :
    Nat.card (DihedralGroup n) = 2*n := DihedralGroup.nat_card

-- GRP-D-9.1 群作用 [definition]
abbrev LectureAction (G X : Type*) [Group G] := MulAction G X

-- GRP-P-9.2 作用と置換準同型 [partial]
-- Inverse correspondence needs round-trip verification.
def action_to_hom (X : Type*) [MulAction G X] : G →* Equiv.Perm X :=
  MulAction.toPermHom G X
def action_of_hom {X : Type*} (f : G →* Equiv.Perm X) : MulAction G X where
  smul g x := f g x
  one_smul x := by
    change f 1 x = x
    rw [map_one]
    rfl
  mul_smul g h x := by
    change f (g*h) x = f g (f h x)
    rw [map_mul]
    rfl

-- GRP-T-9.3 Cayley の定理 [candidate]
def regular_perm_hom : G →* Equiv.Perm G := MulAction.toPermHom G G
theorem regular_perm_injective : Function.Injective (regular_perm_hom (G := G)) := by
  intro a b h
  have hh := congrArg (fun e : Equiv.Perm G => e 1) h
  change a * 1 = b * 1 at hh
  simpa using hh
noncomputable def cayley_embedding : G ≃* (regular_perm_hom (G := G)).range := by
  let f := regular_perm_hom (G := G)
  apply MulEquiv.ofBijective f.rangeRestrict
  constructor
  · intro a b h
    exact regular_perm_injective (congrArg Subtype.val h)
  · rintro ⟨x,a,rfl⟩
    exact ⟨a,rfl⟩

-- GRP-D-9.4 軌道・固定部分群 [definition]
abbrev orbitOf {X : Type*} [MulAction G X] (x : X) := MulAction.orbit G x
abbrev stabilizerOf {X : Type*} [MulAction G X] (x : X) := MulAction.stabilizer G x

-- GRP-T-9.5 軌道・固定部分群定理 [partial]
-- Orbit partition and representative-level formula need explicit theorem.
noncomputable def orbit_stabilizer {X : Type*} [MulAction G X] (x : X) :
    G ⧸ MulAction.stabilizer G x ≃ MulAction.orbit G x :=
  (MulAction.orbitEquivQuotientStabilizer G x).symm
theorem orbit_card_index {X : Type*} [MulAction G X] (x : X) :
    Nat.card (MulAction.orbit G x) = (MulAction.stabilizer G x).index := by
  rw [Subgroup.index_eq_card]
  exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x)

-- GRP-W-9.6 剰余類への作用 [candidate]
def coset_action (A : Subgroup G) : MulAction G (G ⧸ A) := inferInstance
theorem coset_stabilizer (A : Subgroup G) :
    MulAction.stabilizer G (QuotientGroup.mk (1 : G) : G ⧸ A) = A := MulAction.stabilizer_quotient A

-- GRP-D-10.1 共役と正規化群 [definition]
abbrev conjugationAction (G : Type*) [Group G] := ConjAct G
abbrev normalizerOf (A : Subgroup G) := Subgroup.normalizer (A : Set G)
abbrev conjugacyClasses (G : Type*) [Group G] := ConjClasses G

-- GRP-P-10.2 共役作用の固定部分群 [partial]
-- Stabilizer equalities for both conjugation actions still missing.
theorem normalizer_contains (A : Subgroup G) : A ≤ Subgroup.normalizer (A : Set G) :=
  Subgroup.le_normalizer
theorem normal_in_normalizer (A : Subgroup G) :
    (A.subgroupOf (Subgroup.normalizer (A : Set G))).Normal := inferInstance

-- GRP-T-10.3 類等式 [partial]
-- Need specialize to conjugacy classes and split central from noncentral terms.
noncomputable def orbit_partition_equiv {X : Type*} [MulAction G X] :
    X ≃ (Σ ω : Quotient (MulAction.orbitRel G X), G ⧸ MulAction.stabilizer G ω.out) :=
  MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X

-- GRP-P-10.4 共役による置換の巡回型 [candidate]
theorem permutation_conjugacy {X : Type*} [Fintype X] [DecidableEq X]
    (σ τ : Equiv.Perm X) : IsConj σ τ ↔ σ.cycleType = τ.cycleType :=
  Equiv.Perm.isConj_iff_cycleType_eq

-- GRP-W-10.5 非可換群の共役類 [pending]
-- Three conjugacy classes of sizes 1,3,2 and trivial center require concrete finite enumeration.

-- GRP-D-11.1 $p$ 群 [definition]
abbrev LecturePGroup (p : ℕ) (G : Type*) [Group G] := IsPGroup p G
abbrev fixedPointsOf (X : Type*) [MulAction G X] := MulAction.fixedPoints G X
theorem pgroup_card_iff (p : ℕ) [Fact p.Prime] [Finite G] :
    IsPGroup p G ↔ ∃ a : ℕ, Nat.card G = p^a := IsPGroup.iff_card

-- GRP-T-11.2 固定点の合同式 [candidate]
theorem fixed_point_congruence (p : ℕ) [Fact p.Prime] [Finite G]
    (hp : IsPGroup p G) (X : Type*) [Finite X] [MulAction G X] :
    Nat.card X ≡ Nat.card (MulAction.fixedPoints G X) [MOD p] :=
  hp.card_modEq_card_fixedPoints X

-- GRP-C-11.3 $p$ 群の中心 [candidate]
theorem pgroup_center_card (p a : ℕ) [Fact p.Prime] (h : Nat.card G = p^a) (ha : 0 < a) :
    p ∣ Nat.card (Subgroup.center G) := by
  obtain ⟨k,hk,hcard⟩ := IsPGroup.card_center_eq_prime_pow h ha
  rw [hcard]
  exact dvd_pow_self p (Nat.ne_of_gt hk)

-- GRP-T-11.4 Cauchy の定理 [candidate]
theorem cauchy (p : ℕ) [Fact p.Prime] [Finite G] (h : p ∣ Nat.card G) :
    ∃ x : G, orderOf x = p := exists_prime_orderOf_dvd_card' p h

-- GRP-T-11.5 軌道数公式 [candidate]
theorem burnside_count (X : Type*) [Fintype G] [MulAction G X]
    [Fintype (Quotient (MulAction.orbitRel G X))] [∀ g : G, Fintype (MulAction.fixedBy X g)] :
    (∑ g : G, Fintype.card (MulAction.fixedBy X g)) =
      Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G :=
  MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X

-- GRP-D-12.1 Sylow 部分群 [definition]
abbrev LectureSylow (p : ℕ) (G : Type*) [Group G] := Sylow p G
theorem sylow_card (p : ℕ) [Fact p.Prime] [Finite G] (P : Sylow p G) :
    Nat.card P = p ^ Nat.factorization (Nat.card G) p := P.card_eq_multiplicity

-- GRP-T-12.2 Sylow の第一定理 [candidate]
theorem sylow_exists (p : ℕ) [Fact p.Prime] [Finite G] :
    Nonempty (Sylow p G) := inferInstance
theorem sylow_prime_power_exists (p a : ℕ) [Fact p.Prime] [Finite G]
    (h : p^a ∣ Nat.card G) : ∃ A : Subgroup G, Nat.card A = p^a :=
  Sylow.exists_subgroup_card_pow_prime p h

-- GRP-T-12.3 Sylow の第二定理 [candidate]
theorem p_subgroup_contained (p : ℕ) (A : Subgroup G) (h : IsPGroup p A) :
    ∃ P : Sylow p G, A ≤ P := h.exists_le_sylow
theorem sylow_conjugate (p : ℕ) [Fact p.Prime] [Finite G] (P Q : Sylow p G) :
    ∃ g : G, g • P = Q := exists_smul_eq G P Q

-- GRP-T-12.4 Sylow の第三定理 [candidate]
theorem sylow_count (p : ℕ) [Fact p.Prime] [Finite G] (P : Sylow p G) :
    Nat.card (Sylow p G) = (Subgroup.normalizer (P : Set G)).index ∧
    Nat.card (Sylow p G) ∣ (P : Subgroup G).index ∧
    Nat.card (Sylow p G) ≡ 1 [MOD p] :=
  ⟨P.card_eq_index_normalizer,P.card_dvd_index,card_sylow_modEq_one p G⟩
theorem sylow_unique_iff_normal (p : ℕ) [Fact p.Prime] [Finite G] (P : Sylow p G) :
    Nat.card (Sylow p G) = 1 ↔ (P : Subgroup G).Normal := by
  constructor
  · intro h
    letI : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h).1
    exact Sylow.normal_of_subsingleton P
  · intro h
    letI : (P : Subgroup G).Normal := h
    letI : Unique (Sylow p G) := Sylow.unique_of_normal P h
    simp

-- GRP-W-12.5 位数15の群 [partial]
-- Group-level cyclicity still needs assembly.
theorem sylow_count_15_five (n : ℕ) (h1 : n ∣ 3) (h2 : n ≡ 1 [MOD 5]) : n = 1 := by
  have hn : n ≤ 3 := Nat.le_of_dvd (by decide) h1
  interval_cases n <;> norm_num [Nat.ModEq] at *
theorem sylow_count_15_three (n : ℕ) (h1 : n ∣ 5) (h2 : n ≡ 1 [MOD 3]) : n = 1 := by
  have hn : n ≤ 5 := Nat.le_of_dvd (by decide) h1
  interval_cases n <;> norm_num [Nat.ModEq] at *

-- GRP-P-13.1 互いに素な指数への分解 [partial]
-- Need internal direct product equivalence and Bézout instantiation.
theorem coprime_exponent_components {A : Type*} [AddCommGroup A]
    (m n : ℤ) (u v : ℤ) (h : u*m+v*n=1) (x : A) (hx : (m*n) • x = 0) :
    ∃ y z : A, m • y = 0 ∧ n • z = 0 ∧ x = y+z := by
  refine ⟨(v*n) • x,(u*m) • x,?_,?_,?_⟩
  · rw [← mul_smul,show m*(v*n)=v*(m*n) by ring,mul_smul,hx,smul_zero]
  · rw [← mul_smul,show n*(u*m)=u*(m*n) by ring,mul_smul,hx,smul_zero]
  · rw [← add_smul,add_comm (v*n),h,one_smul]
theorem coprime_exponent_intersection {A : Type*} [AddCommGroup A]
    (m n u v : ℤ) (h : u*m+v*n=1) (x : A) (hm : m • x = 0) (hn : n • x = 0) :
    x = 0 := by
  calc
    x = (u*m+v*n) • x := by rw [h,one_smul]
    _ = 0 := by rw [add_smul,mul_smul,mul_smul,hm,hn,smul_zero,smul_zero,zero_add]

-- GRP-C-13.2 素数ごとの分解 [candidate]
-- Mathlib uses all Sylow subgroups; in Abelian case each set is singleton.
noncomputable def primary_decomposition (A : Type*) [CommGroup A] [Finite A] :
    (∀ p : (Nat.card A).primeFactors, ∀ P : Sylow p A, P) ≃* A :=
  Sylow.directProductOfNormal (fun {_} [_] P => inferInstance)

-- GRP-T-13.3 有限 Abel $p$ 群の巡回分解 [partial]
-- Need eliminate exponent 0 factors and show all remaining primes equal p in a p-group.
theorem abelian_prime_power_decomposition_with_trivial_factors
    (A : Type*) [AddCommGroup A] [Finite A] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℕ) (_ : ∀ i, Nat.Prime (p i)) (e : ι → ℕ),
      Nonempty (A ≃+ ((i : ι) → ZMod (p i ^ e i))) := by
  classical
  obtain ⟨ι,hi,p,hp,e,⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite A
  exact ⟨ι,hi,p,hp,e,⟨f.trans (DirectSum.addEquivProd _)⟩⟩

-- GRP-T-13.4 巡回分解の一意性 [partial]
-- Main uniqueness theorem still missing: torsion cardinality formula and recovery of multiset.
abbrev torsionPart {A : Type*} [AddCommGroup A] (k : ℕ) :=
    {x : A // k • x = 0}
def torsionPartEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A ≃+ B) (k : ℕ) : torsionPart (A := A) k ≃ torsionPart (A := B) k where
  toFun x := ⟨f x.val,by rw [← map_nsmul,x.property,map_zero]⟩
  invFun y := ⟨f.symm y.val,by rw [← map_nsmul,y.property,map_zero]⟩
  left_inv x := by
    apply Subtype.ext
    exact f.symm_apply_apply x.val
  right_inv y := by
    apply Subtype.ext
    exact f.apply_symm_apply y.val
theorem torsion_count_invariant {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A ≃+ B) (k : ℕ) :
    Nat.card (torsionPart (A := A) k) = Nat.card (torsionPart (A := B) k) :=
  Nat.card_congr (torsionPartEquiv f k)
theorem min_difference (k e : ℕ) :
    min (k+1) e - min k e = if k < e then 1 else 0 := by
  split <;> omega

-- GRP-C-13.5 有限 Abel 群の基本定理 [partial]
-- This weaker auxiliary statement is not the target: prime-power existence with positive exponents and full uniqueness pending.
theorem finite_abelian_cyclic_product (A : Type*) [CommGroup A] [Finite A] :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ), (∀ i, 1 < n i) ∧
      Nonempty (A ≃* ((i : ι) → Multiplicative (ZMod (n i)))) :=
  CommGroup.equiv_prod_multiplicative_zmod_of_finite A

-- GRP-W-13.6 位数72の Abel 群 [pending]
-- Six isomorphism classes and representatives require the classification theorem and arithmetic.

-- GRP-D-14.1 交換子と交換子群 [definition]
def commutatorElement (a b : G) : G := a*b*a⁻¹*b⁻¹
abbrev derivedSubgroup (G : Type*) [Group G] := commutator G
theorem derived_closure : derivedSubgroup G = Subgroup.closure (commutatorSet G) :=
  commutator_eq_closure G

-- GRP-T-14.2 Abel 化 [candidate]
theorem derived_normal : (commutator G).Normal := inferInstance
theorem abelian_quotient_iff (N : Subgroup G) [N.Normal] :
    IsMulCommutative (G ⧸ N) ↔ commutator G ≤ N :=
  Subgroup.Normal.quotient_commutative_iff_commutator_le
theorem abelianization_universal {A : Type*} [CommGroup A] (f : G →* A) :
    ∃! g : G ⧸ commutator G →* A, g.comp (QuotientGroup.mk' (commutator G)) = f :=
  (quotient_universal (commutator G) f).mp (Group.Abelianization.commutator_le_ker f)

-- GRP-D-14.3 導来列と可解群 [definition]
abbrev LectureDerivedSeries (G : Type*) [Group G] := Subgroup.derivedSeries G
abbrev LectureSolvable (G : Type*) [Group G] := Group.IsSolvable G
theorem solvable_iff_series : Group.IsSolvable G ↔ ∃ n : ℕ, Subgroup.derivedSeries G n = ⊥ :=
  Group.isSolvable_def G

-- GRP-P-14.4 可解性と部分群・商・拡大 [candidate]
theorem solvable_subgroup [Group.IsSolvable G] (A : Subgroup G) :
    Group.IsSolvable A := inferInstance
theorem solvable_image [Group.IsSolvable G] (f : G →* H) (hf : Function.Surjective f) :
    Group.IsSolvable H := Group.isSolvable_of_surjective hf
theorem solvable_extension (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
    [Group.IsSolvable (G ⧸ N)] : Group.IsSolvable G :=
  Group.isSolvable_of_subgroup_quotient N

-- GRP-C-14.5 有限 $p$ 群の可解性 [candidate]
-- Alternative via Mathlib nilpotence.
theorem pgroup_solvable (p : ℕ) [Fact p.Prime] [Finite G] (h : IsPGroup p G) :
    Group.IsSolvable G := by
  letI : Group.IsNilpotent G := h.isNilpotent
  infer_instance

-- GRP-W-14.6 対称群の導来列 [partial]
-- Need exact derived subgroup A₃ and second derived subgroup trivial.
theorem s3_solvable : Group.IsSolvable (Symmetric 3) :=
  Equiv.Perm.isSolvable (by simp : Nat.card (Fin 3) ≤ 4)

-- GRP-D-15.1 単純群 [definition]
abbrev LectureSimple (G : Type*) [Group G] := IsSimpleGroup G

-- GRP-P-15.2 有限単純 Abel 群 [candidate]
theorem simple_abelian_iff_prime (A : Type*) [CommGroup A] [Finite A] :
    IsSimpleGroup A ↔ (Nat.card A).Prime := CommGroup.is_simple_iff_prime_card

-- GRP-T-15.3 位数 $p^2$ の群 [partial]
-- Need two concrete isomorphism types.
theorem prime_square_commutative (p : ℕ) [Fact p.Prime] (h : Nat.card G = p^2) :
    IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq h

-- GRP-T-15.4 $A_5$ の単純性 [candidate]
-- Mathlib general simplicity theorem rather than printed class equation proof.
theorem a5_simple : IsSimpleGroup (Alternating 5) :=
  alternatingGroup.isSimpleGroup (by simp : 5 ≤ Nat.card (Fin 5))
theorem a5_noncommutative : ¬ IsMulCommutative (Alternating 5) := by
  rw [alternatingGroup.isMulCommutative_iff_card_le_three]
  simp

-- GRP-C-15.5 非可解群の存在 [candidate]
theorem alternating_not_solvable (n : ℕ) (h : 5 ≤ n) :
    ¬ Group.IsSolvable (Alternating n) := by
  letI : IsSimpleGroup (Alternating n) :=
    alternatingGroup.isSimpleGroup (by simpa using h)
  intro hs
  have hc := (IsSimpleGroup.comm_iff_isSolvable (G := Alternating n)).mpr hs
  have hm : IsMulCommutative (Alternating n) := ⟨⟨hc⟩⟩
  have hn := alternatingGroup.isMulCommutative_iff_card_le_three.mp hm
  simp at hn
  omega
theorem symmetric_not_solvable (n : ℕ) (h : 5 ≤ n) :
    ¬ Group.IsSolvable (Symmetric n) := by
  intro hs
  letI : Group.IsSolvable (Symmetric n) := hs
  exact alternating_not_solvable n h (inferInstance : Group.IsSolvable (Alternating n))


-- Additional statement-level candidates. The manuscript and its registry are unchanged.
theorem sign_surjective (n : ℕ) (hn : 2 ≤ n) :
    Function.Surjective (permSign n) := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact Equiv.Perm.sign_surjective (Fin n)

-- Deleting the trivial factors of the prime-power product, not assuming
-- that every factor has positive exponent in the library's theorem.
noncomputable def drop_trivial_factors {ι : Type*} (p e : ι → ℕ) :
    ((i : ι) → ZMod (p i ^ e i)) ≃+ ((i : {i : ι // 0 < e i}) → ZMod (p i.1 ^ e i.1)) := by
  classical
  refine
    { toFun := fun f i => f i.1
      invFun := fun f i => if h : 0 < e i then f ⟨i,h⟩ else 0
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · intro f
    funext i
    by_cases h : 0 < e i
    · simp [h]
    · have he : e i = 0 := by omega
      haveI : Subsingleton (ZMod (p i ^ e i)) := by
        rw [he,pow_zero]
        infer_instance
      exact Subsingleton.elim _ _
  · intro f
    funext i
    simp [i.property]
  · intro x y
    rfl

theorem finite_abelian_prime_power_existence (A : Type*) [AddCommGroup A] [Finite A] :
    ∃ (ι : Type) (_ : Fintype ι) (p e : ι → ℕ),
      (∀ i, Nat.Prime (p i)) ∧ (∀ i, 0 < e i) ∧
      Nonempty (A ≃+ ((i : ι) → ZMod (p i ^ e i))) := by
  classical
  obtain ⟨ι,hι,p,hp,e,⟨f⟩⟩ := abelian_prime_power_decomposition_with_trivial_factors A
  refine ⟨{i : ι // 0 < e i},inferInstance,fun i => p i.1,fun i => e i.1,
    fun i => hp i.1,fun i => i.property,?_⟩
  exact ⟨f.trans (drop_trivial_factors p e)⟩

-- Recover a multiset from the cardinality exponents in the printed
-- proof. This is the arithmetic component of uniqueness.
def minSum (s : Multiset ℕ) (k : ℕ) : ℕ :=
  (s.map (fun e => min k e)).sum

def numberAbove (s : Multiset ℕ) (k : ℕ) : ℕ :=
  (s.filter (fun e => k < e)).card

theorem minSum_succ (s : Multiset ℕ) (k : ℕ) :
    minSum s (k+1) = minSum s k + numberAbove s k := by
  induction s using Multiset.induction_on with
  | empty => simp [minSum,numberAbove]
  | cons e s ih =>
    by_cases h : k < e
    · have h1 : min (k+1) e = k+1 := min_eq_left (by omega)
      have h2 : min k e = k := min_eq_left (by omega)
      simp [minSum,numberAbove,h,h1,h2] at ih ⊢
      omega
    · have h1 : min (k+1) e = e := min_eq_right (by omega)
      have h2 : min k e = e := min_eq_right (by omega)
      simp [minSum,numberAbove,h,h1,h2] at ih ⊢
      omega

theorem numberAbove_succ (s : Multiset ℕ) (k : ℕ) :
    numberAbove s k = numberAbove s (k+1) + s.count (k+1) := by
  induction s using Multiset.induction_on with
  | empty => simp [numberAbove]
  | cons e s ih =>
    by_cases h : e = k+1
    · subst e
      simp [numberAbove] at ih ⊢
      omega
    · by_cases h1 : k < e
      · have h2 : k+1 < e := by omega
        simp [numberAbove,h,h1,h2,Ne.symm h] at ih ⊢
        omega
      · have h2 : ¬ k+1 < e := by omega
        simp [numberAbove,h,h1,h2,Ne.symm h] at ih ⊢
        omega

theorem exponents_recovered (s t : Multiset ℕ)
    (hs : 0 ∉ s) (ht : 0 ∉ t)
    (h : ∀ k : ℕ, minSum s k = minSum t k) : s = t := by
  have habove : ∀ k, numberAbove s k = numberAbove t k := by
    intro k
    have h1 := minSum_succ s k
    have h2 := minSum_succ t k
    rw [h k,h (k+1)] at h1
    omega
  apply Multiset.ext.mpr
  intro k
  cases k with
  | zero => simp [Multiset.count_eq_zero_of_notMem hs,Multiset.count_eq_zero_of_notMem ht]
  | succ k =>
    have h1 := numberAbove_succ s k
    have h2 := numberAbove_succ t k
    rw [habove k,habove (k+1)] at h1
    omega


-- GRP-T-13.3, GRP-T-13.4, GRP-C-13.5: statement-level bridges.
-- Work with additive groups; torsion counts are computed using the
-- multiplicative cyclic-group kernel cardinality theorem.

theorem zmod_torsion_card (n d : ℕ) (hn : n ≠ 0) :
    Nat.card (torsionPart (A := ZMod n) d) = n.gcd d := by
  letI : NeZero n := ⟨hn⟩
  let e : torsionPart (A := ZMod n) d ≃
      (powMonoidHom d : Multiplicative (ZMod n) →* Multiplicative (ZMod n)).ker :=
    { toFun := fun x => ⟨Multiplicative.ofAdd x.1, by
        change d • x.1 = 0
        exact x.2⟩
      invFun := fun x => ⟨Multiplicative.toAdd x.1, by
        change x.1 ^ d = 1
        exact x.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl }
  rw [Nat.card_congr e, IsCyclic.card_powMonoidHom_ker]
  have h : Nat.card (Multiplicative (ZMod n)) = n := by
    change Nat.card (ZMod n) = n
    exact zmod_card n
  rw [h]

def pi_torsion_equiv {ι : Type*} (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] (d : ℕ) :
    torsionPart (A := (∀ i, A i)) d ≃ (∀ i, torsionPart (A := A i) d) where
  toFun x i := ⟨x.1 i, by
    have h := congrFun x.2 i
    exact h⟩
  invFun f := ⟨fun i => (f i).1, by
    funext i
    exact (f i).2⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv f := by
    funext i
    apply Subtype.ext
    rfl

theorem pi_zmod_torsion_card {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (hn : ∀ i, n i ≠ 0) (d : ℕ) :
    Nat.card (torsionPart (A := (∀ i, ZMod (n i))) d) =
      ∏ i, (n i).gcd d := by
  classical
  letI (i : ι) : NeZero (n i) := ⟨hn i⟩
  rw [Nat.card_congr (pi_torsion_equiv (fun i => ZMod (n i)) d), Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact zmod_torsion_card (n i) d (hn i)

theorem same_prime_power_gcd (p e k : ℕ) :
    (p ^ e).gcd (p ^ k) = p ^ min e k := by
  rcases le_total e k with h | h
  · rw [min_eq_left h, Nat.gcd_eq_left (pow_dvd_pow p h)]
  · rw [min_eq_right h, Nat.gcd_eq_right (pow_dvd_pow p h)]

theorem prime_power_gcd (p q e k : ℕ)
    (hp : p.Prime) (hq : q.Prime) :
    (q ^ e).gcd (p ^ k) = p ^ (if q = p then min k e else 0) := by
  by_cases h : q = p
  · subst q
    simp [same_prime_power_gcd,min_comm]
  · have hc : (q ^ e).Coprime (p ^ k) :=
      Nat.coprime_pow_primes e k hq hp h
    simp [h,hc.gcd_eq_one]

theorem torsion_prime_power_product {ι : Type*} [Fintype ι]
    (q e : ι → ℕ) (hq : ∀ i, (q i).Prime) (p k : ℕ) (hp : p.Prime) :
    Nat.card (torsionPart (A := (∀ i, ZMod (q i ^ e i))) (p ^ k)) =
      p ^ (∑ i, if q i = p then min k (e i) else 0) := by
  classical
  rw [pi_zmod_torsion_card (fun i => q i ^ e i)
    (fun i => pow_ne_zero _ (hq i).ne_zero), ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  exact prime_power_gcd p (q i) (e i) k hp (hq i)

-- A finite indexed decomposition determines a multiset of positive
-- exponents for each prime. Equality of these multisets for every prime
-- is precisely uniqueness of the prime-power cyclic factors.
def exponentMultiset {ι : Type*} [Fintype ι]
    (q e : ι → ℕ) (p : ℕ) : Multiset ℕ :=
  (Finset.univ.filter (fun i => q i = p)).val.map e

theorem exponentMultiset_pos {ι : Type*} [Fintype ι]
    (q e : ι → ℕ) (p : ℕ) (he : ∀ i, 0 < e i) :
    0 ∉ exponentMultiset q e p := by
  classical
  intro h
  obtain ⟨i,hi,h0⟩ := Multiset.mem_map.mp h
  exact (Nat.ne_of_gt (he i)) h0

theorem minSum_exponentMultiset {ι : Type*} [Fintype ι]
    (q e : ι → ℕ) (p k : ℕ) :
    minSum (exponentMultiset q e p) k =
      ∑ i, if q i = p then min k (e i) else 0 := by
  classical
  rw [← Finset.sum_filter]
  simp only [minSum,exponentMultiset,Multiset.map_map,Function.comp_def]
  rfl

theorem prime_power_factor_uniqueness
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q e : ι → ℕ) (r f : κ → ℕ)
    (hq : ∀ i, (q i).Prime) (hr : ∀ j, (r j).Prime)
    (he : ∀ i, 0 < e i) (hf : ∀ j, 0 < f j)
    (F : (∀ i, ZMod (q i ^ e i)) ≃+ (∀ j, ZMod (r j ^ f j))) :
    ∀ p : ℕ, exponentMultiset q e p = exponentMultiset r f p := by
  classical
  intro p
  by_cases hp : p.Prime
  · apply exponents_recovered _ _
      (exponentMultiset_pos q e p he) (exponentMultiset_pos r f p hf)
    intro k
    have h := torsion_count_invariant F (p ^ k)
    rw [torsion_prime_power_product q e hq p k hp,
        torsion_prime_power_product r f hr p k hp] at h
    rw [minSum_exponentMultiset,minSum_exponentMultiset]
    exact Nat.pow_right_injective hp.one_lt h
  · have hl : (Finset.univ.filter (fun i => q i = p) : Finset ι) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hp ((Finset.mem_filter.mp hi).2 ▸ hq i)
    have hr' : (Finset.univ.filter (fun j => r j = p) : Finset κ) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact hp ((Finset.mem_filter.mp hj).2 ▸ hr j)
    simp [exponentMultiset,hl,hr']

theorem finite_abelian_p_decomposition (A : Type*) [AddCommGroup A] [Finite A]
    (p a : ℕ) (hp : p.Prime) (hA : Nat.card A = p ^ a) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ),
      (∀ i, 0 < e i) ∧ Nonempty (A ≃+ (∀ i, ZMod (p ^ e i))) := by
  classical
  obtain ⟨ι,hι,q,e,hq,he,⟨F⟩⟩ := finite_abelian_prime_power_existence A
  letI (i : ι) : NeZero (q i ^ e i) := ⟨pow_ne_zero _ (hq i).ne_zero⟩
  have hq' : ∀ i, q i = p := by
    intro i
    let proj : A →+ ZMod (q i ^ e i) :=
      { toFun := fun x => F x i
        map_zero' := by simp
        map_add' := by intro x y; simp }
    have hs : Function.Surjective proj := by
      intro z
      let g : ∀ j, ZMod (q j ^ e j) := Pi.single i z
      refine ⟨F.symm g,?_⟩
      change F (F.symm g) i = z
      simp [g]
    have hd : Nat.card (ZMod (q i ^ e i)) ∣ Nat.card A :=
      AddSubgroup.card_dvd_of_surjective hs
    rw [zmod_card,hA] at hd
    exact Nat.prime_eq_prime_of_dvd_pow (hq i) hp
      ((dvd_pow_self (q i) (Nat.ne_of_gt (he i))).trans hd)
  have hqeq : q = fun _ => p := funext hq'
  subst q
  exact ⟨ι,hι,e,he,⟨F⟩⟩

theorem finite_abelian_p_exponents_unique {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ℕ) (hp : p.Prime) (e : ι → ℕ) (f : κ → ℕ)
    (he : ∀ i, 0 < e i) (hf : ∀ j, 0 < f j)
    (F : (∀ i, ZMod (p ^ e i)) ≃+ (∀ j, ZMod (p ^ f j))) :
    (Finset.univ.val.map e : Multiset ℕ) = Finset.univ.val.map f := by
  have h := prime_power_factor_uniqueness (fun _ : ι => p) e
    (fun _ : κ => p) f (fun _ => hp) (fun _ => hp) he hf F p
  simpa [exponentMultiset] using h

-- An explicit theorem combining existence and uniqueness for arbitrary
-- finite Abelian groups, without assuming uniqueness of the factors.
theorem finite_abelian_classification (A : Type*) [AddCommGroup A] [Finite A] :
    ∃ (ι : Type) (_ : Fintype ι) (q e : ι → ℕ),
      (∀ i, (q i).Prime) ∧ (∀ i, 0 < e i) ∧
      Nonempty (A ≃+ (∀ i, ZMod (q i ^ e i))) ∧
      ∀ (κ : Type) [Fintype κ] (r f : κ → ℕ),
        (∀ j, (r j).Prime) → (∀ j, 0 < f j) →
        Nonempty (A ≃+ (∀ j, ZMod (r j ^ f j))) →
        ∀ p, exponentMultiset q e p = exponentMultiset r f p := by
  obtain ⟨ι,hι,q,e,hq,he,⟨F⟩⟩ := finite_abelian_prime_power_existence A
  refine ⟨ι,hι,q,e,hq,he,⟨F⟩,?_⟩
  intro κ hκ r f hr hf hF
  obtain ⟨F'⟩ := hF
  exact prime_power_factor_uniqueness q e r f hq hr he hf (F.symm.trans F')

-- GRP-W-12.5: full group-level statement, not just Sylow arithmetic.
theorem group_order_fifteen_cyclic [Finite G] (hG : Nat.card G = 15) :
    IsCyclic G := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P : Sylow 3 G := Classical.choice (sylow_exists 3)
  let Q : Sylow 5 G := Classical.choice (sylow_exists 5)
  have hP : Nat.card (P : Subgroup G) = 3 := by
    have h := P.card_eq_multiplicity
    rw [hG] at h
    have he : Nat.factorization 15 3 = 1 := by
      have hf : (15 : ℕ).factorization = Finsupp.single 3 1 + Finsupp.single 5 1 := by
        rw [show (15 : ℕ) = 3^1 * 5^1 by decide,
          Nat.factorization_mul (by decide) (by decide),
          (show Nat.Prime 3 by decide).factorization_pow,
          (show Nat.Prime 5 by decide).factorization_pow]
      rw [hf,Finsupp.add_apply,Finsupp.single_apply,Finsupp.single_apply]
      decide
    simpa [he] using h
  have hQ : Nat.card (Q : Subgroup G) = 5 := by
    have h := Q.card_eq_multiplicity
    rw [hG] at h
    have he : Nat.factorization 15 5 = 1 := by
      have hf : (15 : ℕ).factorization = Finsupp.single 3 1 + Finsupp.single 5 1 := by
        rw [show (15 : ℕ) = 3^1 * 5^1 by decide,
          Nat.factorization_mul (by decide) (by decide),
          (show Nat.Prime 3 by decide).factorization_pow,
          (show Nat.Prime 5 by decide).factorization_pow]
      rw [hf,Finsupp.add_apply,Finsupp.single_apply,Finsupp.single_apply]
      decide
    simpa [he] using h
  have hiP : (P : Subgroup G).index = 5 := by
    have h := (P : Subgroup G).card_mul_index
    rw [hP,hG] at h
    omega
  have hiQ : (Q : Subgroup G).index = 3 := by
    have h := (Q : Subgroup G).card_mul_index
    rw [hQ,hG] at h
    omega
  have hdP := P.card_dvd_index
  have hdQ := Q.card_dvd_index
  change Nat.card (Sylow 3 G) ∣ (P : Subgroup G).index at hdP
  change Nat.card (Sylow 5 G) ∣ (Q : Subgroup G).index at hdQ
  rw [hiP] at hdP
  rw [hiQ] at hdQ
  have hNP : Nat.card (Sylow 3 G) = 1 :=
    sylow_count_15_three _ hdP (card_sylow_modEq_one 3 G)
  have hNQ : Nat.card (Sylow 5 G) = 1 :=
    sylow_count_15_five _ hdQ (card_sylow_modEq_one 5 G)
  letI : (P : Subgroup G).Normal := (sylow_unique_iff_normal 3 P).mp hNP
  letI : (Q : Subgroup G).Normal := (sylow_unique_iff_normal 5 Q).mp hNQ
  have hcop : (Nat.card (P : Subgroup G)).Coprime (Nat.card (Q : Subgroup G)) := by
    rw [hP,hQ]
    decide
  have hdis : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ :=
    disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard hcop)
  have hsup : (P : Subgroup G) ⊔ (Q : Subgroup G) = ⊤ := by
    let S := (P : Subgroup G) ⊔ (Q : Subgroup G)
    have hd1 : 3 ∣ Nat.card S := by
      rw [← hP]
      exact Subgroup.card_dvd_of_le (show (P : Subgroup G) ≤ S from le_sup_left)
    have hd2 : 5 ∣ Nat.card S := by
      rw [← hQ]
      exact Subgroup.card_dvd_of_le (show (Q : Subgroup G) ≤ S from le_sup_right)
    have hd3 : Nat.card S ∣ 15 := by
      have h := S.card_mul_index
      rw [hG] at h
      exact ⟨S.index,h.symm⟩
    have hd : 15 ∣ Nat.card S := by
      exact (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd hd1 hd2
    apply Subgroup.eq_top_of_card_eq
    exact (Nat.dvd_antisymm hd3 hd).trans hG.symm
  let F := internal_direct_product (P : Subgroup G) (Q : Subgroup G) hdis hsup
  have hcP : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card hP
  have hcQ : IsCyclic (Q : Subgroup G) := isCyclic_of_prime_card hQ
  exact F.isCyclic.mp (Group.isCyclic_prod_iff.mpr ⟨hcP,hcQ,hcop⟩)

-- GRP-W-10.5: finite enumeration of the three S3 classes.
-- Counting centralizer/ conjugacy class cardinalities in the actual
-- finite permutation type avoids assuming the class equation result.
theorem s3_group_card :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
  norm_num [Fintype.card_perm,Nat.factorial]
theorem s3_conjugacy_class_sizes :
    (∀ x : Symmetric 3,
      (Finset.univ.filter (fun y : Symmetric 3 =>
        ∃ g : Symmetric 3, g*x*g⁻¹=y)).card =
        if x = 1 then 1 else if x*x = 1 then 3 else 2) := by
  decide
theorem s3_center_trivial :
    ∀ x : Symmetric 3, (∀ y : Symmetric 3, x*y=y*x) → x=1 := by
  decide

-- GRP-W-14.6: derived series of S3.
theorem s3_derived_group : commutator (Symmetric 3) = Alternating 3 := by
  apply le_antisymm
  · rw [alternating_kernel]
    exact Group.Abelianization.commutator_le_ker (permSign 3)
  · rw [← three_cycles_generate]
    apply (Subgroup.closure_le _).mpr
    intro g hg
    have hAll : ∀ u : Symmetric 3, u^3 = 1 →
        ∃ a b : Symmetric 3, a*b*a⁻¹*b⁻¹ = u := by
      decide
    have hthree : g.IsThreeCycle := hg
    have hpow : g^3 = 1 := by
      simpa only [hthree.orderOf] using (pow_orderOf_eq_one g)
    obtain ⟨a,b,hab⟩ := hAll g hpow
    have hc : ⁅a,b⁆ = g := hab
    rw [← hc]
    rw [commutator_eq_closure]
    exact Subgroup.subset_closure ⟨a,b,rfl⟩

theorem s3_second_derived_group :
    Subgroup.derivedSeries (Symmetric 3) 2 = ⊥ := by
  have hA : IsMulCommutative (Alternating 3) :=
    alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  change ⁅Subgroup.derivedSeries (Symmetric 3) 1,
    Subgroup.derivedSeries (Symmetric 3) 1⁆ = ⊥
  rw [Subgroup.derivedSeries_one,s3_derived_group]
  exact Subgroup.commutator_self_eq_bot_iff.mpr hA

-- GRP-P-13.1: actual additive equivalence with the two exponent kernels.
def annihilatorSubgroup (A : Type*) [AddCommGroup A] (n : ℤ) : AddSubgroup A where
  carrier := {x | n • x = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; change n • (x+y)=0; rw [smul_add,hx,hy,add_zero]
  neg_mem' := by intro x hx; change n • (-x)=0; rw [smul_neg,hx,neg_zero]

noncomputable def coprime_exponent_direct_product (A : Type*) [AddCommGroup A]
    (m n : ℕ) (hc : m.Coprime n) (hA : ∀ x : A, (m*n : ℕ) • x = 0) :
    annihilatorSubgroup A (m : ℤ) × annihilatorSubgroup A (n : ℤ) ≃+ A := by
  let f : annihilatorSubgroup A (m : ℤ) × annihilatorSubgroup A (n : ℤ) →+ A :=
    { toFun := fun x => x.1.1+x.2.1
      map_zero' := by simp
      map_add' := by intro x y; change (x.1.1+y.1.1)+(x.2.1+y.2.1)=_; abel }
  have hb : Nat.gcd m n = 1 := hc
  have huv : (m : ℤ)*m.gcdA n+(n : ℤ)*m.gcdB n=1 := by
    have h := Nat.gcd_eq_gcd_ab m n
    rw [hb] at h
    simpa using h.symm
  have huv' : m.gcdA n*(m : ℤ)+m.gcdB n*(n : ℤ)=1 := by
    rw [mul_comm (m.gcdA n),mul_comm (m.gcdB n)]
    exact huv
  apply AddEquiv.ofBijective f
  constructor
  · intro x y h
    change x.1.1+x.2.1=y.1.1+y.2.1 at h
    have hxy : x.1.1-y.1.1=y.2.1-x.2.1 := by
      calc
        x.1.1-y.1.1 = (x.1.1+x.2.1)-y.1.1-x.2.1 := by abel
        _ = y.2.1-x.2.1 := by rw [h]; abel 
    have hm : (m : ℤ) • (x.1.1-y.1.1)=0 := by
      rw [smul_sub]
      exact sub_eq_zero.mpr (x.1.property.trans y.1.property.symm)
    have hn : (n : ℤ) • (x.1.1-y.1.1)=0 := by
      rw [hxy,smul_sub]
      exact sub_eq_zero.mpr (y.2.property.trans x.2.property.symm)
    have hz := coprime_exponent_intersection _ _ _ _ huv' _ hm hn
    have h1 : x.1.1=y.1.1 := sub_eq_zero.mp hz
    rw [h1] at h
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (add_left_cancel h))
  · intro x
    have hx : ((m : ℤ)*(n : ℤ)) • x = 0 := by
      rw [← Int.natCast_mul]
      exact (natCast_zsmul x (m*n)).trans (hA x)
    obtain ⟨y,z,hy,hz,hx'⟩ := coprime_exponent_components _ _ _ _ huv' x hx
    exact ⟨(⟨y,hy⟩,⟨z,hz⟩),hx'.symm⟩


-- GRP-T-15.3. In the noncyclic case every element is killed by p.
-- Regard the additive version as a vector space over ZMod p.
-- This is a different proof of the classification than the printed one.
theorem prime_square_noncyclic_exponent [Finite G] (p : ℕ) [Fact p.Prime]
    (hG : Nat.card G = p^2) (hcyc : ¬ IsCyclic G) :
    ∀ x : G, x^p = 1 := by
  intro x
  have hd := orderOf_dvd_natCard x
  rw [hG] at hd
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
  have hk' : k ≠ 2 := by
    intro h
    subst k
    exact hcyc (isCyclic_of_orderOf_eq_card x (he.trans hG.symm))
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [he]
  have hk'' : k ≤ 1 := by omega
  simpa using (pow_dvd_pow p hk'')

noncomputable def two_coordinate_add_equiv (A : Type*) [AddCommGroup A] :
    (Fin 2 → A) ≃+ A × A where
  toEquiv := finTwoArrowEquiv A
  map_add' := by intro x y; rfl

-- The generic vector-space argument avoids typeclass inference through the
-- locally installed commutative group structure on Additive G.
private theorem zmod_rank_two_add_equiv (p : ℕ) [Fact p.Prime]
    (V : Type*) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (hV : Nat.card V = p^2) : Nonempty (V ≃+ ZMod p × ZMod p) := by
  have hdim := FiniteField.pow_finrank_eq_natCard p V
  rw [hV] at hdim
  have hn : Module.finrank (ZMod p) V = 2 :=
    Nat.pow_right_injective (Fact.out : p.Prime).one_lt hdim
  letI hfree : Module.Free (ZMod p) V :=
    Module.Free.of_divisionRing (ZMod p) V
  letI hfinite : Module.Finite (ZMod p) V :=
    Module.finite_of_finrank_pos (show 0 < Module.finrank (ZMod p) V by rw [hn]; decide)
  let b : Module.Basis (Fin 2) (ZMod p) V :=
    Module.finBasisOfFinrankEq (ZMod p) V hn
  exact ⟨b.equivFun.toAddEquiv.trans (two_coordinate_add_equiv (ZMod p))⟩

theorem prime_square_group_classification [Finite G] (p : ℕ) [Fact p.Prime]
    (hG : Nat.card G = p^2) :
    letI : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq hG
    Nonempty (Additive G ≃+ ZMod (p^2)) ∨
    Nonempty (Additive G ≃+ ZMod p × ZMod p) := by
  letI : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq hG
  by_cases hc : IsCyclic G
  · left
    have hca : IsAddCyclic (Additive G) := isAddCyclic_additive_iff.mpr hc
    have hcard : Nat.card (Additive G) = p^2 := hG
    rw [← hcard]
    exact ⟨(zmodAddCyclicAddEquiv hca).symm⟩
  · right
    have hkill : ∀ x : Additive G, p • x = 0 := by
      intro x
      exact prime_square_noncyclic_exponent p hG hc x
    letI : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule hkill
    exact zmod_rank_two_add_equiv p (Additive G) hG

-- GRP-W-13.6. Compute the total exponent at each prime directly from
-- the cardinality of the prime-power decomposition.
theorem prime_power_product_card {ι : Type*} [Fintype ι] (q e : ι → ℕ)
    (hq : ∀ i, (q i).Prime) :
    Nat.card (∀ i, ZMod (q i ^ e i)) = ∏ i, q i ^ e i := by
  classical
  letI (i : ι) : NeZero (q i ^ e i) := ⟨pow_ne_zero _ (hq i).ne_zero⟩
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl (fun i _ => zmod_card _)

theorem exponentMultiset_sum {ι : Type*} [Fintype ι]
    (q e : ι → ℕ) (hq : ∀ i, (q i).Prime) (p : ℕ) :
    (exponentMultiset q e p).sum =
      (Nat.card (∀ i, ZMod (q i ^ e i))).factorization p := by
  classical
  rw [prime_power_product_card q e hq,
      Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (hq i).ne_zero)]
  simp only [exponentMultiset]
  change (∑ i ∈ Finset.univ.filter (fun i => q i = p), e i) =
    ∑ i, (q i ^ e i).factorization p
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hq i).factorization_pow,Finsupp.single_apply]

theorem positive_multiset_sum_zero (s : Multiset ℕ) (hpos : 0 ∉ s)
    (hs : s.sum = 0) : s = 0 := by
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro a ha
  have hz := (Multiset.sum_eq_zero_iff.mp hs) a ha
  exact hpos (hz ▸ ha)

theorem positive_multiset_sum_one (s : Multiset ℕ) (hpos : 0 ∉ s)
    (hs : s.sum = 1) : s = {1} := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | cons a t ih =>
    have ha : 0 < a := by
      by_contra! h
      have he : a = 0 := by omega
      exact hpos (by simp [he])
    have ht : 0 ∉ t := fun h => hpos (by simp [h])
    rw [Multiset.sum_cons] at hs
    have h1 : a = 1 := by omega
    have h0 : t.sum = 0 := by omega
    rw [h1,positive_multiset_sum_zero t ht h0]
    rfl

theorem positive_multiset_sum_two (s : Multiset ℕ) (hpos : 0 ∉ s)
    (hs : s.sum = 2) : s = {2} ∨ s = {1,1} := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | cons a t ih =>
    have ha : 0 < a := by
      by_contra! h
      have he : a = 0 := by omega
      exact hpos (by simp [he])
    have ht : 0 ∉ t := fun h => hpos (by simp [h])
    rw [Multiset.sum_cons] at hs
    have hh : a = 1 ∨ a = 2 := by omega
    rcases hh with rfl | rfl
    · right
      have h1 : t.sum = 1 := by omega
      rw [positive_multiset_sum_one t ht h1]
      rfl
    · left
      have h0 : t.sum = 0 := by omega
      rw [positive_multiset_sum_zero t ht h0]
      rfl

theorem positive_multiset_sum_three (s : Multiset ℕ) (hpos : 0 ∉ s)
    (hs : s.sum = 3) : s = {3} ∨ s = {2,1} ∨ s = {1,1,1} := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | cons a t ih =>
    have ha : 0 < a := by
      by_contra! h
      have he : a = 0 := by omega
      exact hpos (by simp [he])
    have ht : 0 ∉ t := fun h => hpos (by simp [h])
    rw [Multiset.sum_cons] at hs
    have hh : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases hh with rfl | rfl | rfl
    · have h2 : t.sum = 2 := by omega
      rcases positive_multiset_sum_two t ht h2 with h | h
      · right; left
        rw [h]
        decide
      · right; right
        rw [h]
        rfl
    · right; left
      have h1 : t.sum = 1 := by omega
      rw [positive_multiset_sum_one t ht h1]
      rfl
    · left
      have h0 : t.sum = 0 := by omega
      rw [positive_multiset_sum_zero t ht h0]
      rfl

theorem order72_factor_patterns (A : Type*) [AddCommGroup A] [Finite A]
    (hA : Nat.card A = 72) :
    ∃ (ι : Type) (_ : Fintype ι) (q e : ι → ℕ),
      (∀ i, (q i).Prime) ∧ (∀ i, 0 < e i) ∧
      Nonempty (A ≃+ (∀ i, ZMod (q i ^ e i))) ∧
      (exponentMultiset q e 2 = {3} ∨ exponentMultiset q e 2 = {2,1} ∨
        exponentMultiset q e 2 = {1,1,1}) ∧
      (exponentMultiset q e 3 = {2} ∨ exponentMultiset q e 3 = {1,1}) ∧
      (∀ p, p ≠ 2 → p ≠ 3 → exponentMultiset q e p = 0) := by
  classical
  obtain ⟨ι,hι,q,e,hq,he,⟨F⟩⟩ := finite_abelian_prime_power_existence A
  have hcard : Nat.card (∀ i, ZMod (q i ^ e i)) = 72 :=
    (Nat.card_congr F.toEquiv).symm.trans hA
  have hsum (p : ℕ) : (exponentMultiset q e p).sum = (72 : ℕ).factorization p :=
    (exponentMultiset_sum q e hq p).trans (congrArg (fun n : ℕ => n.factorization p) hcard)
  have h72 : (72 : ℕ).factorization =
      Finsupp.single 2 3 + Finsupp.single 3 2 := by
    have hmul : (72 : ℕ) = 2^3 * 3^2 := by decide
    rw [hmul,Nat.factorization_mul (by decide) (by decide),
      (show Nat.Prime 2 by decide).factorization_pow,
      (show Nat.Prime 3 by decide).factorization_pow]
  refine ⟨ι,hι,q,e,hq,he,⟨F⟩,?_,?_,?_⟩
  · apply positive_multiset_sum_three _ (exponentMultiset_pos q e 2 he)
    rw [hsum,h72,Finsupp.add_apply,Finsupp.single_apply,Finsupp.single_apply]
    decide
  · apply positive_multiset_sum_two _ (exponentMultiset_pos q e 3 he)
    rw [hsum,h72,Finsupp.add_apply,Finsupp.single_apply,Finsupp.single_apply]
    decide
  · intro p hp2 hp3
    apply positive_multiset_sum_zero _ (exponentMultiset_pos q e p he)
    rw [hsum,h72,Finsupp.add_apply,Finsupp.single_apply,Finsupp.single_apply]
    simp [hp2,hp3,Ne.symm hp2,Ne.symm hp3]

-- GRP-W-1.5 and GRP-W-6.5: genuine GL statements.
theorem real_gl2_noncommutative :
    ¬ IsMulCommutative (Matrix.GeneralLinearGroup (Fin 2) ℝ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;0,1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;1,1]
  let U := Matrix.GeneralLinearGroup.mkOfDetNeZero A (by norm_num [A,Matrix.det_fin_two])
  let V := Matrix.GeneralLinearGroup.mkOfDetNeZero B (by norm_num [B,Matrix.det_fin_two])
  intro h
  have huv := h.is_comm.comm U V
  have hm := congrArg (fun x : Matrix.GeneralLinearGroup (Fin 2) ℝ =>
    (x : Matrix (Fin 2) (Fin 2) ℝ)) huv
  apply real_matrix_noncommute
  simpa [U,V,A,B,Matrix.GeneralLinearGroup.coe_mul] using hm

theorem determinant_surjective (K : Type*) [Field K] (n : ℕ) (hn : 0 < n) :
    Function.Surjective
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) K → Kˣ) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact Matrix.GeneralLinearGroup.det_surjective

noncomputable def gl_det_quotient_equiv (K : Type*) [Field K] (n : ℕ) (hn : 0 < n) :
    Matrix.GeneralLinearGroup (Fin n) K ⧸
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) K →* Kˣ).ker ≃* Kˣ :=
  QuotientGroup.quotientKerEquivOfSurjective _ (determinant_surjective K n hn)

theorem determinant_kernel_description (K : Type*) [Field K] (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) K) :
    g ∈ (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) K →* Kˣ).ker ↔
      (g : Matrix (Fin n) (Fin n) K).det = 1 := by
  change Matrix.GeneralLinearGroup.det g = 1 ↔ _
  exact Units.ext_iff

theorem permutation_determinant_sign (n : ℕ) (σ : Symmetric n) :
    (σ.permMatrix ℝ).det = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  simpa using (Matrix.det_permutation (R := ℝ) σ)

-- GRP-T-10.3: class equation, including noncentral restriction.
theorem class_equation [Finite G] :
    Nat.card (Subgroup.center G) +
      ∑ᶠ x ∈ ConjClasses.noncenter G, Nat.card x.carrier = Nat.card G :=
  Group.nat_card_center_add_sum_card_noncenter_eq_card G

theorem conjugacy_card_centralizer_index [Finite G] (g : G) :
    Nat.card (ConjClasses.mk g).carrier = (Subgroup.centralizer {g}).index := by
  calc
    Nat.card (ConjClasses.mk g).carrier =
        Nat.card (MulAction.orbit (ConjAct G) g) := by
          rw [ConjAct.orbit_eq_carrier_conjClasses]
    _ = (MulAction.stabilizer (ConjAct G) g).index :=
      orbit_card_index (G := ConjAct G) g
    _ = (Subgroup.centralizer {g}).index := by
      rw [Subgroup.centralizer_eq_comap_stabilizer]
      exact (Subgroup.index_comap_of_surjective _
        ConjAct.toConjAct.surjective).symm


-- GRP-P-2.4. A word is a finite list of elements of S or their inverses.
def SignedLetters (S : Set G) (w : List G) : Prop :=
  ∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S

theorem signed_word_inverse (S : Set G) (w : List G)
    (hw : SignedLetters S w) :
    ∃ v : List G, SignedLetters S v ∧ v.prod = w.prod⁻¹ := by
  induction w with
  | nil => exact ⟨[],by simp [SignedLetters],by simp⟩
  | cons a w ih =>
    have ha := hw a (by simp)
    have hrest : SignedLetters S w := fun b hb => hw b (by simp [hb])
    obtain ⟨v,hv,hprod⟩ := ih hrest
    refine ⟨v ++ [a⁻¹],?_,?_⟩
    · intro x hx
      rw [List.mem_append,List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hv x hx
      · simpa [inv_inv,or_comm] using ha
    · simp [List.prod_append,hprod,mul_inv_rev]

theorem generated_signed_words (S : Set G) (g : G) :
    g ∈ Subgroup.closure S ↔
      ∃ w : List G, SignedLetters S w ∧ w.prod = g := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      refine ⟨[x],?_,by simp⟩
      intro a ha
      have he : a = x := List.mem_singleton.mp ha
      exact Or.inl (he.symm ▸ hx)
    | one => exact ⟨[],by simp [SignedLetters],by simp⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨u,hu,rfl⟩ := ihx
      obtain ⟨v,hv,rfl⟩ := ihy
      refine ⟨u++v,?_,List.prod_append⟩
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact hu a h
      · exact hv a h
    | inv x hx ih =>
      obtain ⟨w,hw,rfl⟩ := ih
      exact signed_word_inverse S w hw
  · rintro ⟨w,hw,rfl⟩
    induction w with
    | nil => simp
    | cons a w ih =>
      have ha : a ∈ Subgroup.closure S := by
        rcases hw a (by simp) with ha | ha
        · exact Subgroup.subset_closure ha
        · simpa using (Subgroup.closure S).inv_mem (Subgroup.subset_closure ha)
      exact (Subgroup.closure S).mul_mem ha (ih (fun b hb => hw b (by simp [hb])))

-- GRP-P-3.2: integer subgroups have a unique nonnegative generator.
theorem integer_subgroup_nonnegative_generator (H : AddSubgroup ℤ) :
    ∃! n : ℕ, AddSubgroup.zmultiples (n : ℤ) = H := by
  obtain ⟨a,ha⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp H.isAddCyclic
  have hgen : AddSubgroup.zmultiples (a.natAbs : ℤ) = H :=
    (Int.zmultiples_natAbs a).trans ha
  refine ⟨a.natAbs,hgen,?_⟩
  intro n hn
  have h : AddSubgroup.zmultiples (n : ℤ) =
      AddSubgroup.zmultiples (a.natAbs : ℤ) := hn.trans hgen.symm
  have h1 := Int.zmultiples_le_zmultiples_iff.mp h.le
  have h2 := Int.zmultiples_le_zmultiples_iff.mp h.ge
  exact Nat.dvd_antisymm (by exact_mod_cast h2) (by exact_mod_cast h1)

-- GRP-P-4.2: explicit cover and disjoint-or-equal assertion.
theorem left_cosets_cover (A : Subgroup G) :
    ∀ x : G, ∃ a : G, x ∈ leftCosetSet A a :=
  fun x => ⟨x,1,A.one_mem,mul_one x⟩
theorem left_cosets_disjoint_or_equal (A : Subgroup G) (a b : G) :
    leftCosetSet A a = leftCosetSet A b ∨
      Disjoint (leftCosetSet A a) (leftCosetSet A b) := by
  by_cases h : ∃ x ∈ leftCosetSet A a, x ∈ leftCosetSet A b
  · left
    obtain ⟨x,hx,hy⟩ := h
    apply (coset_equal_iff A a b).mpr
    have hx' := (coset_membership_equiv A a x).mp hx
    have hy' := (coset_membership_equiv A b x).mp hy
    have hm := A.mul_mem hx' (A.inv_mem hy')
    convert hm using 1 <;> group
  · right
    exact Set.disjoint_left.mpr (fun x hx hy => h ⟨x,hx,hy⟩)

-- GRP-P-5.2: left/right coset equality characterizes normality.
theorem normal_iff_cosets (N : Subgroup G) :
    N.Normal ↔ ∀ g : G, leftCosetSet N g = rightCosetSet N g := by
  constructor
  · intro hn g
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨g*a*g⁻¹,hn.conj_mem a ha g,by group⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨g⁻¹*a*g,by simpa using hn.conj_mem a ha g⁻¹,by group⟩
  · intro hn
    apply (normal_conjugation N).mpr
    intro g x hx
    have hl : g*x ∈ leftCosetSet N g := ⟨x,hx,rfl⟩
    rw [hn g] at hl
    obtain ⟨a,ha,he⟩ := hl
    have h : g*x*g⁻¹ = a := by rw [← he]; group
    simpa [h] using ha

-- GRP-W-5.5: the actual quotient of integers by multiples of n.
noncomputable def integer_quotient_zmod (n : ℕ) :
    ℤ ⧸ AddSubgroup.zmultiples (n : ℤ) ≃+ ZMod n :=
  Int.quotientZMultiplesNatEquivZMod n
theorem integer_quotient_one_generates (n : ℕ) (hn : n ≠ 0) :
    AddSubgroup.zmultiples (1 : ZMod n) = ⊤ := by
  letI : NeZero n := ⟨hn⟩
  apply AddSubgroup.eq_top_of_card_eq
  rw [Nat.card_zmultiples,ZMod.addOrderOf_one,zmod_card]

-- GRP-T-7.1. Both directions of the correspondence and normality.
theorem correspondence_comap_map (f : G →* H) (K : Subgroup G) (hk : f.ker ≤ K) :
    (K.map f).comap f = K := Subgroup.comap_map_eq_self hk
theorem correspondence_normal (f : G →* H) (hf : Function.Surjective f)
    (K : Subgroup G) (hk : f.ker ≤ K) :
    K.Normal ↔ (K.map f).Normal := by
  have h := Subgroup.normal_comap_iff_of_surjective (H := K.map f) hf
  rw [correspondence_comap_map f K hk] at h
  exact h
theorem correspondence_inclusion (f : G →* H) (K L : Subgroup G)
    (hk : f.ker ≤ K) (hl : f.ker ≤ L) :
    K ≤ L ↔ K.map f ≤ L.map f := by
  constructor
  · exact Subgroup.map_mono
  · intro h
    have h' := Subgroup.comap_mono (f := f) h
    simpa [correspondence_comap_map f K hk,correspondence_comap_map f L hl] using h'

-- GRP-P-9.2 and GRP-T-9.5.
theorem action_of_hom_apply {X : Type*} (f : G →* Equiv.Perm X) (g : G) (x : X) :
    @SMul.smul G X (action_of_hom f).toSMul g x = f g x := rfl
theorem action_hom_roundtrip {X : Type*} (f : G →* Equiv.Perm X) :
    letI : MulAction G X := action_of_hom f
    action_to_hom X = f := by
  letI : MulAction G X := action_of_hom f
  ext g x
  rfl
theorem action_roundtrip_apply {X : Type*} [MulAction G X] (g : G) (x : X) :
    @SMul.smul G X (action_of_hom (action_to_hom X)).toSMul g x = g • x := rfl
theorem orbits_partition {X : Type*} [MulAction G X] (x y : X) :
    MulAction.orbit G x = MulAction.orbit G y ∨
      Disjoint (MulAction.orbit G x) (MulAction.orbit G y) := by
  by_cases h : ∃ z ∈ MulAction.orbit G x, z ∈ MulAction.orbit G y
  · obtain ⟨z,hx,hy⟩ := h
    left
    exact ((MulAction.orbit_eq_iff).mpr hx).symm.trans ((MulAction.orbit_eq_iff).mpr hy)
  · right
    exact Set.disjoint_left.mpr (fun z hz hz' => h ⟨z,hz,hz'⟩)
theorem orbit_representative {X : Type*} [MulAction G X] (x : X) (g : G) :
    ((orbit_stabilizer x) (QuotientGroup.mk g) : X) = g • x :=
  MulAction.orbitEquivQuotientStabilizer_symm_apply G x g
theorem conjugation_stabilizer (g : G) :
    MulAction.stabilizer (ConjAct G) g = Subgroup.centralizer {ConjAct.toConjAct g} :=
  ConjAct.stabilizer_eq_centralizer g
theorem subgroup_conjugation_stabilizer (A : Subgroup G) (g : G) :
    A.map (MulAut.conj g) = A ↔ g ∈ Subgroup.normalizer (A : Set G) :=
  Subgroup.mem_normalizer_iff_map_conj_eq.symm

-- GRP-W-8.6: permutations of the vertices of a regular polygon.
def rotationPerm {n : ℕ} (a : ZMod n) : Equiv.Perm (ZMod n) where
  toFun x := x+a
  invFun x := x-a
  left_inv x := by
    change (x+a)-a=x
    exact add_sub_cancel_right x a
  right_inv x := by
    change (x-a)+a=x
    exact sub_add_cancel x a
def reflectionPerm {n : ℕ} (a : ZMod n) : Equiv.Perm (ZMod n) where
  toFun x := -x-a
  invFun x := -x-a
  left_inv x := by
    change -(-x-a)-a=x
    ring
  right_inv x := by
    change -(-x-a)-a=x
    ring

def dihedralPermHom (n : ℕ) : DihedralGroup n →* Equiv.Perm (ZMod n) where
  toFun
    | .r a => rotationPerm a
    | .sr a => reflectionPerm a
  map_one' := by
    ext x
    change x+0=x
    simp
  map_mul' := by
    rintro (a|a) (b|b) <;> ext x <;>
      simp only [DihedralGroup.r_mul_r,DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r,DihedralGroup.sr_mul_sr,Equiv.Perm.mul_apply,
        rotationPerm,reflectionPerm,Equiv.coe_fn_mk] <;> ring

theorem dihedralPerm_injective (n : ℕ) (hn : 3 ≤ n) :
    Function.Injective (dihedralPermHom n) := by
  letI : NeZero n := ⟨by omega⟩
  have htwo : (2 : ZMod n) ≠ 0 := by
    intro h
    have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  rintro (a|a) (b|b) h
  all_goals
    have h0 := congrArg (fun σ : Equiv.Perm (ZMod n) => σ 0) h
    have h1 := congrArg (fun σ : Equiv.Perm (ZMod n) => σ 1) h
  · change (0 : ZMod n)+a=0+b at h0
    simp at h0
    rw [h0]
  · change (0 : ZMod n)+a= -0-b at h0
    change (1 : ZMod n)+a= -1-b at h1
    have ha : a = -b := by simpa using h0
    exfalso
    apply htwo
    rw [ha] at h1
    linear_combination h1
  · change -(0 : ZMod n)-a=0+b at h0
    change -(1 : ZMod n)-a=1+b at h1
    have hb : b = -a := by simpa [eq_comm] using h0
    exfalso
    apply htwo
    rw [hb] at h1
    linear_combination -h1
  · change -(0 : ZMod n)-a= -0-b at h0
    have ha : a=b := by simpa using h0
    rw [ha]

theorem dihedral_generated (n : ℕ) (hn : 3 ≤ n) :
    (dihedralPermHom n).range =
      Subgroup.closure {rotationPerm (1 : ZMod n), reflectionPerm (0 : ZMod n)} := by
  classical
  letI : NeZero n := ⟨by omega⟩
  let S : Subgroup (Equiv.Perm (ZMod n)) :=
    Subgroup.closure {rotationPerm (1 : ZMod n),reflectionPerm (0 : ZMod n)}
  have hr : rotationPerm (1 : ZMod n) ∈ S := Subgroup.subset_closure (by simp)
  have hs : reflectionPerm (0 : ZMod n) ∈ S := Subgroup.subset_closure (by simp)
  have hrot (a : ZMod n) : dihedralPermHom n (.r a) ∈ S := by
    have h : (DihedralGroup.r (1 : ZMod n)) ^ a.val = DihedralGroup.r a := by
      rw [DihedralGroup.r_one_pow,ZMod.natCast_zmod_val]
    rw [← h,map_pow]
    exact S.pow_mem hr _
  apply le_antisymm
  · rintro σ ⟨g,rfl⟩
    cases g with
    | r a => exact hrot a
    | sr a =>
      have h : (DihedralGroup.sr (0 : ZMod n)) * DihedralGroup.r a = .sr a := by simp
      rw [← h,map_mul]
      exact S.mul_mem hs (hrot a)
  · apply (Subgroup.closure_le _).mpr
    intro σ hσ
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl
    · exact ⟨DihedralGroup.r 1,rfl⟩
    · exact ⟨DihedralGroup.sr 0,rfl⟩

theorem dihedral_polygon_order (n : ℕ) (hn : 3 ≤ n) :
    Nat.card (Subgroup.closure {rotationPerm (1 : ZMod n),reflectionPerm (0 : ZMod n)}) =
      2*n := by
  rw [← dihedral_generated n hn]
  let f := dihedralPermHom n
  have h : Function.Bijective f.rangeRestrict := by
    refine ⟨?_, f.rangeRestrict_surjective⟩
    intro x y hxy
    exact dihedralPerm_injective n hn (congrArg Subtype.val hxy)
  exact (Nat.card_congr (Equiv.ofBijective f.rangeRestrict h)).symm.trans DihedralGroup.nat_card

-- Factor multiplicities characterize isomorphism in both directions.
-- The reverse implication uses a bijection matching factors with the
-- same pair (prime, exponent), not the forward uniqueness theorem.
theorem exponent_fiber_card {ι : Type*} [Fintype ι] (q e : ι → ℕ)
    (p k : ℕ) :
    (exponentMultiset q e p).count k =
      Fintype.card {i : ι // q i = p ∧ e i = k} := by
  classical
  rw [Fintype.card_subtype]
  change (exponentMultiset q e p).count k =
    (Finset.univ.filter (fun i => q i = p ∧ e i = k)).card
  rw [exponentMultiset,Multiset.count_eq_card_filter_eq,Multiset.filter_map,
    Multiset.card_map]
  change ((Finset.univ.filter (fun i => q i = p)).filter (fun i => k = e i)).card = _
  rw [Finset.filter_filter]
  congr 1
  ext i
  simp [eq_comm, and_comm,and_left_comm]

noncomputable def factor_index_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q e : ι → ℕ) (r f : κ → ℕ)
    (h : ∀ p, exponentMultiset q e p = exponentMultiset r f p) :
    {E : ι ≃ κ // ∀ i, q i = r (E i) ∧ e i = f (E i)} := by
  classical
  let u : ι → ℕ × ℕ := fun i => (q i,e i)
  let v : κ → ℕ × ℕ := fun j => (r j,f j)
  let F (a : ℕ × ℕ) : {i : ι // u i = a} ≃ {j : κ // v j = a} := by
    apply Fintype.equivOfCardEq
    have h' := congrArg (fun s : Multiset ℕ => s.count a.2) (h a.1)
    rw [exponent_fiber_card,exponent_fiber_card] at h'
    let eu : {i : ι // u i = a} ≃ {i : ι // q i = a.1 ∧ e i = a.2} :=
      Equiv.subtypeEquivRight (by intro i; simp [u,Prod.ext_iff])
    let ev : {j : κ // v j = a} ≃ {j : κ // r j = a.1 ∧ f j = a.2} :=
      Equiv.subtypeEquivRight (by intro j; simp [v,Prod.ext_iff])
    exact (Fintype.card_congr eu).trans (h'.trans (Fintype.card_congr ev).symm)
  let E : ι ≃ κ := (Equiv.sigmaFiberEquiv u).symm.trans
    ((Equiv.sigmaCongrRight F).trans (Equiv.sigmaFiberEquiv v))
  refine ⟨E,?_⟩
  intro i
  have hi : v (E i) = u i := (F (u i) ⟨i,rfl⟩).property
  exact ⟨(congrArg Prod.fst hi).symm,(congrArg Prod.snd hi).symm⟩

noncomputable def equal_factors_add_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q e : ι → ℕ) (r f : κ → ℕ)
    (h : ∀ p, exponentMultiset q e p = exponentMultiset r f p) :
    (∀ i, ZMod (q i ^ e i)) ≃+ (∀ j, ZMod (r j ^ f j)) := by
  let E := (factor_index_equiv q e r f h).val
  have hE := (factor_index_equiv q e r f h).property
  let P (i : ι) : ZMod (q i ^ e i) ≃+ ZMod (r (E i) ^ f (E i)) := by
    exact (ZMod.ringEquivCongr (congrArg₂ (· ^ ·) (hE i).1 (hE i).2)).toAddEquiv
  let F : (∀ i, ZMod (q i ^ e i)) ≃ (∀ j, ZMod (r j ^ f j)) :=
    Equiv.piCongr E (fun i => (P i).toEquiv)
  refine { toEquiv := F, map_add' := ?_ }
  intro x y
  funext j
  obtain ⟨i,rfl⟩ := E.surjective j
  simp [F,Equiv.piCongr, map_add]

-- The six representative lists correspond to the actual direct products.
def order72Factors (i : Fin 6) : List (ℕ × ℕ) :=
  match i.val with
  | 0 => [(2,3),(3,2)]
  | 1 => [(2,3),(3,1),(3,1)]
  | 2 => [(2,2),(2,1),(3,2)]
  | 3 => [(2,2),(2,1),(3,1),(3,1)]
  | 4 => [(2,1),(2,1),(2,1),(3,2)]
  | _ => [(2,1),(2,1),(2,1),(3,1),(3,1)]
abbrev order72Index (i : Fin 6) := Fin (order72Factors i).length
def order72Prime (i : Fin 6) (j : order72Index i) := ((order72Factors i).get j).1
def order72Exponent (i : Fin 6) (j : order72Index i) := ((order72Factors i).get j).2
abbrev Order72Model (i : Fin 6) :=
  ∀ j : order72Index i, ZMod (order72Prime i j ^ order72Exponent i j)
theorem order72_models_valid (i : Fin 6) :
    (∀ j : order72Index i, (order72Prime i j).Prime) ∧
      (∀ j : order72Index i, 0 < order72Exponent i j) := by
  fin_cases i <;> decide
theorem order72_model_card (i : Fin 6) : Nat.card (Order72Model i) = 72 := by
  rw [prime_power_product_card _ _ (order72_models_valid i).1]
  fin_cases i <;> decide
theorem order72_model_other_prime (i : Fin 6) (p : ℕ) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    exponentMultiset (order72Prime i) (order72Exponent i) p = 0 := by
  have h : ∀ j : order72Index i, order72Prime i j = 2 ∨ order72Prime i j = 3 := by
    fin_cases i <;> decide
  have hz : (Finset.univ.filter (fun j : order72Index i => order72Prime i j = p)) = ∅ := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    rcases h j with h2 | h3
    · simp [h2,Ne.symm hp2]
    · simp [h3,Ne.symm hp3]
  simp [exponentMultiset,hz]

theorem order72_model_matching
    {ι : Type*} [Fintype ι] (q e : ι → ℕ)
    (h2 : exponentMultiset q e 2 = {3} ∨ exponentMultiset q e 2 = {2,1} ∨
      exponentMultiset q e 2 = {1,1,1})
    (h3 : exponentMultiset q e 3 = {2} ∨ exponentMultiset q e 3 = {1,1})
    (hother : ∀ p, p ≠ 2 → p ≠ 3 → exponentMultiset q e p = 0) :
    ∃ i : Fin 6, ∀ p, exponentMultiset q e p =
      exponentMultiset (order72Prime i) (order72Exponent i) p := by
  have matchModel (i : Fin 6)
      (h2' : exponentMultiset q e 2 = exponentMultiset (order72Prime i) (order72Exponent i) 2)
      (h3' : exponentMultiset q e 3 = exponentMultiset (order72Prime i) (order72Exponent i) 3) :
      ∀ p, exponentMultiset q e p =
        exponentMultiset (order72Prime i) (order72Exponent i) p := by
    intro p
    by_cases hp2 : p = 2
    · simpa [hp2] using h2'
    by_cases hp3 : p = 3
    · simpa [hp3] using h3'
    rw [hother p hp2 hp3,order72_model_other_prime i p hp2 hp3]
  rcases h2 with h2|h2|h2 <;> rcases h3 with h3|h3
  · exact ⟨0,matchModel 0 (h2.trans (by decide)) (h3.trans (by decide))⟩
  · exact ⟨1,matchModel 1 (h2.trans (by decide)) (h3.trans (by decide))⟩
  · exact ⟨2,matchModel 2 (h2.trans (by decide)) (h3.trans (by decide))⟩
  · exact ⟨3,matchModel 3 (h2.trans (by decide)) (h3.trans (by decide))⟩
  · exact ⟨4,matchModel 4 (h2.trans (by decide)) (h3.trans (by decide))⟩
  · exact ⟨5,matchModel 5 (h2.trans (by decide)) (h3.trans (by decide))⟩

theorem order72_models_pairwise_nonisomorphic (i j : Fin 6)
    (F : Order72Model i ≃+ Order72Model j) : i = j := by
  have hi := order72_models_valid i
  have hj := order72_models_valid j
  have h := prime_power_factor_uniqueness (order72Prime i) (order72Exponent i)
    (order72Prime j) (order72Exponent j) hi.1 hj.1 hi.2 hj.2 F
  have h2 := h 2
  have h3 := h 3
  have hAll : ∀ a b : Fin 6,
      exponentMultiset (order72Prime a) (order72Exponent a) 2 =
        exponentMultiset (order72Prime b) (order72Exponent b) 2 →
      exponentMultiset (order72Prime a) (order72Exponent a) 3 =
        exponentMultiset (order72Prime b) (order72Exponent b) 3 → a=b := by
    decide
  exact hAll i j h2 h3

theorem order72_classification (A : Type*) [AddCommGroup A] [Finite A]
    (hA : Nat.card A = 72) :
    ∃! i : Fin 6, Nonempty (A ≃+ Order72Model i) := by
  obtain ⟨ι,hι,q,e,hq,he,⟨F⟩,h2,h3,hother⟩ := order72_factor_patterns A hA
  obtain ⟨i,hi⟩ := order72_model_matching q e h2 h3 hother
  let E := F.trans (equal_factors_add_equiv q e (order72Prime i) (order72Exponent i) hi)
  refine ⟨i,⟨E⟩,?_⟩
  rintro j ⟨F'⟩
  exact order72_models_pairwise_nonisomorphic j i (F'.symm.trans E)


-- GRP-T-8.2: existence, in addition to uniqueness of the finite set of cycles.
theorem cycle_factor_exists {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) :
    ∃ l : List (Equiv.Perm X), l.Nodup ∧
      (∀ f ∈ l, Equiv.Perm.IsCycle f) ∧
      l.Pairwise Equiv.Perm.Disjoint ∧ l.prod = σ := by
  obtain ⟨l,hl,he⟩ := σ.cycleFactorsFinset.exists_list_nodup_eq
  refine ⟨l,hl,(cycle_factor_unique σ l hl).mp ?_⟩
  exact he.symm

-- GRP-D-8.4: Mathlib's permMatrix acts by precomposition.
-- Invert the permutation so that P_sigma e_i = e_(sigma i),
-- which is the convention in the lecture.
def lecturePermMatrix (n : ℕ) (σ : Symmetric n) :
    Matrix (Fin n) (Fin n) ℝ := (σ⁻¹).permMatrix ℝ

theorem lecture_perm_matrix_basis (n : ℕ) (σ : Symmetric n) (i : Fin n) :
    Matrix.mulVec (lecturePermMatrix n σ) (Pi.single i (1 : ℝ) : Fin n → ℝ) =
      (Pi.single (σ i) (1 : ℝ) : Fin n → ℝ) := by
  rw [lecturePermMatrix,Matrix.permMatrix_mulVec]
  funext j
  by_cases h : j = σ i
  · subst j
    simp
  · have hn : σ.symm j ≠ i := by
      intro he
      apply h
      calc
        j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
        _ = σ i := congrArg σ he
    simp [Function.comp_apply,Pi.single_apply,h,hn]

-- GRP-T-7.2: the product set HN is precisely the subgroup H ⊔ N.
theorem subgroup_product_membership (A N : Subgroup G) [N.Normal] (x : G) :
    x ∈ A ⊔ N ↔ ∃ a ∈ A, ∃ n ∈ N, a*n=x :=
  Subgroup.mem_sup_of_normal_right

-- GRP-P-10.4: the full cycle lengths also record the singleton cycles.
def fullCycleLengths {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) : Multiset ℕ :=
  σ.cycleType + Multiset.replicate (Fintype.card X - σ.cycleType.sum) 1

theorem full_cycle_lengths_conjugacy {X : Type*} [Fintype X] [DecidableEq X]
    (σ τ : Equiv.Perm X) :
    IsConj σ τ ↔ fullCycleLengths σ = fullCycleLengths τ := by
  constructor
  · intro h
    unfold fullCycleLengths
    rw [(permutation_conjugacy σ τ).mp h]
  · intro h
    apply (permutation_conjugacy σ τ).mpr
    have h' := congrArg (Multiset.filter (fun k : ℕ => 1 < k)) h
    have hf (π : Equiv.Perm X) :
        π.cycleType.filter (fun k => 1 < k) = π.cycleType := by
      apply Multiset.filter_eq_self.mpr
      intro k hk
      exact Equiv.Perm.one_lt_of_mem_cycleType hk
    have hz (n : ℕ) : (Multiset.replicate n 1).filter (fun k : ℕ => 1 < k) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro a ha
      rw [Multiset.eq_of_mem_replicate ha]
      decide
    simpa [fullCycleLengths,Multiset.filter_add,hf,hz] using h'

-- GRP-C-11.3: the center is nontrivial, not merely of divisible order.
theorem nontrivial_pgroup_center (p : ℕ) [Fact p.Prime] [Finite G]
    [Nontrivial G] (h : IsPGroup p G) :
    Nontrivial (Subgroup.center G) := h.center_nontrivial

-- GRP-W-10.5: choose explicit representatives and classify every element.
def s3Representative (i : Fin 3) : Symmetric 3 :=
  if i = 0 then 1 else if i = 1 then Equiv.swap 0 1
  else Equiv.swap 0 1 * Equiv.swap 1 2

theorem s3_representative_unique :
    ∀ x : Symmetric 3, ∃! i : Fin 3,
      ∃ g : Symmetric 3, g * s3Representative i * g⁻¹ = x := by
  unfold ExistsUnique
  decide

theorem s3_representative_sizes :
    ∀ i : Fin 3, (Finset.univ.filter
      (fun x : Symmetric 3 => ∃ g : Symmetric 3,
        g * s3Representative i * g⁻¹ = x)).card =
          (if i = 0 then 1 else if i = 1 then 3 else 2) := by
  decide

-- GRP-P-15.2: include cyclicity in the equivalence stated in the lecture.
theorem simple_abelian_iff_prime_cyclic (A : Type*) [CommGroup A] [Finite A] :
    IsSimpleGroup A ↔ (Nat.card A).Prime ∧ IsCyclic A := by
  rw [simple_abelian_iff_prime]
  exact ⟨fun h => ⟨h,prime_order_cyclic h⟩,And.left⟩

-- GRP-P-14.4: the image itself, with no extra surjectivity assumption.
theorem solvable_range [Group.IsSolvable G] (f : G →* H) :
    Group.IsSolvable f.range :=
  Group.isSolvable_of_surjective f.rangeRestrict_surjective

-- GRP-T-14.2: the abelianization is commutative explicitly.
theorem abelianization_commutative : IsMulCommutative (G ⧸ commutator G) :=
  (abelian_quotient_iff (commutator G)).mpr le_rfl

-- GRP-W-14.6: the first derived subgroup, with the zeroth term.
theorem s3_derived_series_start :
    Subgroup.derivedSeries (Symmetric 3) 0 = ⊤ ∧
    Subgroup.derivedSeries (Symmetric 3) 1 = Alternating 3 ∧
    Subgroup.derivedSeries (Symmetric 3) 2 = ⊥ := by
  exact ⟨rfl,(Subgroup.derivedSeries_one _).trans s3_derived_group,
    s3_second_derived_group⟩


-- GRP-D-8.4: the determinant is unchanged by inverting the permutation.
theorem lecture_perm_matrix_sign (n : ℕ) (σ : Symmetric n) :
    (lecturePermMatrix n σ).det = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  simp [lecturePermMatrix,Matrix.det_permutation,Equiv.Perm.sign_inv]

-- GRP-D-9.4: transitive means nonempty with a single orbit.
def LectureTransitive (G X : Type*) [Group G] [MulAction G X] : Prop :=
  Nonempty X ∧ ∀ x y : X, ∃ g : G, g • x = y

-- GRP-D-10.1: the conjugation action uses an explicit type tag in Mathlib.
theorem conjugation_action_formula (g x : G) :
    ConjAct.toConjAct g • x = g*x*g⁻¹ :=
  ConjAct.toConjAct_smul g x

-- GRP-P-10.2: define the action on the entire set of subgroups.
def subgroupConjugationAction (G : Type*) [Group G] : MulAction G (Subgroup G) where
  smul g A := A.map (MulAut.conj g)
  one_smul A := by
    change A.map (MulAut.conj (1 : G)) = A
    ext x
    simp [Subgroup.mem_map,MulAut.conj_apply]
  mul_smul g h A := by
    change A.map (MulAut.conj (g*h)).toMonoidHom =
      (A.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom
    rw [Subgroup.map_map]
    have he : (MulAut.conj (g*h)).toMonoidHom =
        (MulAut.conj g).toMonoidHom.comp (MulAut.conj h).toMonoidHom := by
      ext x
      simp [MulAut.conj_apply,mul_assoc,mul_inv_rev]
    rw [he]

theorem subgroup_action_stabilizer (A : Subgroup G) :
    letI : MulAction G (Subgroup G) := subgroupConjugationAction G
    MulAction.stabilizer G A = Subgroup.normalizer (A : Set G) := by
  letI : MulAction G (Subgroup G) := subgroupConjugationAction G
  ext g
  change A.map (MulAut.conj g) = A ↔ _
  exact subgroup_conjugation_stabilizer A g

-- GRP-P-10.4: the number of singleton cycles is the number of fixed points.
theorem full_cycle_lengths_partition {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) :
    fullCycleLengths σ = σ.partition.parts := by
  rw [Equiv.Perm.parts_partition,fullCycleLengths,Equiv.Perm.sum_cycleType]

-- GRP-T-11.5: the quotient form of Burnside's formula.
theorem burnside_quotient (X : Type*) [Fintype G] [MulAction G X]
    [Fintype (Quotient (MulAction.orbitRel G X))] [∀ g : G, Fintype (MulAction.fixedBy X g)] :
    Fintype.card (Quotient (MulAction.orbitRel G X)) =
      (∑ g : G, Fintype.card (MulAction.fixedBy X g)) / Fintype.card G := by
  rw [burnside_count X]
  simp

-- GRP-D-12.1: the subgroup of the prescribed order is Sylow, not just a p-subgroup.
noncomputable def sylow_of_card (p : ℕ) [Fact p.Prime] [Finite G]
    (A : Subgroup G) (h : Nat.card A = p ^ (Nat.card G).factorization p) :
    Sylow p G := Sylow.ofCard A h

-- GRP-T-3.4: existence and uniqueness in one declaration.
theorem cyclic_subgroup_exists_unique [Finite G] [IsCyclic G] (d : ℕ)
    (hd : d ∣ Nat.card G) :
    ∃! A : Subgroup G, Nat.card A = d := by
  obtain ⟨A,hA⟩ := cyclic_subgroup_exists d hd
  exact ⟨A,hA,fun B hB => cyclic_subgroup_unique B A (hB.trans hA.symm)⟩


-- GRP-D-8.1 / GRP-T-8.2: ordered cycle notation is the list of distinct
-- vertices read in cyclic order. The convention agrees with right-to-left
-- composition, and rotation of a list represents the same cycle.
def orderedCycle {X : Type*} [DecidableEq X] (l : List X) : Equiv.Perm X :=
  l.formPerm

theorem ordered_cycle_apply {X : Type*} [DecidableEq X] (l : List X)
    (h : l.Nodup) (i : ℕ) (hi : i < l.length) :
    orderedCycle l l[i] =
      l[(i + 1) % l.length]'(Nat.mod_lt _ (i.zero_le.trans_lt hi)) :=
  List.formPerm_apply_getElem l h i hi

theorem ordered_cycle_fixes_outside {X : Type*} [DecidableEq X] (l : List X)
    (x : X) (hx : x ∉ l) : orderedCycle l x = x :=
  List.formPerm_apply_of_notMem hx

theorem ordered_cycle_is_cycle {X : Type*} [DecidableEq X] (l : List X)
    (hl : l.Nodup) (hn : 2 ≤ l.length) :
    (orderedCycle l).IsCycle :=
  List.isCycle_formPerm hl hn

theorem ordered_cycle_rotate {X : Type*} [DecidableEq X] (l : List X)
    (hl : l.Nodup) (k : ℕ) :
    orderedCycle (l.rotate k) = orderedCycle l :=
  List.formPerm_rotate l hl k

theorem ordered_cycle_equality {X : Type*} [DecidableEq X] (l l' : List X)
    (hl : l.Nodup) (hl' : l'.Nodup) (h2 : 2 ≤ l.length) (h2' : 2 ≤ l'.length) :
    orderedCycle l = orderedCycle l' ↔ l ~r l' := by
  change l.formPerm = l'.formPerm ↔ _
  rw [List.formPerm_eq_formPerm_iff hl hl']
  constructor
  · rintro (h|h)
    · exact h
    · omega
  · exact Or.inl

-- GRP-T-9.5: every point lies in an orbit.
theorem orbits_cover {X : Type*} [MulAction G X] (x : X) :
    ∃ y : X, x ∈ MulAction.orbit G y :=
  ⟨x,⟨1,one_smul G x⟩⟩

-- GRP-T-12.4: bridge the exact prime-power decomposition of the order
-- in the manuscript to the cardinality of the Sylow subgroup and index.
theorem sylow_index_remainder [Finite G] (p a m : ℕ) [Fact p.Prime]
    (hG : Nat.card G = p^a*m) (hm : ¬ p ∣ m) (P : Sylow p G) :
    Nat.card P = p^a ∧ (P : Subgroup G).index = m := by
  have hp : p.Prime := Fact.out
  have hpow : p^a ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hm0 : m ≠ 0 := by
    intro hz
    apply hm
    rw [hz]
    exact dvd_zero p
  have hf : (Nat.card G).factorization p = a := by
    rw [hG,Nat.factorization_mul hpow hm0,hp.factorization_pow,
      Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hm,add_zero]
  have hc : Nat.card P = p^a := by rw [P.card_eq_multiplicity,hf]
  refine ⟨hc,?_⟩
  have h := (P : Subgroup G).card_mul_index
  change Nat.card P * (P : Subgroup G).index = Nat.card G at h
  rw [hc,hG] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hpow) h

theorem sylow_count_remainder [Finite G] (p a m : ℕ) [Fact p.Prime]
    (hG : Nat.card G = p^a*m) (hm : ¬ p ∣ m) (P : Sylow p G) :
    Nat.card (Sylow p G) = (Subgroup.normalizer (P : Set G)).index ∧
      Nat.card (Sylow p G) ∣ m ∧ Nat.card (Sylow p G) ≡ 1 [MOD p] := by
  have h := sylow_count p P
  rw [(sylow_index_remainder p a m hG hm P).2] at h
  exact h

-- GRP-C-13.2: remove the redundant product over all Sylow subgroups,
-- using uniqueness in a commutative group.
noncomputable def unique_dependent_group_product {ι : Type*} [Subsingleton ι]
    (i : ι) (B : ι → Type*) [∀ j, Group (B j)] :
    (∀ j, B j) ≃* B i where
  toFun f := f i
  invFun b j := (Subsingleton.elim i j) ▸ b
  left_inv f := by
    funext j
    have h : i = j := Subsingleton.elim _ _
    subst j
    rfl
  right_inv b := by simp
  map_mul' _ _ := rfl

noncomputable def chosen_sylow (A : Type*) [CommGroup A] [Finite A]
    (p : (Nat.card A).primeFactors) : Sylow p A := Classical.choice Sylow.nonempty

noncomputable def primary_decomposition_chosen (A : Type*) [CommGroup A] [Finite A] :
    (∀ p : (Nat.card A).primeFactors, chosen_sylow A p) ≃* A := by
  let E (p : (Nat.card A).primeFactors) :
      (∀ P : Sylow p A, P) ≃* chosen_sylow A p := by
    letI : Fact (Nat.Prime (p : ℕ)) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    let P := chosen_sylow A p
    letI : Unique (Sylow p A) := Sylow.unique_of_normal P inferInstance
    exact unique_dependent_group_product P (fun Q : Sylow p A => Q)
  exact (MulEquiv.piCongrRight E).symm.trans (primary_decomposition A)

-- Audit all declarations in this initial verification candidate; execution still required.
#print axioms LectureGroup
#print axioms LectureAbelian
#print axioms groupOrder
#print axioms unit_unique
#print axioms inverse_unique
#print axioms inverse_product
#print axioms cancellation
#print axioms integer_powers
#print axioms power_recursion
#print axioms integer_group
#print axioms vector_group
#print axioms field_units_group
#print axioms permutation_group
#print axioms matrix_group
#print axioms linear_automorphism_group
#print axioms real_matrix_noncommute
#print axioms LectureSubgroup
#print axioms subgroup_criterion
#print axioms generated
#print axioms generated_le_iff
#print axioms subgroup_intersection
#print axioms generated_as_intersection
#print axioms centerOf
#print axioms centralizerOf
#print axioms center_commutative
#print axioms centralizer_membership
#print axioms generatedBy
#print axioms elementOrder
#print axioms LectureCyclic
#print axioms powers_membership
#print axioms integer_subgroup_cyclic
#print axioms bezout_integer
#print axioms zpow_eq_iff_order_dvd
#print axioms cyclic_order
#print axioms infinite_order_powers
#print axioms cyclic_subgroup
#print axioms cyclic_subgroup_unique
#print axioms cyclic_subgroup_exists
#print axioms order_of_power
#print axioms order_of_integer_power
#print axioms leftCosetSet
#print axioms rightCosetSet
#print axioms cosetIndex
#print axioms coset_membership_equiv
#print axioms coset_equal_iff
#print axioms coset_equiv
#print axioms lagrange
#print axioms element_order_divides
#print axioms prime_order_cyclic
#print axioms index_multiplicative
#print axioms LectureNormal
#print axioms normal_conjugation
#print axioms normal_index_two
#print axioms quotient_group
#print axioms quotient_operations
#print axioms center_normal
#print axioms cyclic_center_quotient_comm
#print axioms zmod_cyclic
#print axioms zmod_card
#print axioms LectureHom
#print axioms LectureIso
#print axioms homKernel
#print axioms homImage
#print axioms hom_one_inv
#print axioms hom_kernel_normal
#print axioms hom_injective_iff
#print axioms inverse_iso_mul
#print axioms quotient_universal
#print axioms first_isomorphism
#print axioms determinant_multiplicative
#print axioms finite_cyclic_model
#print axioms infinite_cyclic_model
#print axioms quotient_subgroup_correspondence
#print axioms correspondence_map_comap
#print axioms second_isomorphism
#print axioms third_isomorphism
#print axioms product_group
#print axioms product_projection
#print axioms internal_direct_product
#print axioms chinese_remainder
#print axioms Symmetric
#print axioms transposition
#print axioms cyclicPermutation
#print axioms cycle_factor_unique
#print axioms permutation_order_lcm
#print axioms swaps_generate
#print axioms permSign
#print axioms Alternating
#print axioms alternating_kernel
#print axioms alternating_card
#print axioms three_cycles_generate
#print axioms dihedral_card
#print axioms LectureAction
#print axioms action_to_hom
#print axioms action_of_hom
#print axioms regular_perm_hom
#print axioms regular_perm_injective
#print axioms cayley_embedding
#print axioms orbitOf
#print axioms stabilizerOf
#print axioms orbit_stabilizer
#print axioms orbit_card_index
#print axioms coset_action
#print axioms coset_stabilizer
#print axioms conjugationAction
#print axioms normalizerOf
#print axioms conjugacyClasses
#print axioms normalizer_contains
#print axioms normal_in_normalizer
#print axioms orbit_partition_equiv
#print axioms permutation_conjugacy
#print axioms LecturePGroup
#print axioms fixedPointsOf
#print axioms pgroup_card_iff
#print axioms fixed_point_congruence
#print axioms pgroup_center_card
#print axioms cauchy
#print axioms burnside_count
#print axioms LectureSylow
#print axioms sylow_card
#print axioms sylow_exists
#print axioms sylow_prime_power_exists
#print axioms p_subgroup_contained
#print axioms sylow_conjugate
#print axioms sylow_count
#print axioms sylow_unique_iff_normal
#print axioms sylow_count_15_five
#print axioms sylow_count_15_three
#print axioms coprime_exponent_components
#print axioms coprime_exponent_intersection
#print axioms primary_decomposition
#print axioms abelian_prime_power_decomposition_with_trivial_factors
#print axioms torsionPart
#print axioms torsionPartEquiv
#print axioms torsion_count_invariant
#print axioms min_difference
#print axioms finite_abelian_cyclic_product
#print axioms commutatorElement
#print axioms derivedSubgroup
#print axioms derived_closure
#print axioms derived_normal
#print axioms abelian_quotient_iff
#print axioms abelianization_universal
#print axioms LectureDerivedSeries
#print axioms LectureSolvable
#print axioms solvable_iff_series
#print axioms solvable_subgroup
#print axioms solvable_image
#print axioms solvable_extension
#print axioms pgroup_solvable
#print axioms s3_solvable
#print axioms LectureSimple
#print axioms simple_abelian_iff_prime
#print axioms prime_square_commutative
#print axioms a5_simple
#print axioms a5_noncommutative
#print axioms alternating_not_solvable
#print axioms symmetric_not_solvable
#print axioms sign_surjective
#print axioms drop_trivial_factors
#print axioms finite_abelian_prime_power_existence
#print axioms minSum
#print axioms numberAbove
#print axioms minSum_succ
#print axioms numberAbove_succ
#print axioms exponents_recovered
#print axioms zmod_torsion_card
#print axioms pi_torsion_equiv
#print axioms pi_zmod_torsion_card
#print axioms same_prime_power_gcd
#print axioms prime_power_gcd
#print axioms torsion_prime_power_product
#print axioms exponentMultiset
#print axioms exponentMultiset_pos
#print axioms minSum_exponentMultiset
#print axioms prime_power_factor_uniqueness
#print axioms finite_abelian_p_decomposition
#print axioms finite_abelian_p_exponents_unique
#print axioms finite_abelian_classification
#print axioms group_order_fifteen_cyclic
#print axioms s3_group_card
#print axioms s3_conjugacy_class_sizes
#print axioms s3_center_trivial
#print axioms s3_derived_group
#print axioms s3_second_derived_group
#print axioms annihilatorSubgroup
#print axioms coprime_exponent_direct_product
#print axioms prime_square_noncyclic_exponent
#print axioms two_coordinate_add_equiv
#print axioms zmod_rank_two_add_equiv
#print axioms prime_square_group_classification
#print axioms prime_power_product_card
#print axioms exponentMultiset_sum
#print axioms positive_multiset_sum_zero
#print axioms positive_multiset_sum_one
#print axioms positive_multiset_sum_two
#print axioms positive_multiset_sum_three
#print axioms order72_factor_patterns
#print axioms real_gl2_noncommutative
#print axioms determinant_surjective
#print axioms gl_det_quotient_equiv
#print axioms determinant_kernel_description
#print axioms permutation_determinant_sign
#print axioms class_equation
#print axioms conjugacy_card_centralizer_index
#print axioms SignedLetters
#print axioms signed_word_inverse
#print axioms generated_signed_words
#print axioms integer_subgroup_nonnegative_generator
#print axioms left_cosets_cover
#print axioms left_cosets_disjoint_or_equal
#print axioms normal_iff_cosets
#print axioms integer_quotient_zmod
#print axioms integer_quotient_one_generates
#print axioms correspondence_comap_map
#print axioms correspondence_normal
#print axioms correspondence_inclusion
#print axioms action_of_hom_apply
#print axioms action_hom_roundtrip
#print axioms action_roundtrip_apply
#print axioms orbits_partition
#print axioms orbit_representative
#print axioms conjugation_stabilizer
#print axioms subgroup_conjugation_stabilizer
#print axioms rotationPerm
#print axioms reflectionPerm
#print axioms dihedralPermHom
#print axioms dihedralPerm_injective
#print axioms dihedral_generated
#print axioms dihedral_polygon_order
#print axioms exponent_fiber_card
#print axioms factor_index_equiv
#print axioms equal_factors_add_equiv
#print axioms order72Factors
#print axioms order72Index
#print axioms order72Prime
#print axioms order72Exponent
#print axioms Order72Model
#print axioms order72_models_valid
#print axioms order72_model_card
#print axioms order72_model_other_prime
#print axioms order72_model_matching
#print axioms order72_models_pairwise_nonisomorphic
#print axioms order72_classification
#print axioms cycle_factor_exists
#print axioms lecturePermMatrix
#print axioms lecture_perm_matrix_basis
#print axioms subgroup_product_membership
#print axioms fullCycleLengths
#print axioms full_cycle_lengths_conjugacy
#print axioms nontrivial_pgroup_center
#print axioms s3Representative
#print axioms s3_representative_unique
#print axioms s3_representative_sizes
#print axioms simple_abelian_iff_prime_cyclic
#print axioms solvable_range
#print axioms abelianization_commutative
#print axioms s3_derived_series_start
#print axioms lecture_perm_matrix_sign
#print axioms LectureTransitive
#print axioms conjugation_action_formula
#print axioms subgroupConjugationAction
#print axioms subgroup_action_stabilizer
#print axioms full_cycle_lengths_partition
#print axioms burnside_quotient
#print axioms sylow_of_card
#print axioms cyclic_subgroup_exists_unique
#print axioms orderedCycle
#print axioms ordered_cycle_apply
#print axioms ordered_cycle_fixes_outside
#print axioms ordered_cycle_is_cycle
#print axioms ordered_cycle_rotate
#print axioms ordered_cycle_equality
#print axioms orbits_cover
#print axioms sylow_index_remainder
#print axioms sylow_count_remainder
#print axioms unique_dependent_group_product
#print axioms chosen_sylow
#print axioms primary_decomposition_chosen
#eval IO.println "END GRP Verification 012"
end
end Tokuron.GRP
