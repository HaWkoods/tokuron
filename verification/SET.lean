import Mathlib

namespace Tokuron.SET

universe u v

-- SET-003: coverage of all 54 numbered theorem/proposition/corollary blocks; see audit map.
-- Types model a fixed universe of objects; Set α models subsets of α.
-- ZFC axioms and the equivalence of choice principles need a separate audit.

section Logic
variable (P Q : Prop)

theorem double_negation : (¬ ¬ P) ↔ P := by
  classical
  tauto

theorem logic_demorgan_and : (¬ (P ∧ Q)) ↔ (¬ P ∨ ¬ Q) := by
  classical
  tauto

theorem logic_demorgan_or : (¬ (P ∨ Q)) ↔ (¬ P ∧ ¬ Q) := by
  tauto

theorem implication_forms : ((P → Q) ↔ (¬ P ∨ Q)) ∧
    ((P → Q) ↔ (¬ Q → ¬ P)) := by
  classical
  tauto

theorem iff_forms : (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) := by
  tauto

theorem proof_by_contradiction (h : ¬ P → False) : P := by
  classical
  by_contra hn
  exact h hn

theorem quantifier_negation {α : Type*} (p : α → Prop) :
    (¬ (∀ x, p x)) ↔ ∃ x, ¬ p x := by
  classical
  push Not
  rfl

theorem exists_negation {α : Type*} (p : α → Prop) :
    (¬ ∃ x, p x) ↔ ∀ x, ¬ p x := by
  tauto

theorem natural_strong_induction (p : ℕ → Prop)
    (h : ∀ n, (∀ k < n, p k) → p n) : ∀ n, p n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih => exact h n ih

theorem natural_least_element (S : Set ℕ) (h : S.Nonempty) :
    ∃ n ∈ S, ∀ m ∈ S, n ≤ m := by
  classical
  have he : ∃ n, n ∈ S := h
  exact ⟨Nat.find he, Nat.find_spec he, fun m hm => Nat.find_min' he hm⟩

end Logic

section Sets
variable {α β γ δ : Type*}

theorem set_equality (A B : Set α) :
    A = B ↔ A ⊆ B ∧ B ⊆ A := by
  constructor
  · rintro rfl
    exact ⟨fun _ hx => hx, fun _ hx => hx⟩
  · exact fun h => le_antisymm h.1 h.2

theorem empty_set_unique (A : Set α) :
    (∀ x, x ∉ A) ↔ A = ∅ := by
  simp [Set.eq_empty_iff_forall_notMem]

theorem empty_subset (A : Set α) : (∅ : Set α) ⊆ A := by simp

theorem set_lattice_laws (A B C : Set α) :
    A ∪ B = B ∪ A ∧ A ∩ B = B ∩ A ∧
    (A ∪ B) ∪ C = A ∪ (B ∪ C) ∧
    (A ∩ B) ∩ C = A ∩ (B ∩ C) := by
  exact ⟨sup_comm _ _, inf_comm _ _, sup_assoc _ _ _, inf_assoc _ _ _⟩

theorem set_distributive (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) ∧
    A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  constructor <;> ext x <;> simp only [Set.mem_union, Set.mem_inter_iff] <;> tauto

theorem set_complement_laws (A B : Set α) :
    (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ ∧ (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
  classical
  constructor <;> ext x <;> simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff] <;> tauto

theorem subset_inter_union (A B : Set α) :
    (A ⊆ B ↔ A ∩ B = A) ∧ (A ⊆ B ↔ A ∪ B = B) := by
  constructor
  · constructor
    · intro h
      exact inf_eq_left.mpr h
    · intro h x hx
      have hm : x ∈ A ∩ B := h.symm ▸ hx
      exact hm.2
  · constructor
    · exact sup_eq_right.mpr
    · intro h x hx
      have hm : x ∈ A ∪ B := Or.inl hx
      exact h ▸ hm

theorem powerset_subset (A B : Set α) :
    A ⊆ B ↔ Set.powerset A ⊆ Set.powerset B := by
  constructor
  · intro h S hS
    exact hS.trans h
  · intro h
    exact h (show A ∈ Set.powerset A from fun _ hx => hx)

theorem powerset_inter (A B : Set α) :
    Set.powerset (A ∩ B) = Set.powerset A ∩ Set.powerset B := by
  ext S
  change (S ⊆ A ∩ B) ↔ (S ⊆ A ∧ S ⊆ B)
  exact Set.subset_inter_iff

theorem pair_equality (a c : α) (b d : β) :
    (a,b) = (c,d) ↔ a = c ∧ b = d := by simp

theorem product_union (A B : Set α) (C : Set β) :
    (A ∪ B) ×ˢ C = (A ×ˢ C) ∪ (B ×ˢ C) := by
  ext x
  simp only [Set.mem_prod, Set.mem_union]
  tauto

theorem product_inter (A B : Set α) (C : Set β) :
    (A ∩ B) ×ˢ C = (A ×ˢ C) ∩ (B ×ˢ C) := by
  ext x
  simp only [Set.mem_prod, Set.mem_inter_iff]
  tauto

theorem product_empty (A : Set α) (B : Set β) :
    A ×ˢ B = ∅ ↔ A = ∅ ∨ B = ∅ := by
  classical
  constructor
  · intro h
    by_cases ha : A = ∅
    · exact Or.inl ha
    · right
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨a, ha'⟩ := Set.ne_empty_iff_nonempty.mp ha
      have hm : (a,b) ∈ A ×ˢ B := ⟨ha',hb⟩
      rw [h] at hm
      exact hm
  · rintro (rfl | rfl) <;> simp

def relComp (R : α → β → Prop) (S : β → γ → Prop) : α → γ → Prop :=
  fun a c => ∃ b, R a b ∧ S b c

def relInv (R : α → β → Prop) : β → α → Prop := fun b a => R a b

theorem relation_composition_assoc (R : α → β → Prop)
    (S : β → γ → Prop) (T : γ → δ → Prop) :
    relComp (relComp R S) T = relComp R (relComp S T) := by
  funext a d
  apply propext
  constructor
  · rintro ⟨c, ⟨b, hab, hbc⟩, hcd⟩
    exact ⟨b, hab, c, hbc, hcd⟩
  · rintro ⟨b, hab, c, hbc, hcd⟩
    exact ⟨c, ⟨b, hab, hbc⟩, hcd⟩

theorem relation_inverse_composition (R : α → β → Prop)
    (S : β → γ → Prop) :
    relInv (relComp R S) = relComp (relInv S) (relInv R) := by
  funext c a
  apply propext
  constructor
  · rintro ⟨b, hab, hbc⟩
    exact ⟨b, hbc, hab⟩
  · rintro ⟨b, hbc, hab⟩
    exact ⟨b, hab, hbc⟩

end Sets

section Maps
variable {α β γ : Type*}

theorem map_extensionality (f g : α → β) : f = g ↔ ∀ a, f a = g a :=
  ⟨fun h a => congrFun h a, fun h => funext h⟩

theorem injective_fibers (f : α → β) :
    Function.Injective f ↔ ∀ b : β, ∀ x y : α, f x = b → f y = b → x = y := by
  constructor
  · intro h b x y hx hy
    exact h (hx.trans hy.symm)
  · intro h x y he
    exact h (f y) x y he rfl

theorem surjective_fibers (f : α → β) :
    Function.Surjective f ↔ ∀ b, (f ⁻¹' ({b} : Set β)).Nonempty := by
  simp [Function.Surjective, Set.Nonempty]

theorem composition_injective (f : α → β) (g : β → γ)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (g ∘ f) := hg.comp hf

theorem composition_surjective (f : α → β) (g : β → γ)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (g ∘ f) := hg.comp hf

theorem composition_injective_left (f : α → β) (g : β → γ)
    (h : Function.Injective (g ∘ f)) : Function.Injective f :=
  fun _ _ e => h (congrArg g e)

theorem composition_surjective_right (f : α → β) (g : β → γ)
    (h : Function.Surjective (g ∘ f)) : Function.Surjective g := by
  intro c
  obtain ⟨a, ha⟩ := h c
  exact ⟨f a, ha⟩

theorem inverse_exists_iff (f : α → β) :
    Function.Bijective f ↔ ∃ g : β → α,
      Function.LeftInverse g f ∧ Function.RightInverse g f := by
  classical
  constructor
  · intro h
    let e := Equiv.ofBijective f h
    exact ⟨e.symm, e.symm_apply_apply, e.apply_symm_apply⟩
  · rintro ⟨g, hl, hr⟩
    exact ⟨hl.injective, hr.surjective⟩

theorem inverse_unique (f : α → β) (g h : β → α)
    (hg : Function.LeftInverse g f) (hh : Function.RightInverse h f) : g = h := by
  funext b
  calc
    g b = g (f (h b)) := congrArg g (hh b).symm
    _ = h b := hg (h b)

theorem injection_left_inverse [Nonempty α] (f : α → β)
    (hf : Function.Injective f) : ∃ g : β → α, Function.LeftInverse g f := by
  classical
  exact ⟨Function.invFun f, Function.leftInverse_invFun hf⟩

theorem surjection_right_inverse (f : α → β)
    (hf : Function.Surjective f) : ∃ g : β → α, Function.RightInverse g f := by
  classical
  choose g hg using hf
  exact ⟨g,hg⟩

theorem image_union (f : α → β) (A B : Set α) :
    f '' (A ∪ B) = f '' A ∪ f '' B := Set.image_union _ _ _

theorem image_inter_subset (f : α → β) (A B : Set α) :
    f '' (A ∩ B) ⊆ f '' A ∩ f '' B := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩

theorem image_inter_injective (f : α → β) (hf : Function.Injective f) (A B : Set α) :
    f '' (A ∩ B) = f '' A ∩ f '' B := by
  apply le_antisymm (image_inter_subset f A B)
  rintro y ⟨⟨x,hx,rfl⟩,⟨z,hz,he⟩⟩
  exact ⟨x,⟨hx,hf he ▸ hz⟩,rfl⟩

theorem preimage_laws (f : α → β) (A B : Set β) :
    f ⁻¹' (A ∪ B) = f ⁻¹' A ∪ f ⁻¹' B ∧
    f ⁻¹' (A ∩ B) = f ⁻¹' A ∩ f ⁻¹' B ∧
    f ⁻¹' Aᶜ = (f ⁻¹' A)ᶜ := ⟨rfl,rfl,rfl⟩

theorem image_preimage (f : α → β) (B : Set β) :
    f '' (f ⁻¹' B) = B ∩ Set.range f := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx,⟨x,rfl⟩⟩
  · rintro ⟨hy,⟨x,rfl⟩⟩
    exact ⟨x,hy,rfl⟩

theorem preimage_image (f : α → β) (A : Set α) :
    A ⊆ f ⁻¹' (f '' A) := fun x hx => ⟨x,hx,rfl⟩

theorem preimage_image_injective (f : α → β) (hf : Function.Injective f) (A : Set α) :
    f ⁻¹' (f '' A) = A := by
  apply le_antisymm _ (preimage_image f A)
  rintro x ⟨y,hy,he⟩
  exact hf he ▸ hy

end Maps

section Families
variable {α β ι : Type*}

theorem family_demorgan_union (A : ι → Set α) :
    (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ := by
  ext x
  simp

theorem family_demorgan_inter (A : ι → Set α) :
    (⋂ i, A i)ᶜ = ⋃ i, (A i)ᶜ := by
  classical
  ext x
  simp

theorem family_preimage_union (f : α → β) (A : ι → Set β) :
    f ⁻¹' (⋃ i, A i) = ⋃ i, f ⁻¹' (A i) := by
  ext x
  simp

theorem family_preimage_inter (f : α → β) (A : ι → Set β) :
    f ⁻¹' (⋂ i, A i) = ⋂ i, f ⁻¹' (A i) := by
  ext x
  simp

theorem product_universal {A : ι → Type*} (f : ∀ i, α → A i) :
    ∃! g : α → ((i : ι) → A i), ∀ x i, g x i = f i x := by
  refine ⟨fun x i => f i x, fun _ _ => rfl, ?_⟩
  intro g hg
  funext x i
  exact hg x i

end Families

section Quotients
variable {α β : Type*} (s : Setoid α)

def eqClass (x : α) : Set α := {y | s.r y x}

theorem equivalence_class_eq (x y : α) :
    s.r x y ↔ eqClass s x = eqClass s y := by
  constructor
  · intro h
    ext z
    exact ⟨fun hz => s.trans hz h, fun hz => s.trans hz (s.symm h)⟩
  · intro h
    have hx : x ∈ eqClass s x := s.refl x
    rw [h] at hx
    exact hx

theorem equivalence_class_inter (x y : α) :
    s.r x y ↔ (eqClass s x ∩ eqClass s y).Nonempty := by
  constructor
  · intro h
    exact ⟨x,s.refl x,h⟩
  · rintro ⟨z,hzx,hzy⟩
    exact s.trans (s.symm hzx) hzy

theorem quotient_universal (f : α → β) :
    (∀ x y, s.r x y → f x = f y) ↔
      ∃! g : Quotient s → β, ∀ x, g (Quotient.mk s x) = f x := by
  constructor
  · intro h
    refine ⟨Quotient.lift f h, fun _ => rfl, ?_⟩
    intro g hg
    funext q
    induction q using Quotient.inductionOn with
    | _ x => exact hg x
  · rintro ⟨g,hg,_⟩ x y h
    rw [← hg x, ← hg y, Quotient.sound h]

end Quotients

section Orders
variable {α : Type*} [PartialOrder α]

theorem greatest_unique (a b : α)
    (ha : ∀ x, x ≤ a) (hb : ∀ x, x ≤ b) : a = b :=
  le_antisymm (hb a) (ha b)

theorem greatest_is_maximal (a : α) (ha : ∀ x, x ≤ a) :
    ∀ x, a ≤ x → x = a := fun x h => le_antisymm (ha x) h

theorem zorn_statement (h : ∀ C : Set α, IsChain (· ≤ ·) C → BddAbove C) :
    ∃ m : α, IsMax m := zorn_le h

end Orders

section Cardinality

theorem finite_pigeonhole {m n : ℕ} (f : Fin m → Fin n)
    (hf : Function.Injective f) : m ≤ n := by
  simpa using Fintype.card_le_of_injective f hf

theorem cantor_no_surjection {α : Type*} (f : α → Set α) :
    ¬ Function.Surjective f := by
  intro h
  obtain ⟨a,ha⟩ := h {x | x ∉ f x}
  have hmem : a ∈ f a ↔ a ∉ f a := by
    conv_lhs => rw [ha]
    rfl
  tauto

theorem countable_injection (α : Type*) :
    Countable α ↔ ∃ f : α → ℕ, Function.Injective f :=
  countable_iff_exists_injective α

theorem countable_surjection (α : Type*) [Nonempty α] :
    Countable α ↔ ∃ f : ℕ → α, Function.Surjective f :=
  countable_iff_exists_surjective

theorem countable_nat_product : Countable (ℕ × ℕ) := inferInstance

theorem countable_int : Countable ℤ := inferInstance

theorem countable_rat : Countable ℚ := inferInstance

theorem countable_union_nat {α : Type*} (A : ℕ → Set α)
    (h : ∀ n, (A n).Countable) : (⋃ n, A n).Countable :=
  Set.countable_iUnion h

theorem choice_product {ι : Type*} {A : ι → Type*}
    (h : ∀ i, Nonempty (A i)) : Nonempty ((i : ι) → A i) :=
  ⟨fun i => Classical.choice (h i)⟩

theorem cardinal_comparable (A B : Type u) :
    Cardinal.mk A ≤ Cardinal.mk B ∨ Cardinal.mk B ≤ Cardinal.mk A :=
  le_total _ _

theorem cardinal_cantor (A : Type*) :
    Cardinal.mk A < (2 : Cardinal) ^ Cardinal.mk A :=
  Cardinal.cantor _

theorem countable_cardinal_product :
    Cardinal.aleph0 * Cardinal.aleph0 = Cardinal.aleph0 :=
  Cardinal.aleph0_mul_eq le_rfl

theorem ultrafilter_finite_inter {α : Type*} (S : Set (Set α))
    (h : ∀ T : Finset (Set α), (↑T : Set (Set α)) ⊆ S →
      (⋂₀ (↑T : Set (Set α))).Nonempty) :
    ∃ F : Ultrafilter α, S ⊆ F.sets :=
  Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S h

end Cardinality


-- Completion of statement coverage. The explicit ZFSet model is used only
-- where the printed claim concerns material membership rather than typed subsets.
section CompletionLogicSets
variable {α β γ δ : Type*}

theorem subset_reflexive_transitive (A B C : Set α) :
    A ⊆ A ∧ (A ⊆ B → B ⊆ C → A ⊆ C) :=
  ⟨fun _ hx => hx, fun h k _ hx => k (h hx)⟩

theorem empty_set_exists_unique :
    ∃! A : Set α, ∀ x, x ∉ A := by
  refine ⟨∅, by simp, ?_⟩
  intro A h
  exact (empty_set_unique A).mp h

theorem russell_no_universal_set :
    ¬ ∃ U : ZFSet.{u}, ∀ x : ZFSet.{u}, x ∈ U := by
  rintro ⟨U, hU⟩
  let R := ZFSet.sep (fun x => x ∉ x) U
  have h : R ∈ R ↔ R ∈ U ∧ R ∉ R := ZFSet.mem_sep
  have hu := hU R
  tauto

theorem kuratowski_pair_equality (a b c d : ZFSet.{u}) :
    ZFSet.pair a b = ZFSet.pair c d ↔ a = c ∧ b = d :=
  ZFSet.pair_inj

theorem composition_assoc_identity (f : α → β) (g : β → γ) (h : γ → δ) :
    h ∘ (g ∘ f) = (h ∘ g) ∘ f ∧ f ∘ id = f ∧ id ∘ f = f :=
  ⟨rfl,rfl,rfl⟩

theorem left_inverse_injective (f : α → β) (g : β → α)
    (h : Function.LeftInverse g f) : Function.Injective f := h.injective

theorem right_inverse_surjective (f : α → β) (g : β → α)
    (h : Function.RightInverse g f) : Function.Surjective f := h.surjective

end CompletionLogicSets

section CompletionQuotients
variable {α β : Type*}

theorem equivalence_class_self (s : Setoid α) (x : α) :
    x ∈ eqClass s x := s.refl x

def IsPartition (D : Set (Set α)) : Prop :=
  (∀ S ∈ D, S.Nonempty) ∧ ∀ x : α, ∃! S : Set α, S ∈ D ∧ x ∈ S

theorem classes_partition (s : Setoid α) :
    IsPartition (Set.range (eqClass s)) := by
  constructor
  · rintro S ⟨x,rfl⟩
    exact ⟨x,s.refl x⟩
  · intro x
    refine ⟨eqClass s x, ⟨⟨x,rfl⟩,s.refl x⟩, ?_⟩
    rintro S ⟨⟨y,rfl⟩,hy⟩
    exact (equivalence_class_eq s x y).mp hy |>.symm

def partitionRelation (D : Set (Set α)) (x y : α) : Prop :=
  ∃ S ∈ D, x ∈ S ∧ y ∈ S

theorem partition_relation_equivalence (D : Set (Set α)) (h : IsPartition D) :
    Equivalence (partitionRelation D) := by
  constructor
  · intro x
    obtain ⟨S,hs,_⟩ := h.2 x
    exact ⟨S,hs.1,hs.2,hs.2⟩
  · rintro x y ⟨S,hs,hx,hy⟩
    exact ⟨S,hs,hy,hx⟩
  · rintro x y z ⟨S,hs,hx,hy⟩ ⟨T,ht,hy',hz⟩
    obtain ⟨U,_,hu⟩ := h.2 y
    have he : S = T := (hu S ⟨hs,hy⟩).trans (hu T ⟨ht,hy'⟩).symm
    exact ⟨S,hs,hx,he.symm ▸ hz⟩

theorem partition_recovered (D : Set (Set α)) (h : IsPartition D) :
    Set.range (fun x : α => {y | partitionRelation D y x}) = D := by
  ext S
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨T,hT,hu⟩ := h.2 x
    have he : {y | partitionRelation D y x} = T := by
      ext y
      constructor
      · rintro ⟨U,hU,hy,hx⟩
        exact hu U ⟨hU,hx⟩ ▸ hy
      · intro hy
        exact ⟨T,hT.1,hy,hT.2⟩
    change {y | partitionRelation D y x} ∈ D
    rw [he]
    exact hT.1
  · intro hs
    obtain ⟨x,hx⟩ := h.1 S hs
    refine ⟨x,?_⟩
    ext y
    constructor
    · rintro ⟨T,ht,hy,hx'⟩
      obtain ⟨U,_,hu⟩ := h.2 x
      have he : T = S := (hu T ⟨ht,hx'⟩).trans (hu S ⟨hs,hx⟩).symm
      exact he ▸ hy
    · intro hy
      exact ⟨S,hs,hy,hx⟩

theorem relation_recovered (s : Setoid α) (x y : α) :
    partitionRelation (Set.range (eqClass s)) x y ↔ s.r x y := by
  constructor
  · rintro ⟨S,⟨z,rfl⟩,hx,hy⟩
    exact s.trans hx (s.symm hy)
  · intro h
    exact ⟨eqClass s y,⟨y,rfl⟩,h,s.refl y⟩

def fiberSetoid (f : α → β) : Setoid α where
  r x y := f x = f y
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

def fiberFactor (f : α → β) : Quotient (fiberSetoid f) → Set.range f :=
  Quotient.lift (fun x => ⟨f x,⟨x,rfl⟩⟩)
    (fun _ _ h => Subtype.ext h)

theorem standard_factorization (f : α → β) :
    Function.Bijective (fiberFactor f) ∧
      ∀ x, (fiberFactor f (Quotient.mk (fiberSetoid f) x) : β) = f x := by
  refine ⟨⟨?_,?_⟩,fun _ => rfl⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        intro h
        exact Quotient.sound (congrArg Subtype.val h)
  · rintro ⟨b,x,rfl⟩
    exact ⟨Quotient.mk _ x,rfl⟩

end CompletionQuotients

section CompletionOrder
variable {α : Type*}

theorem maximal_total_is_greatest [LinearOrder α] (a : α)
    (h : ∀ x, a ≤ x → x = a) : ∀ x, x ≤ a := by
  intro x
  rcases le_total x a with hx | hx
  · exact hx
  · rw [h x hx]

theorem union_is_supremum (D : Set (Set α)) :
    IsLUB D (⋃₀ D) := by
  constructor
  · intro S hS
    exact Set.subset_sUnion_of_mem hS
  · intro S hS
    exact Set.sUnion_subset fun T hT => hS hT

theorem inter_is_infimum (D : Set (Set α)) :
    IsGLB D (⋂₀ D) := by
  constructor
  · intro S hS
    exact Set.sInter_subset_of_mem hS
  · intro S hS
    exact Set.subset_sInter fun T hT => hS hT

-- A well-order on a domain, written via its strict relation.
def WellOn (r : α → α → Prop) (S : Set α) : Prop :=
  (∀ x ∈ S, ¬ r x x) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, r x y → r y z → r x z) ∧
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r x y ∨ r y x) ∧
  (∀ T : Set α, T ⊆ S → T.Nonempty →
    ∃ m ∈ T, ∀ x ∈ T, x = m ∨ r m x)

theorem wellorder_subset (r : α → α → Prop) (S T : Set α)
    (h : WellOn r S) (hT : T ⊆ S) : WellOn r T := by
  refine ⟨?_,?_,?_,?_⟩
  · exact fun x hx => h.1 x (hT hx)
  · exact fun x hx y hy z hz => h.2.1 x (hT hx) y (hT hy) z (hT hz)
  · exact fun x hx y hy => h.2.2.1 x (hT hx) y (hT hy)
  · exact fun U hU hn => h.2.2.2 U (hU.trans hT) hn

theorem wellorder_initial_segment (r : α → α → Prop) (W S : Set α)
    (h : WellOn r W) (hs : S ⊆ W) (hp : S ≠ W)
    (hd : ∀ x ∈ S, ∀ y ∈ W, r y x → y ∈ S) :
    ∃! w : α, w ∈ W ∧ S = {x ∈ W | r x w} := by
  classical
  have hn : (W \ S).Nonempty := by
    by_contra h
    apply hp
    apply le_antisymm hs
    intro x hx
    by_contra hx'
    exact h ⟨x,hx,hx'⟩
  obtain ⟨w,hw,hmin⟩ := h.2.2.2 (W \ S) (fun _ hx => hx.1) hn
  have he : S = {x ∈ W | r x w} := by
    ext x
    constructor
    · intro hx
      refine ⟨hs hx,?_⟩
      have hn' : x ≠ w := fun e => hw.2 (e ▸ hx)
      rcases h.2.2.1 x (hs hx) w hw.1 hn' with hlt | hlt
      · exact hlt
      · exact False.elim (hw.2 (hd x hx w hw.1 hlt))
    · rintro ⟨hx,hlt⟩
      by_contra hx'
      rcases hmin x ⟨hx,hx'⟩ with e | hgt
      · exact h.1 w hw.1 (e ▸ hlt)
      · exact h.1 w hw.1 (h.2.1 w hw.1 x hx w hw.1 hgt hlt)
  refine ⟨w,⟨hw.1,he⟩,?_⟩
  rintro v ⟨hv,hv'⟩
  by_contra hne
  rcases h.2.2.1 v hv w hw.1 hne with hl | hl
  · have hm : v ∈ S := he.symm ▸ ⟨hv,hl⟩
    have : v ∈ {x ∈ W | r x v} := hv' ▸ hm
    exact h.1 v hv this.2
  · have hm : w ∈ S := hv'.symm ▸ ⟨hw.1,hl⟩
    exact hw.2 hm

-- Coherent restrictions of the merged relation; the chain is ordered by inclusion.
theorem wellorder_chain_union (r : α → α → Prop) (D : Set (Set α))
    (hW : ∀ S ∈ D, WellOn r S)
    (hc : ∀ S ∈ D, ∀ T ∈ D, S ⊆ T ∨ T ⊆ S)
    (hi : ∀ S ∈ D, ∀ T ∈ D, S ⊆ T →
      ∀ x ∈ S, ∀ y ∈ T, r y x → y ∈ S) :
    WellOn r (⋃₀ D) ∧
      ∀ S ∈ D, ∀ x ∈ S, ∀ y ∈ ⋃₀ D, r y x → y ∈ S := by
  classical
  have htwo : ∀ x ∈ ⋃₀ D, ∀ y ∈ ⋃₀ D,
      ∃ S ∈ D, x ∈ S ∧ y ∈ S := by
    intro x hx y hy
    obtain ⟨S,hs,hx⟩ := Set.mem_sUnion.mp hx
    obtain ⟨T,ht,hy⟩ := Set.mem_sUnion.mp hy
    rcases hc S hs T ht with h | h
    · exact ⟨T,ht,h hx,hy⟩
    · exact ⟨S,hs,hx,h hy⟩
  have hinit : ∀ S ∈ D, ∀ x ∈ S, ∀ y ∈ ⋃₀ D, r y x → y ∈ S := by
    intro S hs x hx y hy h
    obtain ⟨T,ht,hy⟩ := Set.mem_sUnion.mp hy
    rcases hc S hs T ht with hst | hts
    · exact hi S hs T ht hst x hx y hy h
    · exact hts hy
  refine ⟨⟨?_,?_,?_,?_⟩,hinit⟩
  · intro x hx
    obtain ⟨S,hs,hx⟩ := Set.mem_sUnion.mp hx
    exact (hW S hs).1 x hx
  · intro x hx y hy z hz hxy hyz
    obtain ⟨S,hs,hx,hy⟩ := htwo x hx y hy
    obtain ⟨T,ht,hz⟩ := Set.mem_sUnion.mp hz
    rcases hc S hs T ht with h | h
    · exact (hW T ht).2.1 x (h hx) y (h hy) z hz hxy hyz
    · exact (hW S hs).2.1 x hx y hy z (h hz) hxy hyz
  · intro x hx y hy hn
    obtain ⟨S,hs,hx,hy⟩ := htwo x hx y hy
    exact (hW S hs).2.2.1 x hx y hy hn
  · intro T hT hn
    obtain ⟨x,hx⟩ := hn
    obtain ⟨S,hs,hxs⟩ := Set.mem_sUnion.mp (hT hx)
    obtain ⟨m,hm,hmin⟩ := (hW S hs).2.2.2 (T ∩ S)
      (fun _ h => h.2) ⟨x,hx,hxs⟩
    refine ⟨m,hm.1,?_⟩
    intro y hy
    obtain ⟨U,hu,hm',hy'⟩ := htwo m (hT hm.1) y (hT hy)
    by_cases he : y = m
    · exact Or.inl he
    · rcases (hW U hu).2.2.1 y hy' m hm' he with hlt | hlt
      · have hys := hinit S hs m hm.2 y (hT hy) hlt
        rcases hmin y ⟨hy,hys⟩ with e | hgt
        · exact False.elim (he e)
        · exact False.elim ((hW S hs).1 m hm.2
            ((hW S hs).2.1 m hm.2 y hys m hm.2 hgt hlt))
      · exact Or.inr hlt

end CompletionOrder

section CompletionCardinal
variable {α β γ : Type u}

theorem equinumerosity_laws :
    Nonempty (α ≃ α) ∧
    (Nonempty (α ≃ β) → Nonempty (β ≃ α)) ∧
    (Nonempty (α ≃ β) → Nonempty (β ≃ γ) → Nonempty (α ≃ γ)) := by
  refine ⟨⟨Equiv.refl _⟩,?_,?_⟩
  · rintro ⟨e⟩
    exact ⟨e.symm⟩
  · rintro ⟨e⟩ ⟨f⟩
    exact ⟨e.trans f⟩

theorem embedding_laws :
    Nonempty (α ↪ α) ∧
    (Nonempty (α ↪ β) → Nonempty (β ↪ γ) → Nonempty (α ↪ γ)) := by
  refine ⟨⟨Function.Embedding.refl _⟩,?_⟩
  rintro ⟨e⟩ ⟨f⟩
  exact ⟨e.trans f⟩

theorem schroeder_bernstein {A : Type u} {B : Type v}
    (f : A → B) (g : B → A)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Nonempty (A ≃ B) := by
  exact Cardinal.lift_mk_eq'.mp (le_antisymm
    (Cardinal.lift_mk_le_lift_mk_of_injective hf)
    (Cardinal.lift_mk_le_lift_mk_of_injective hg))

theorem finite_subset (A B : Set α) (h : B.Finite) (hs : A ⊆ B) :
    A.Finite := h.subset hs

theorem finite_strict_subset (A B : Set α) (h : B.Finite) (hs : A ⊂ B) :
    Cardinal.mk A < Cardinal.mk B := Cardinal.card_lt_card_of_right_finite h hs

theorem finite_union (A B : Set α) (ha : A.Finite) (hb : B.Finite) :
    (A ∪ B).Finite := ha.union hb

theorem finite_product (A : Set α) (B : Set β) (ha : A.Finite) (hb : B.Finite) :
    (A ×ˢ B).Finite := ha.prod hb

theorem finite_disjoint_card_sum (A B : Set α) (h : Disjoint A B) :
    Cardinal.mk (A ∪ B : Set α) = Cardinal.mk A + Cardinal.mk B :=
  Cardinal.mk_union_of_disjoint h

theorem product_cardinality (A : Set α) (B : Set β) :
    Cardinal.mk (A ×ˢ B : Set (α × β)) = Cardinal.mk A * Cardinal.mk B :=
  Cardinal.mk_setProd A B

theorem countable_finite_or_denumerable :
    Countable α ↔ Finite α ∨ Nonempty (α ≃ ℕ) := by
  classical
  constructor
  · intro h
    by_cases hf : Finite α
    · exact Or.inl hf
    · right
      have : Infinite α := not_finite_iff_infinite.mp hf
      obtain ⟨f,hf'⟩ := (countable_injection α).mp h
      exact schroeder_bernstein f (Infinite.natEmbedding α) hf'
        (Infinite.natEmbedding α).injective
  · intro h
    rcases h with h | h
    · let : Finite α := h
      infer_instance
    · obtain ⟨e⟩ := h
      exact (countable_injection α).mpr ⟨e,e.injective⟩

theorem nat_product_denumerable : Nonempty ((ℕ × ℕ) ≃ ℕ) := by
  exact schroeder_bernstein (Classical.choose ((countable_injection (ℕ × ℕ)).mp countable_nat_product))
    (fun n => (n,0)) (Classical.choose_spec ((countable_injection (ℕ × ℕ)).mp countable_nat_product))
    (fun a b h => congrArg Prod.fst h)

theorem int_denumerable : Nonempty (ℤ ≃ ℕ) := by
  exact (countable_finite_or_denumerable.mp countable_int).resolve_left (not_finite_iff_infinite.mpr (inferInstance : Infinite ℤ))

theorem rat_denumerable : Nonempty (ℚ ≃ ℕ) := by
  exact (countable_finite_or_denumerable.mp countable_rat).resolve_left (not_finite_iff_infinite.mpr (inferInstance : Infinite ℚ))

theorem countable_product [Countable α] [Countable β] : Countable (α × β) := inferInstance

theorem finite_countable_product {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, Countable (A i)] : Countable ((i : ι) → A i) := by
  infer_instance

theorem specified_countable_union (A : ℕ → Set α) (f : ∀ n, ℕ → α)
    (h : ∀ n, (A n).Nonempty → Set.range (f n) = A n) :
    (⋃ n, A n).Countable := by
  apply Set.countable_iUnion
  intro n
  by_cases hn : (A n).Nonempty
  · rw [← h n hn]
    exact Set.countable_range _
  · have he : A n = ∅ := by
      by_contra hne
      exact hn (Set.ne_empty_iff_nonempty.mp hne)
    rw [he]
    exact Set.countable_empty

theorem cantor_powerset : Cardinal.mk α < Cardinal.mk (Set α) := by
  rw [Cardinal.mk_set]
  exact Cardinal.cantor _

theorem binary_sequences_uncountable : ¬ Countable (ℕ → Bool) := by
  intro h
  have hc := Cardinal.mk_le_aleph0_iff.mpr h
  rw [← Cardinal.power_def, Cardinal.mk_nat] at hc
  have hb : Cardinal.mk Bool = 2 := by simp
  rw [hb] at hc
  exact (Cardinal.cantor Cardinal.aleph0).not_ge hc

theorem infinite_nat_embedding [Infinite α] : Nonempty (ℕ ↪ α) :=
  ⟨Infinite.natEmbedding α⟩

theorem infinite_iff_proper_equinumerous_subset :
    Infinite α ↔ ∃ S : Set α, S ≠ Set.univ ∧ Nonempty (α ≃ S) := by
  classical
  constructor
  · intro h
    let : Infinite α := h
    let e := Infinite.natEmbedding α
    let f : α → α := fun x => if hx : x ∈ Set.range e then
      e (Classical.choose hx + 1) else x
    have hf : Function.Injective f := by
      intro x y he
      by_cases hx : x ∈ Set.range e <;> by_cases hy : y ∈ Set.range e
      · simp only [f, dite_eq_left hx, dite_eq_left hy] at he
        have hxy := Nat.add_right_cancel (e.injective he)
        rw [← Classical.choose_spec hx, ← Classical.choose_spec hy, hxy]
      · simp only [f,dite_eq_left hx,dite_eq_right hy] at he
        exact False.elim (hy ⟨_,he⟩)
      · simp only [f,dite_eq_right hx,dite_eq_left hy] at he
        exact False.elim (hx ⟨_,he.symm⟩)
      · simpa only [f,dite_eq_right hx,dite_eq_right hy] using he
    have hn : e 0 ∉ Set.range f := by
      rintro ⟨x,hx⟩
      by_cases h : x ∈ Set.range e
      · have he := e.injective (show e (Classical.choose h + 1) = e 0 by simpa only [f,dite_eq_left h] using hx)
        omega
      · exact h ⟨0,(show x = e 0 by simpa only [f,dite_eq_right h] using hx).symm⟩
    refine ⟨Set.range f,fun h => hn (h.symm ▸ Set.mem_univ _),?_⟩
    exact ⟨Equiv.ofInjective f hf⟩
  · rintro ⟨S,hS,⟨e⟩⟩
    by_contra hn
    have : Finite α := not_infinite_iff_finite.mp hn
    have hf : (Set.univ : Set α).Finite := Set.toFinite _
    have hs : S ⊂ (Set.univ : Set α) := lt_of_le_of_ne (Set.subset_univ _) hS
    have hlt := Cardinal.card_lt_card_of_right_finite hf hs
    rw [Cardinal.mk_univ, ← Cardinal.mk_congr e] at hlt
    exact (lt_irrefl _) hlt

end CompletionCardinal

section ChoiceAudit

def ChoiceU : Prop := ∀ (ι : Type u) (A : ι → Type u),
    (∀ i, Nonempty (A i)) → Nonempty ((i : ι) → A i)

def RightInverseU : Prop := ∀ (α β : Type u) (f : α → β),
    Function.Surjective f → ∃ g : β → α, Function.RightInverse g f

def WellOrderU : Prop := ∀ α : Type u,
    ∃ r : α → α → Prop, IsWellOrder α r

def ZornU : Prop := ∀ (α : Type u) [PartialOrder α],
    (∀ C : Set α, IsChain (· ≤ ·) C → BddAbove C) → ∃ m : α, IsMax m

theorem choice_to_right_inverse : ChoiceU.{u} → RightInverseU.{u} := by
  intro h α β f hf
  obtain ⟨g⟩ := h β (fun b => {a : α // f a = b}) (fun b => by
    obtain ⟨a,ha⟩ := hf b
    exact ⟨⟨a,ha⟩⟩)
  exact ⟨fun b => (g b).val,fun b => (g b).property⟩

theorem right_inverse_to_choice : RightInverseU.{u} → ChoiceU.{u} := by
  intro h ι A hA
  obtain ⟨g,hg⟩ := h (Sigma A) ι Sigma.fst (fun i => by
    obtain ⟨a⟩ := hA i
    exact ⟨⟨i,a⟩,rfl⟩)
  exact ⟨fun i => hg i ▸ (g i).snd⟩

theorem choice_right_inverse_equiv : ChoiceU.{u} ↔ RightInverseU.{u} :=
  ⟨choice_to_right_inverse,right_inverse_to_choice⟩

theorem wellordering_statement (α : Type u) :
    ∃ r : α → α → Prop, IsWellOrder α r := by
  obtain ⟨r,hr,_⟩ := Cardinal.exists_ord_eq α
  exact ⟨r,hr⟩

-- This establishes the equivalence of statements in ambient classical Lean,
-- not an axiom-independent proof of the implications between ZFC principles.
theorem choice_wellorder_zorn_classical :
    (ChoiceU.{u} ↔ WellOrderU.{u}) ∧ (WellOrderU.{u} ↔ ZornU.{u}) ∧
    (ZornU.{u} ↔ ChoiceU.{u}) := by
  have hc : ChoiceU.{u} := fun _ _ h => choice_product h
  have hw : WellOrderU.{u} := wellordering_statement
  have hz : ZornU.{u} := fun _ _ h => zorn_le h
  exact ⟨⟨fun _ => hw,fun _ => hc⟩,⟨fun _ => hz,fun _ => hw⟩,
    ⟨fun _ => hc,fun _ => hz⟩⟩

end ChoiceAudit

section CompletionArithmetic
variable {α β γ : Type u}

theorem cardinal_arithmetic_congruence (a b c d : Cardinal.{u})
    (h : a = c) (k : b = d) :
    a+b = c+d ∧ a*b = c*d ∧ a^b = c^d := by
  subst c
  subst d
  exact ⟨rfl,rfl,rfl⟩

theorem cardinal_multiplication_comm (a b : Cardinal.{u}) : a*b=b*a := mul_comm _ _

theorem cardinal_power_product (a b c : Cardinal.{u}) :
    c^(a*b) = (c^b)^a := by
  rw [mul_comm a b, Cardinal.power_mul]

theorem countable_cardinal_sum : Cardinal.aleph0 + Cardinal.aleph0 = Cardinal.aleph0 :=
  Cardinal.aleph0_add_aleph0

theorem continuum_cardinal_laws :
    Cardinal.aleph0 < Cardinal.continuum ∧
    Cardinal.continuum * Cardinal.continuum = Cardinal.continuum :=
  ⟨Cardinal.aleph0_lt_continuum,Cardinal.continuum_mul_self⟩

theorem nat_sequence_cardinality : Cardinal.mk (ℕ → ℕ) = Cardinal.continuum := by
  rw [← Cardinal.power_def, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]

end CompletionArithmetic

section CompletionFilters
open Filter
variable {α : Type*}

theorem filter_extension (F : Filter α) [NeBot F] :
    ∃ U : Ultrafilter α, (U : Filter α) ≤ F := Ultrafilter.exists_le F

theorem filter_finite_intersection (S : Set (Set α))
    (h : ∀ T : Finset (Set α), (↑T : Set (Set α)) ⊆ S →
      (⋂₀ (↑T : Set (Set α))).Nonempty) :
    ∃ F : Filter α, NeBot F ∧ S ⊆ F.sets := by
  obtain ⟨U,hU⟩ := ultrafilter_finite_inter S h
  exact ⟨U,inferInstance,hU⟩

theorem ultrafilter_dichotomy (U : Ultrafilter α) (S : Set α) :
    (S ∈ U ∨ Sᶜ ∈ U) ∧ ¬ (S ∈ U ∧ Sᶜ ∈ U) := by
  exact ⟨U.mem_or_compl_mem S,fun h => (Ultrafilter.compl_mem_iff_notMem.mp h.2) h.1⟩

theorem filter_dichotomy_ultrafilter (F : Filter α) [NeBot F]
    (h : ∀ S : Set α, S ∈ F ∨ Sᶜ ∈ F) :
    ∃ U : Ultrafilter α, (U : Filter α) = F := by
  refine ⟨Ultrafilter.ofComplNotMemIff F ?_,rfl⟩
  intro S
  constructor
  · intro hn
    exact (h S).resolve_right hn
  · intro hs hsc
    have he : (∅ : Set α) ∈ F := by
      simpa using Filter.inter_mem hs hsc
    exact Filter.empty_notMem F he

end CompletionFilters


section RemainingCoverage
variable {A : Type u}

theorem finite_size_unique {m n : ℕ} (e : A ≃ Fin m) (f : A ≃ Fin n) :
    m = n := by
  exact le_antisymm
    (finite_pigeonhole (e.symm.trans f) (e.symm.trans f).injective)
    (finite_pigeonhole (f.symm.trans e) (f.symm.trans e).injective)

theorem finite_indexed_union {ι : Type*} [Finite ι] (S : ι → Set A)
    (h : ∀ i, (S i).Finite) : (⋃ i, S i).Finite := by
  exact Set.finite_iUnion h

theorem finite_indexed_product {ι : Type*} [Finite ι] (B : ι → Type*)
    [∀ i, Finite (B i)] : Finite ((i : ι) → B i) := inferInstance

theorem countable_union_general {ι : Type*} [Countable ι] (S : ι → Set A)
    (h : ∀ i, (S i).Countable) : (⋃ i, S i).Countable :=
  Set.countable_iUnion h

-- The enumeration is given only for the nonempty members.
theorem specified_countable_union_dependent (S : ℕ → Set A)
    (f : ∀ n, (S n).Nonempty → ℕ → S n)
    (h : ∀ n hn, Function.Surjective (f n hn)) :
    (⋃ n, S n).Countable := by
  classical
  apply Set.countable_iUnion
  intro n
  by_cases hn : (S n).Nonempty
  · exact (Set.countable_iff_exists_surjective hn).mpr ⟨f n hn,h n hn⟩
  · have he : S n = ∅ := by
      by_contra hne
      exact hn (Set.ne_empty_iff_nonempty.mp hne)
    rw [he]
    exact Set.countable_empty

end RemainingCoverage

#print axioms double_negation
#print axioms logic_demorgan_and
#print axioms logic_demorgan_or
#print axioms implication_forms
#print axioms iff_forms
#print axioms proof_by_contradiction
#print axioms quantifier_negation
#print axioms exists_negation
#print axioms natural_strong_induction
#print axioms natural_least_element
#print axioms set_equality
#print axioms empty_set_unique
#print axioms empty_subset
#print axioms set_lattice_laws
#print axioms set_distributive
#print axioms set_complement_laws
#print axioms subset_inter_union
#print axioms powerset_subset
#print axioms powerset_inter
#print axioms pair_equality
#print axioms product_union
#print axioms product_inter
#print axioms product_empty
#print axioms relation_composition_assoc
#print axioms relation_inverse_composition
#print axioms map_extensionality
#print axioms injective_fibers
#print axioms surjective_fibers
#print axioms composition_injective
#print axioms composition_surjective
#print axioms composition_injective_left
#print axioms composition_surjective_right
#print axioms inverse_exists_iff
#print axioms inverse_unique
#print axioms injection_left_inverse
#print axioms surjection_right_inverse
#print axioms image_union
#print axioms image_inter_subset
#print axioms image_inter_injective
#print axioms preimage_laws
#print axioms image_preimage
#print axioms preimage_image
#print axioms preimage_image_injective
#print axioms family_demorgan_union
#print axioms family_demorgan_inter
#print axioms family_preimage_union
#print axioms family_preimage_inter
#print axioms product_universal
#print axioms equivalence_class_eq
#print axioms equivalence_class_inter
#print axioms quotient_universal
#print axioms greatest_unique
#print axioms greatest_is_maximal
#print axioms zorn_statement
#print axioms finite_pigeonhole
#print axioms cantor_no_surjection
#print axioms countable_injection
#print axioms countable_surjection
#print axioms countable_nat_product
#print axioms countable_int
#print axioms countable_rat
#print axioms countable_union_nat
#print axioms choice_product
#print axioms cardinal_comparable
#print axioms cardinal_cantor
#print axioms countable_cardinal_product
#print axioms ultrafilter_finite_inter

#print axioms subset_reflexive_transitive
#print axioms empty_set_exists_unique
#print axioms russell_no_universal_set
#print axioms kuratowski_pair_equality
#print axioms composition_assoc_identity
#print axioms left_inverse_injective
#print axioms right_inverse_surjective
#print axioms equivalence_class_self
#print axioms classes_partition
#print axioms partition_relation_equivalence
#print axioms partition_recovered
#print axioms relation_recovered
#print axioms standard_factorization
#print axioms maximal_total_is_greatest
#print axioms union_is_supremum
#print axioms inter_is_infimum
#print axioms wellorder_subset
#print axioms wellorder_initial_segment
#print axioms wellorder_chain_union
#print axioms equinumerosity_laws
#print axioms embedding_laws
#print axioms schroeder_bernstein
#print axioms finite_subset
#print axioms finite_strict_subset
#print axioms finite_union
#print axioms finite_product
#print axioms finite_disjoint_card_sum
#print axioms product_cardinality
#print axioms countable_finite_or_denumerable
#print axioms nat_product_denumerable
#print axioms int_denumerable
#print axioms rat_denumerable
#print axioms countable_product
#print axioms finite_countable_product
#print axioms specified_countable_union
#print axioms cantor_powerset
#print axioms binary_sequences_uncountable
#print axioms infinite_nat_embedding
#print axioms infinite_iff_proper_equinumerous_subset
#print axioms choice_to_right_inverse
#print axioms right_inverse_to_choice
#print axioms choice_right_inverse_equiv
#print axioms wellordering_statement
#print axioms choice_wellorder_zorn_classical
#print axioms cardinal_arithmetic_congruence
#print axioms cardinal_multiplication_comm
#print axioms cardinal_power_product
#print axioms countable_cardinal_sum
#print axioms continuum_cardinal_laws
#print axioms nat_sequence_cardinality
#print axioms filter_extension
#print axioms filter_finite_intersection
#print axioms ultrafilter_dichotomy
#print axioms filter_dichotomy_ultrafilter

#print axioms finite_size_unique
#print axioms finite_indexed_union
#print axioms finite_indexed_product
#print axioms countable_union_general
#print axioms specified_countable_union_dependent

#eval IO.println "END SET-003"
end Tokuron.SET
