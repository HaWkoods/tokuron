import Mathlib

namespace Tokuron.SET

-- SET-001: first statement audit, not a formalization of the printed proofs.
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
  push_neg
  rfl

theorem exists_negation {α : Type*} (p : α → Prop) :
    (¬ ∃ x, p x) ↔ ∀ x, ¬ p x := by
  tauto

theorem natural_strong_induction (p : ℕ → Prop)
    (h : ∀ n, (∀ k < n, p k) → p n) : ∀ n, p n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih => exact h n ih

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
  exact ⟨fun h => h ▸ ⟨Subset.rfl, Subset.rfl⟩, fun h => le_antisymm h.1 h.2⟩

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
  exact ⟨le_iff_inf_eq.symm, sup_eq_right.symm⟩

theorem powerset_subset (A B : Set α) :
    A ⊆ B ↔ Set.powerset A ⊆ Set.powerset B := by
  constructor
  · intro h S hS
    exact hS.trans h
  · intro h
    exact h (show A ∈ Set.powerset A from Subset.rfl)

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
      obtain ⟨a, ha'⟩ := Set.nonempty_iff_ne_empty.mpr ha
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

theorem cardinal_comparable (A B : Type*) :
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
  Filter.exists_ultrafilter_of_finite_inter_nonempty S h

end Cardinality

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

#eval IO.println "END SET-001"
end Tokuron.SET
