import Mathlib.Order.Zorn
import Mathlib.Data.Set.Finite.Basic
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.ElementaryMaps

-- Development targets. See the dated LOG verification record for scope and results.
open FirstOrder
#check Language.Term
#check Language.BoundedFormula
#check Language.Term.relabel_id
#check Language.Term.realize_relabel
#check Language.BoundedFormula.realize_imp
#check Language.Theory.isSatisfiable_iff_isFinitelySatisfiable

namespace Tokuron.LOG
inductive Form where
  | atom : Nat → Form
  | bot : Form
  | imp : Form → Form → Form
  deriving DecidableEq

def eval (v : Nat → Bool) : Form → Bool
  | .atom i => v i
  | .bot => false
  | .imp a b => !(eval v a) || eval v b

def neg (a : Form) : Form := .imp a .bot

def atoms : Form → Finset Nat
  | .atom i => {i}
  | .bot => ∅
  | .imp a b => atoms a ∪ atoms b

theorem eval_agree (v w : Nat → Bool) (a : Form)
    (h : ∀ i ∈ atoms a, v i = w i) : eval v a = eval w a := by
  induction a with
  | atom i => exact h i (by simp [atoms])
  | bot => rfl
  | imp a b ha hb =>
    simp only [eval]
    rw [ha (fun i hi => h i (by simp [atoms, hi])),
      hb (fun i hi => h i (by simp [atoms, hi]))]

inductive Derives : Set Form → Form → Prop
  | hyp {Γ a} : a ∈ Γ → Derives Γ a
  | impI {Γ a b} : Derives (insert a Γ) b → Derives Γ (.imp a b)
  | impE {Γ a b} : Derives Γ (.imp a b) → Derives Γ a → Derives Γ b
  | botE {Γ a} : Derives Γ .bot → Derives Γ a
  | classical {Γ a} : Derives (insert (neg a) Γ) .bot → Derives Γ a

-- Propositional soundness and completeness for this relation are proved below.
#print axioms Form
#print axioms eval
#print axioms neg
#print axioms atoms
#print axioms Derives
#print axioms eval_agree
end Tokuron.LOG


-- Additional source-aligned candidates.
#check FirstOrder.Language.Term.subst
#check FirstOrder.Language.Term.realize_subst
#check FirstOrder.Language.BoundedFormula.Realize
#check FirstOrder.Language.BoundedFormula.realize_bot
#check FirstOrder.Language.BoundedFormula.realize_not
#check FirstOrder.Language.BoundedFormula.realize_bdEqual
#check FirstOrder.Language.Theory.IsSatisfiable
#check FirstOrder.Language.Theory.IsFinitelySatisfiable
#check FirstOrder.Language.Theory.exists_large_model_of_infinite_model

namespace Tokuron.LOG
open FirstOrder
theorem term_substitution_semantics {L : Language} {α β M : Type*}
    [L.Structure M] (t : L.Term α) (σ : α → L.Term β) (v : β → M) :
    (t.subst σ).realize v = t.realize (fun a => (σ a).realize v) :=
  Language.Term.realize_subst

theorem semantic_compactness {L : Language} (T : L.Theory) :
    T.IsSatisfiable ↔ T.IsFinitelySatisfiable :=
  Language.Theory.isSatisfiable_iff_isFinitelySatisfiable

#print axioms term_substitution_semantics
#print axioms semantic_compactness
end Tokuron.LOG

#check FirstOrder.Language.elementaryDiagram
#check FirstOrder.Language.ElementaryEmbedding.ofModelsElementaryDiagram
#check FirstOrder.Language.Embedding.isElementary_of_exists

-- LOG-T-1.3. Form is the syntax tree. A property is external to that syntax.
-- The correspondence of trees with parsed strings is a separate question (1.2).
namespace Tokuron.LOG

theorem form_induction (P : Form → Prop)
    (atom : ∀ i : Nat, P (.atom i)) (bot : P .bot)
    (imp : ∀ A B : Form, P A → P B → P (.imp A B)) (C : Form) : P C := by
  induction C with
  | atom i => exact atom i
  | bot => exact bot
  | imp A B hA hB => exact imp A B hA hB

theorem form_closed (U : Set Form)
    (atom : ∀ i : Nat, Form.atom i ∈ U) (bot : Form.bot ∈ U)
    (imp : ∀ A B : Form, A ∈ U → B ∈ U → Form.imp A B ∈ U) :
    U = Set.univ := by
  apply Set.ext
  intro C
  exact ⟨fun _ => Set.mem_univ C,
    fun _ => form_induction (fun A => A ∈ U) atom bot imp C⟩

-- LOG-P-1.4. Apply 1.3 with the property "g and the recursive map agree at A".
def formFold {S : Type*} (a : Nat → S) (b : S) (m : S → S → S) : Form → S
  | .atom i => a i
  | .bot => b
  | .imp A B => m (formFold a b m A) (formFold a b m B)

theorem form_recursion {S : Type*} (a : Nat → S) (b : S) (m : S → S → S) :
    ∃! f : Form → S, (∀ i, f (.atom i) = a i) ∧ f .bot = b ∧
      (∀ A B, f (.imp A B) = m (f A) (f B)) := by
  refine ⟨formFold a b m, ⟨fun _ => rfl, rfl, fun _ _ => rfl⟩, ?_⟩
  rintro g ⟨ha, hb, hm⟩
  funext C
  refine form_induction (fun A => g A = formFold a b m A) ha hb ?_ C
  intro A B hA hB
  exact (hm A B).trans (congrArg₂ m hA hB)

-- LOG-P-6.4 (induction part). In arity zero the premise on children is vacuous.
theorem term_closed {L : Language} {α : Type*} (U : Set (L.Term α))
    (var_mem : ∀ x : α, Language.Term.var x ∈ U)
    (func_mem : ∀ (n : Nat) (f : L.Functions n) (ts : Fin n → L.Term α),
      (∀ i, ts i ∈ U) → Language.Term.func f ts ∈ U) :
    ∀ t : L.Term α, t ∈ U := by
  intro t
  induction t with
  | var x => exact var_mem x
  | func f ts ih => exact func_mem _ f ts ih

#print axioms form_induction
#print axioms form_closed
#print axioms formFold
#print axioms form_recursion
#print axioms term_closed
end Tokuron.LOG

-- LOG-P-6.6. Analogue for Mathlib's indexed bound variables (not an encoding theorem).
namespace Tokuron.LOG
open FirstOrder.Language
theorem bounded_closed {L : Language} {α : Type*}
    (U : ∀ n, Set (L.BoundedFormula α n))
    (hb : ∀ n, BoundedFormula.falsum ∈ U n)
    (he : ∀ n (s t : L.Term (α ⊕ Fin n)), BoundedFormula.equal s t ∈ U n)
    (hr : ∀ n k (R : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n)),
      BoundedFormula.rel R ts ∈ U n)
    (hi : ∀ n (A B : L.BoundedFormula α n), A ∈ U n → B ∈ U n →
      BoundedFormula.imp A B ∈ U n)
    (ha : ∀ n (B : L.BoundedFormula α (n+1)), B ∈ U (n+1) →
      BoundedFormula.all B ∈ U n) :
    ∀ n (A : L.BoundedFormula α n), A ∈ U n := by
  intro n A
  induction A with
  | falsum => exact hb _
  | equal s t => exact he _ s t
  | rel R ts => exact hr _ _ R ts
  | imp A B hA hB => exact hi _ A B hA hB
  | all B hB => exact ha _ B hB

#print axioms bounded_closed
end Tokuron.LOG

-- LOG-D-1.1 / LOG-D-1.7: the same expression, two different questions.
namespace Tokuron.LOG

def hasArrow : Form → Prop
  | .atom _ => False
  | .bot => False
  | .imp _ _ => True

theorem shape_example :
    ∃ A : Form, hasArrow A ∧ eval (fun _ => true) A = false ∧
      eval (fun _ => false) A = true :=
  ⟨.imp (.atom 0) .bot, True.intro, rfl, rfl⟩

-- LOG-D-2.1: formula satisfaction, satisfaction of a context, consequence.
def Holds (v : Nat → Bool) (A : Form) : Prop := eval v A = true
def Satisfies (v : Nat → Bool) (Γ : Set Form) : Prop := ∀ A ∈ Γ, Holds v A
def Entails (Γ : Set Form) (A : Form) : Prop := ∀ v, Satisfies v Γ → Holds v A
def Sat (Γ : Set Form) : Prop := ∃ v, Satisfies v Γ

variable {A B : Form} {Γ Δ : Set Form} {v : Nat → Bool}

theorem holds_imp : Holds v (.imp A B) ↔ (Holds v A → Holds v B) := by
  unfold Holds
  rw [eval]
  cases eval v A <;> cases eval v B <;> decide

theorem holds_neg : Holds v (neg A) ↔ ¬ Holds v A := by
  rw [neg, holds_imp]
  simp [Holds, eval]

theorem sat_insert : Satisfies v (insert A Γ) ↔ Holds v A ∧ Satisfies v Γ := by
  constructor
  · intro h
    exact ⟨h A (Set.mem_insert A Γ), fun B hB => h B (Set.mem_insert_of_mem A hB)⟩
  · rintro ⟨hA, hΓ⟩ B (rfl | hB)
    · exact hA
    · exact hΓ B hB

theorem counterexample : Entails Γ A ↔ ¬ Sat (insert (neg A) Γ) := by
  constructor
  · rintro h ⟨v, hv⟩
    obtain ⟨hn, hΓ⟩ := sat_insert.mp hv
    exact holds_neg.mp hn (h v hΓ)
  · intro h v hv
    by_contra hn
    exact h ⟨v, sat_insert.mpr ⟨holds_neg.mpr hn, hv⟩⟩

theorem unsat_bot : ¬ Sat Γ ↔ Entails Γ .bot := by
  constructor
  · exact fun h v hv => (h ⟨v,hv⟩).elim
  · rintro h ⟨v, hv⟩
    have absurdity := h v hv
    cases absurdity

theorem semantic_deduction : Entails (insert A Γ) B ↔ Entails Γ (.imp A B) :=
  ⟨fun h v hv => holds_imp.mpr (fun ha => h v (sat_insert.mpr ⟨ha,hv⟩)),
   fun h v hv => holds_imp.mp (h v (sat_insert.mp hv).2) (sat_insert.mp hv).1⟩

-- LOG-P-3.3: the larger context may depend on the last rule.
theorem Derives.weaken (d : Derives Γ A) (inc : Γ ⊆ Δ) : Derives Δ A := by
  induction d generalizing Δ with
  | hyp h => exact .hyp (inc h)
  | impI _ ih => exact .impI (ih (Set.insert_subset_insert inc))
  | impE _ _ ih ik => exact .impE (ih inc) (ik inc)
  | botE _ ih => exact .botE (ih inc)
  | classical _ ih => exact .classical (ih (Set.insert_subset_insert inc))

theorem Derives.add (d : Derives Γ A) (B : Form) : Derives (insert B Γ) A :=
  d.weaken (Set.subset_insert B Γ)

-- Remove the discharged assumption from the finite support, then add it locally.
theorem discharge_support {D : Set Form} (fin : D.Finite) (inc : D ⊆ insert A Γ)
    (d : Derives D B) :
    ∃ F : Set Form, F.Finite ∧ F ⊆ Γ ∧ Derives (insert A F) B := by
  refine ⟨D \ {A}, fin.subset Set.sdiff_subset, ?_, d.weaken ?_⟩
  · rintro C ⟨hc,hne⟩
    rcases inc hc with eq | h
    · exact (hne eq).elim
    · exact h
  · intro C hc
    by_cases h : C = A
    · exact Or.inl h
    · exact Or.inr ⟨hc,h⟩

theorem Derives.finite_support (d : Derives Γ A) :
    ∃ F : Set Form, F.Finite ∧ F ⊆ Γ ∧ Derives F A := by
  induction d with
  | @hyp Γ A h => exact ⟨{A}, Set.finite_singleton A, Set.singleton_subset_iff.mpr h,
      .hyp (Set.mem_singleton A)⟩
  | impI _ ih =>
    obtain ⟨D,hf,hs,hd⟩ := ih
    obtain ⟨F,ff,fs,fd⟩ := discharge_support hf hs hd
    exact ⟨F,ff,fs,.impI fd⟩
  | impE _ _ ih ik =>
    obtain ⟨F,hf,hs,hd⟩ := ih
    obtain ⟨G,kf,ks,kd⟩ := ik
    exact ⟨F ∪ G,hf.union kf,Set.union_subset hs ks,
      .impE (hd.weaken Set.subset_union_left) (kd.weaken Set.subset_union_right)⟩
  | botE _ ih =>
    obtain ⟨F,hf,hs,hd⟩ := ih
    exact ⟨F,hf,hs,.botE hd⟩
  | classical _ ih =>
    obtain ⟨D,hf,hs,hd⟩ := ih
    obtain ⟨F,ff,fs,fd⟩ := discharge_support hf hs hd
    exact ⟨F,ff,fs,.classical fd⟩

theorem deduction : Derives (insert A Γ) B ↔ Derives Γ (.imp A B) :=
  ⟨Derives.impI, fun h => .impE (h.add A) (.hyp (Set.mem_insert A Γ))⟩

theorem cut (ha : Derives Γ A) (hb : Derives (insert A Γ) B) : Derives Γ B :=
  .impE (.impI hb) ha

theorem negation_rules :
    (Derives (insert A Γ) .bot → Derives Γ (neg A)) ∧
    (Derives Γ A → Derives Γ (neg A) → Derives Γ .bot) :=
  ⟨Derives.impI, fun h h' => .impE h' h⟩

theorem by_cases_rule (h : Derives (insert A Γ) B) (k : Derives (insert (neg A) Γ) B) :
    Derives Γ B := by
  let D := insert (neg B) Γ
  have nb : Derives D (neg B) := .hyp (Set.mem_insert _ _)
  have inc : Γ ⊆ D := Set.subset_insert _ _
  have ha : Derives D (neg A) :=
    .impI (.impE (nb.add A) (h.weaken (Set.insert_subset_insert inc)))
  exact .classical (.impE nb (cut ha (k.weaken (Set.insert_subset_insert inc))))

-- LOG-T-4.1. The induction predicate ranges over *all* contexts and valuations.
theorem Derives.sound (d : Derives Γ A) : Entails Γ A := by
  induction d with
  | hyp h => exact fun _ hv => hv _ h
  | impI _ ih => exact semantic_deduction.mp ih
  | impE _ _ ih ik => exact fun v hv => holds_imp.mp (ih v hv) (ik v hv)
  | botE _ ih => exact fun v hv => (unsat_bot.mpr ih ⟨v,hv⟩).elim
  | classical _ ih => exact counterexample.mpr (unsat_bot.mpr ih)

-- LOG-D-5.1 through LOG-T-5.3.
def Consistent (Γ : Set Form) : Prop := ¬ Derives Γ .bot

theorem consistent_extension (h : Consistent Γ) (A : Form) :
    Consistent (insert A Γ) ∨ Consistent (insert (neg A) Γ) := by
  by_cases hh : Derives (insert A Γ) .bot
  · exact Or.inr (fun k => h (cut (A := neg A) (.impI hh) k))
  · exact Or.inl hh

theorem chain_cover {c : Set (Set Form)} (hc : IsChain (· ⊆ ·) c) (ne : c.Nonempty)
    {F : Set Form} (fin : F.Finite) (sub : F ⊆ ⋃₀ c) : ∃ D ∈ c, F ⊆ D := by
  induction F, fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨D,hD⟩ := ne
    exact ⟨D,hD,Set.empty_subset _⟩
  | @insert A F _ _ ih =>
    obtain ⟨D,hD,d⟩ := ih (fun _ h => sub (Or.inr h))
    obtain ⟨E,hE,e⟩ := Set.mem_sUnion.mp (sub (Set.mem_insert A F))
    obtain ⟨G,hG,ad,ae⟩ := hc.directedOn D hD E hE
    exact ⟨G,hG,Set.insert_subset (ae e) (d.trans ad)⟩

theorem lindenbaum (h : Consistent Γ) :
    ∃ D, Γ ⊆ D ∧ Maximal Consistent D := by
  apply zorn_subset_nonempty {S : Set Form | Consistent S} _ Γ h
  intro c hsub hc ne
  refine ⟨⋃₀ c, ?_, fun _ hD => Set.subset_sUnion_of_mem hD⟩
  intro d
  obtain ⟨F,hf,hs,hd⟩ := Derives.finite_support d
  obtain ⟨D,hD,inc⟩ := chain_cover hc ne hf hs
  exact (show Consistent D from hsub hD) (hd.weaken inc)

-- LOG-P-5.4.
theorem mem_iff_provable (hm : Maximal Consistent Δ) : A ∈ Δ ↔ Derives Δ A := by
  refine ⟨Derives.hyp, fun d => hm.mem_of_prop_insert ?_⟩
  exact fun h => hm.1 (cut d h)

theorem neg_mem_iff (hm : Maximal Consistent Δ) : neg A ∈ Δ ↔ A ∉ Δ := by
  constructor
  · exact fun hn ha => hm.1 (.impE (.hyp hn) (.hyp ha))
  · intro h
    rcases consistent_extension hm.1 A with hx | hx
    · exact (h (hm.mem_of_prop_insert hx)).elim
    · exact hm.mem_of_prop_insert hx

theorem imp_mem_iff (hm : Maximal Consistent Δ) : Form.imp A B ∈ Δ ↔ (A ∈ Δ → B ∈ Δ) := by
  constructor
  · exact fun hi ha => (mem_iff_provable hm).mpr (.impE (.hyp hi) (.hyp ha))
  · intro h
    apply (mem_iff_provable hm).mpr
    apply Derives.impI
    by_cases ha : A ∈ Δ
    · exact (Derives.hyp (h ha)).add A
    · have dn := Derives.hyp ((neg_mem_iff hm).mpr ha)
      exact .botE (.impE (dn.add A) (.hyp (Set.mem_insert A Δ)))

-- LOG-T-5.5 to LOG-C-5.8.
noncomputable def canonical (Δ : Set Form) (i : Nat) : Bool := by
  classical
  exact decide (Form.atom i ∈ Δ)

theorem truth (hm : Maximal Consistent Δ) (C : Form) :
    Holds (canonical Δ) C ↔ C ∈ Δ := by
  induction C with
  | atom i => simp [Holds,eval,canonical]
  | bot =>
    have hn : Form.bot ∉ Δ := fun hb => hm.1 (.hyp hb)
    simp [Holds,eval,hn]
  | imp A B ih ik => rw [holds_imp, ih, ik, imp_mem_iff hm]

theorem consistent_sat (h : Consistent Γ) : Sat Γ := by
  obtain ⟨D,sub,hm⟩ := lindenbaum h
  exact ⟨canonical D, fun A ha => (truth hm A).mpr (sub ha)⟩

theorem completeness (h : Entails Γ A) : Derives Γ A := by
  by_contra d
  have c : Consistent (insert (neg A) Γ) := fun e => d (.classical e)
  exact counterexample.mp h (consistent_sat c)

theorem compactness : Sat Γ ↔ ∀ F : Set Form, F.Finite → F ⊆ Γ → Sat F := by
  constructor
  · rintro ⟨v,hv⟩ F _ sub
    exact ⟨v,fun A ha => hv A (sub ha)⟩
  · intro h
    by_contra hn
    obtain ⟨F,fin,inc,d⟩ := (completeness (unsat_bot.mp hn)).finite_support
    exact unsat_bot.mpr d.sound (h F fin inc)

theorem finite_entailment (h : Entails Γ A) :
    ∃ F : Set Form, F.Finite ∧ F ⊆ Γ ∧ Entails F A := by
  obtain ⟨F,fin,inc,d⟩ := (completeness h).finite_support
  exact ⟨F,fin,inc,d.sound⟩

#print axioms hasArrow
#print axioms shape_example
#print axioms Holds
#print axioms Satisfies
#print axioms Entails
#print axioms Sat
#print axioms holds_imp
#print axioms holds_neg
#print axioms sat_insert
#print axioms counterexample
#print axioms unsat_bot
#print axioms semantic_deduction
#print axioms Derives.weaken
#print axioms Derives.add
#print axioms discharge_support
#print axioms Derives.finite_support
#print axioms deduction
#print axioms cut
#print axioms negation_rules
#print axioms by_cases_rule
#print axioms Derives.sound
#print axioms Consistent
#print axioms consistent_extension
#print axioms chain_cover
#print axioms lindenbaum
#print axioms mem_iff_provable
#print axioms neg_mem_iff
#print axioms imp_mem_iff
#print axioms canonical
#print axioms truth
#print axioms consistent_sat
#print axioms completeness
#print axioms compactness
#print axioms finite_entailment
end Tokuron.LOG

namespace Tokuron.LOG

-- LOG-D-4.2 through LOG-C-4.5. A total valuation restricts to a row on W.
-- Only the literals indexed by W are present in the context.
def literal (v : Nat → Bool) (i : Nat) : Form :=
  if v i = true then .atom i else neg (.atom i)

def row (v : Nat → Bool) (W : Finset Nat) : Set Form :=
  {A | ∃ i ∈ W, literal v i = A}

theorem valuation_derivation (v : Nat → Bool) (A : Form) (Γ : Set Form)
    (inc : ∀ i ∈ atoms A, literal v i ∈ Γ) :
    (Holds v A → Derives Γ A) ∧ (¬ Holds v A → Derives Γ (neg A)) := by
  induction A with
  | atom i =>
    have h := inc i (by simp [atoms])
    constructor
    · intro hv
      exact .hyp (by simpa [literal, show v i = true from hv] using h)
    · intro hv
      exact .hyp (by simpa [literal, show ¬ v i = true from hv] using h)
  | bot => exact ⟨(fun h => by cases h), fun _ => .impI (.hyp (Set.mem_insert _ _))⟩
  | imp A B ih ik =>
    obtain ⟨a,na⟩ := ih (fun i hi => inc i (by simp [atoms,hi]))
    obtain ⟨b,nb⟩ := ik (fun i hi => inc i (by simp [atoms,hi]))
    rw [holds_imp]
    constructor
    · intro h
      apply Derives.impI
      by_cases ha : Holds v A
      · exact (b (h ha)).add A
      · exact .botE (.impE ((na ha).add A) (.hyp (Set.mem_insert _ _)))
    · intro hn
      have ha : Holds v A := by
        by_contra ht
        exact hn (fun h => (ht h).elim)
      have hb : ¬ Holds v B := fun h => hn (fun _ => h)
      exact .impI (.impE ((nb hb).add (.imp A B))
        (.impE (.hyp (Set.mem_insert _ _)) ((a ha).add (.imp A B))))

theorem literal_row (v : Nat → Bool) (W : Finset Nat) (A : Form) (sub : atoms A ⊆ W) :
    (Holds v A → Derives (row v W) A) ∧ (¬ Holds v A → Derives (row v W) (neg A)) :=
  valuation_derivation v A _ (fun i hi => ⟨i,sub hi,rfl⟩)

theorem remove_row (A : Form) (W : Finset Nat)
    (h : ∀ v, Derives (row v W) A) : Derives ∅ A := by
  induction W using Finset.induction_on with
  | empty =>
    exact (h (fun _ => false)).weaken (by simp [row])
  | @insert i W _ ih =>
    apply ih
    intro v
    have branch (b : Bool) :
        Derives (insert (if b = true then Form.atom i else neg (.atom i)) (row v W)) A := by
      let w : Nat → Bool := fun j => if j = i then b else v j
      apply (h w).weaken
      rintro _ ⟨j,hj,rfl⟩
      by_cases eq : j = i
      · subst j
        exact Or.inl (by simp [literal,w])
      · exact Or.inr ⟨j,(Finset.mem_insert.mp hj).resolve_left eq,by simp [literal,w,eq]⟩
    exact by_cases_rule (A := .atom i) (branch true) (branch false)

theorem tautology {A : Form} (h : Entails ∅ A) : Derives ∅ A := by
  apply remove_row A (atoms A)
  intro v
  exact (literal_row v (atoms A) A (fun _ hi => hi)).1 (h v (by simp [Satisfies]))

-- Independent finite proof: this does not invoke the maximal-set argument.
theorem finite_completeness {Γ : Set Form} (fin : Γ.Finite) {A : Form} (h : Entails Γ A) :
    Derives Γ A := by
  induction Γ, fin using Set.Finite.induction_on generalizing A with
  | empty => exact tautology h
  | insert _ _ ih => exact deduction.mpr (ih (semantic_deduction.mp h))

theorem finite_unsat {Γ : Set Form} (fin : Γ.Finite) :
    ¬ Sat Γ ↔ Derives Γ .bot :=
  ⟨fun h => finite_completeness fin (unsat_bot.mp h), fun h => unsat_bot.mpr h.sound⟩

#print axioms literal
#print axioms row
#print axioms valuation_derivation
#print axioms literal_row
#print axioms remove_row
#print axioms tautology
#print axioms finite_completeness
#print axioms finite_unsat

-- LOG-P-6.4: recursion on terms, with functions of arity zero included.
open FirstOrder.Language
variable {L : Language} {α β γ S M : Type*}

def termFold (a : α → S) (m : ∀ {n}, L.Functions n → (Fin n → S) → S) : L.Term α → S
  | .var x => a x
  | .func f ts => m f (fun i => termFold a m (ts i))

theorem term_recursion (a : α → S) (m : ∀ {n}, L.Functions n → (Fin n → S) → S) :
    ∃! g : L.Term α → S, (∀ x, g (.var x) = a x) ∧
      (∀ {n} (f : L.Functions n) (ts : Fin n → L.Term α),
        g (.func f ts) = m f (fun i => g (ts i))) := by
  refine ⟨termFold a m, ⟨fun _ => rfl, fun {_} _ _ => rfl⟩, ?_⟩
  rintro g ⟨hvar,hfunc⟩
  funext t
  induction t with
  | var x => exact hvar x
  | func f ts ih => exact (hfunc f ts).trans (congrArg (m f) (funext ih))

-- LOG-P-7.4. The second substitution acts on the images of the first.
theorem compose_subst (t : L.Term α) (σ : α → L.Term β) (τ : β → L.Term γ) :
    (t.subst σ).subst τ = t.subst (fun x => (σ x).subst τ) := by
  induction t with
  | var => rfl
  | func f ts ih => exact congrArg (Term.func f) (funext ih)

variable [L.Structure M]

theorem term_coincidence [DecidableEq α] (t : L.Term α) (v w : α → M)
    (h : ∀ x ∈ t.varFinset, v x = w x) : t.realize v = t.realize w := by
  have hv := Term.realize_restrictVar (t := t) (f := id) (v := fun i => v i) v (fun _ => rfl)
  have hw := Term.realize_restrictVar (t := t) (f := id) (v := fun i => v i) w
    (fun i => h i i.property)
  exact hv.symm.trans hw

theorem formula_coincidence [DecidableEq α] {n : Nat} (φ : L.BoundedFormula α n)
    (v w : α → M) (xs : Fin n → M) (h : ∀ x ∈ φ.freeVarFinset, v x = w x) :
    φ.Realize v xs ↔ φ.Realize w xs := by
  have hv := BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
    (v := fun i => v i) (xs := xs) v (fun _ => rfl)
  have hw := BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
    (v := fun i => v i) (xs := xs) w (fun i => h i i.property)
  exact hv.symm.trans hw

-- Free indices and bound indices occupy different summands.
theorem formula_substitution {n : Nat} (φ : L.BoundedFormula α n)
    (σ : α → L.Term β) (v : β → M) (xs : Fin n → M) :
    (φ.subst σ).Realize v xs ↔ φ.Realize (fun x => (σ x).realize v) xs :=
  BoundedFormula.realize_subst

#print axioms termFold
#print axioms term_recursion
#print axioms compose_subst
#print axioms term_coincidence
#print axioms formula_coincidence
#print axioms formula_substitution
end Tokuron.LOG

-- LOG 2026-12-17. Read a formula using ordinary propositions, keeping
-- syntax, truth under one valuation, and validity as separate objects.
namespace Tokuron.LOG

def reading (P : Nat → Prop) : Form → Prop
  | .atom i => P i
  | .bot => False
  | .imp A B => reading P A → reading P B

-- LOG-P-1.14. Only the letters actually occurring in the tree matter.
theorem holds_iff_reading (P : Nat → Prop) (v : Nat → Bool) (A : Form)
    (h : ∀ i ∈ atoms A, v i = true ↔ P i) :
    Holds v A ↔ reading P A := by
  induction A with
  | atom i => exact h i (by simp [atoms])
  | bot => simp [Holds, eval, reading]
  | imp A B ha hb =>
    have a := ha (fun i hi => h i (by simp [atoms, hi]))
    have b := hb (fun i hi => h i (by simp [atoms, hi]))
    rw [holds_imp, reading, a, b]

-- D-2.1. Agreement under every valuation does not imply syntactic identity.
theorem distinct_equivalent_formulas (i : Nat) :
    Form.atom i ≠ neg (neg (.atom i)) ∧
    ∀ v : Nat → Bool, Holds v (.atom i) ↔ Holds v (neg (neg (.atom i))) := by
  constructor
  · intro h
    cases h
  · intro v
    rw [holds_neg, holds_neg, Classical.not_not]

-- D-3.1 and T-4.1. A tree witnesses derivability. The statement about
-- every valuation follows by a theorem about trees.
theorem identity_proof (A : Form) : Derives ∅ (.imp A A) :=
  .impI (.hyp (Set.mem_insert A ∅))

theorem identity_valid (A : Form) : Entails ∅ (.imp A A) :=
  (identity_proof A).sound

theorem true_but_not_valid (i : Nat) :
    Holds (fun _ => true) (.atom i) ∧ ¬ Entails ∅ (.atom i) := by
  refine ⟨rfl, fun h => ?_⟩
  have bad := h (fun _ => false) (by simp [Satisfies])
  cases bad

#print axioms reading
#print axioms holds_iff_reading
#print axioms distinct_equivalent_formulas
#print axioms identity_proof
#print axioms identity_valid
#print axioms true_but_not_valid
end Tokuron.LOG

-- LOG-W-8.12. One closed sentence, two interpretations of its domain.
namespace Tokuron.LOG.OrderExample
open FirstOrder Language

inductive Relation : Nat → Type where
  | lt : Relation 2

def lang : Language := ⟨fun _ => Empty, Relation⟩
def less : lang.Relations 2 := Relation.lt

def interpret {M : Type} [LT M] : ∀ {n}, Relation n → (Fin n → M) → Prop
  | _, .lt, t => t 0 < t 1

local instance orderInterpretation {M : Type} [LT M] : lang.Structure M where
  funMap := fun {_} f => Empty.elim f
  RelMap := @interpret M _

def higher : lang.Sentence :=
  BoundedFormula.all (BoundedFormula.ex
    (less.boundedFormula₂ (.var (.inr 0)) (.var (.inr 1))))

theorem meaning (M : Type) [LT M] :
    M ⊨ higher ↔ ∀ x : M, ∃ y : M, x < y := by
  simp only [higher, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inr]
  exact Iff.rfl

theorem two_structures : (Nat ⊨ higher) ∧ ¬ (Fin 2 ⊨ higher) := by
  constructor
  · exact (meaning Nat).mpr (fun x => ⟨x + 1, Nat.lt_succ_self x⟩)
  · intro h
    obtain ⟨y, hy⟩ := (meaning (Fin 2)).mp h 1
    exact Nat.not_le_of_lt y.isLt (show 2 ≤ y.val from hy)

#print axioms lang
#print axioms less
#print axioms interpret
#print axioms orderInterpretation
#print axioms higher
#print axioms meaning
#print axioms two_structures
end Tokuron.LOG.OrderExample
