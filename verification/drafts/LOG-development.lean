import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.ElementaryMaps

-- Draft candidates; no execution result.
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

-- Soundness and completeness for this custom syntax remain to be formalized.
#print axioms eval_agree
end Tokuron.LOG


-- Additional source-aligned candidates (not executed).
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
