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
