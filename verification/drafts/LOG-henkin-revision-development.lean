import Mathlib.ModelTheory.Satisfiability
/- Development only, not executed. Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Semantic components of LOG-C-14.3 and LOG-T-14.4 only.
Mathlib proves compactness using ultraproducts, not the present Henkin proof.
The custom natural deduction relation and syntactic completeness are not formalized here. -/
universe u v w
namespace Tokuron.LOG
open FirstOrder Language
variable {L : Language.{u,v}} {T : L.Theory}
theorem semantic_countermodel (φ : L.Sentence) :
    T ⊨ᵇ φ ↔ ¬ (T ∪ {φ.not}).IsSatisfiable :=
  Theory.models_iff_not_satisfiable φ
theorem semantic_compactness :
    T.IsSatisfiable ↔ T.IsFinitelySatisfiable :=
  Theory.isSatisfiable_iff_isFinitelySatisfiable
end Tokuron.LOG
#print axioms Tokuron.LOG.semantic_countermodel
#print axioms Tokuron.LOG.semantic_compactness
