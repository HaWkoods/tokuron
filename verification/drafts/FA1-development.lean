import Mathlib
/- FA1: development only; Lean 4.36.0 / mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Not executed. These declarations are not full coverage. -/
noncomputable section
namespace Tokuron.FA1
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem extension (M : Subspace ℝ E) (f : StrongDual ℝ M) :
    ∃ g : StrongDual ℝ E, (∀ x : M, g x = f x) ∧ ‖g‖ = ‖f‖ :=
  exists_extension_norm_eq M f
theorem norming (x : E) (h : ‖x‖ ≠ 0) :
    ∃ g : StrongDual ℝ E, ‖g‖ = 1 ∧ g x = ‖x‖ :=
  exists_dual_vector ℝ x h
end Tokuron.FA1
#print axioms Tokuron.FA1.extension
#print axioms Tokuron.FA1.norming
