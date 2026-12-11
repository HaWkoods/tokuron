import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral

open Set
namespace Tokuron.CAL2.Expansion

-- Partial formal development; not yet executed.
theorem product_contDiff {n : WithTop ℕ∞} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x => f x * g x) :=
  hf.mul hg

theorem convex_of_second_deriv {D : Set ℝ} (hD : Convex ℝ D)
    {f : ℝ → ℝ} (hf : ContinuousOn f D)
    (hf' : DifferentiableOn ℝ f (interior D))
    (hf'' : DifferentiableOn ℝ (deriv f) (interior D))
    (hn : ∀ x ∈ interior D, 0 ≤ deriv^[2] f x) :
    ConvexOn ℝ D f :=
  convexOn_of_deriv2_nonneg hD hf hf' hf'' hn

end Tokuron.CAL2.Expansion
#print axioms Tokuron.CAL2.Expansion.product_contDiff
#print axioms Tokuron.CAL2.Expansion.convex_of_second_deriv
