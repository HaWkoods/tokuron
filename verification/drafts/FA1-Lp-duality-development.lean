import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
/- Development only, not executed. Lean 4.36.0 / mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
This verifies only the signed-measure density step of the planned Lp duality proof,
not the construction of the measure from a functional, gluing, or the main theorem. -/
noncomputable section
open MeasureTheory
open MeasureTheory.VectorMeasure
namespace Tokuron.FA1
variable {α : Type*} [MeasurableSpace α]
theorem duality_signed_density_step (s : SignedMeasure α) (μ : Measure α)
    [SigmaFinite μ] (h : s ≪ᵥ μ.toENNRealVectorMeasure) :
    μ.withDensityᵥ (s.rnDeriv μ) = s :=
  SignedMeasure.withDensityᵥ_rnDeriv_eq s μ h
end Tokuron.FA1
#print axioms Tokuron.FA1.duality_signed_density_step
