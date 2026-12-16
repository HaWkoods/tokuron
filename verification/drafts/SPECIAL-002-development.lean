import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/- Development diagnostics. Existing general change of variables is used to
   check the targets, not to justify the elementary routes of the manuscript. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal MeasureTheory
noncomputable section
namespace Tokuron.ChangeVariables
variable {n : ℕ}
local notation "X" => (Fin n → ℝ)


theorem completed_image {U : Set (Fin n → ℝ)} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    {D : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))}
    (hU : NullMeasurableSet U volume)
    (hd : ∀ x ∈ U, HasFDerivWithinAt T (D x) U x) (hi : Set.InjOn T U) :
    NullMeasurableSet (T '' U) volume :=
  MeasureTheory.nullMeasurable_image_of_fderivWithin volume hU hd hi

theorem volume_identity {U : Set (Fin n → ℝ)} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    {D : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))}
    (hU : NullMeasurableSet U volume)
    (hd : ∀ x ∈ U, HasFDerivWithinAt T (D x) U x) (hi : Set.InjOn T U) :
    volume (T '' U) = ∫⁻ x in U, ENNReal.ofReal |(D x).det| :=
  (MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image₀ volume hU hd hi).symm

theorem positive_integral {U : Set (Fin n → ℝ)} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    {D : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))}
    (hU : MeasurableSet U)
    (hd : ∀ x ∈ U, HasFDerivWithinAt T (D x) U x) (hi : Set.InjOn T U) (g : X → ℝ≥0∞) :
    ∫⁻ y in T '' U, g y = ∫⁻ x in U, ENNReal.ofReal |(D x).det| * g (T x) :=
  MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU hd hi g

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
theorem integrability_iff {U : Set (Fin n → ℝ)} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    {D : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))}
    (hU : MeasurableSet U)
    (hd : ∀ x ∈ U, HasFDerivWithinAt T (D x) U x) (hi : Set.InjOn T U) (g : X → F) :
    IntegrableOn g (T '' U) ↔ IntegrableOn (fun x => |(D x).det| • g (T x)) U :=
  MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU hd hi g

theorem integral_identity {U : Set (Fin n → ℝ)} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    {D : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))}
    (hU : MeasurableSet U)
    (hd : ∀ x ∈ U, HasFDerivWithinAt T (D x) U x) (hi : Set.InjOn T U) (g : X → F) :
    ∫ y in T '' U, g y = ∫ x in U, |(D x).det| • g (T x) :=
  MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hU hd hi g

theorem linear_volume (B : X ≃L[ℝ] X) (s : Set X) :
    volume (B '' s) = ENNReal.ofReal |LinearMap.det (B : X →ₗ[ℝ] X)| * volume s :=
  Measure.addHaar_image_continuousLinearEquiv volume B s

theorem tonelli_swap (g : X × X → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ x, ∫⁻ y, g (x,y)) = ∫⁻ y, ∫⁻ x, g (x,y) := by
  let μ : Measure X := volume
  exact (lintegral_prod (μ := μ) (ν := μ) g hg.aemeasurable).symm.trans
    (lintegral_prod_symm (μ := μ) (ν := μ) g hg.aemeasurable)

theorem fatou_lower_bound (g : X → ℝ≥0∞) (f : ℕ → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (h : ∀ x, g x ≤ liminf (fun i => f i x) atTop) :
    (∫⁻ x, g x) ≤ liminf (fun i => ∫⁻ x, f i x) atTop :=
  (lintegral_mono h).trans (lintegral_liminf_le hf)

theorem geometric_bound {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {s : Set Y} {f : Y → Z} {K : ℝ≥0} (h : LipschitzOnWith K f s)
    {d : ℝ} (hd : 0 ≤ d) :
    μH[d] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μH[d] s :=
  h.hausdorffMeasure_image_le hd

#print axioms completed_image
#print axioms volume_identity
#print axioms positive_integral
#print axioms integrability_iff
#print axioms integral_identity
#print axioms linear_volume
#print axioms tonelli_swap
#print axioms fatou_lower_bound
#print axioms geometric_bound
end Tokuron.ChangeVariables
