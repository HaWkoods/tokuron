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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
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

/- SPECIAL-002-L-2.3. Work on a measurable set E in the ambient space.
   The constant is chosen before the cover. No finiteness of either measure. -/
theorem patch_bound {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (c : ℝ≥0∞) (W : ℕ → Set α)
    (hW : ∀ i, MeasurableSet (W i))
    (hlocal : ∀ i, ∀ s : Set α, MeasurableSet s → s ⊆ W i → μ s ≤ c * ν s)
    (E : Set α) (hE : MeasurableSet E) (hcover : E ⊆ ⋃ i, W i) :
    μ E ≤ c * ν E := by
  let u : ℕ → Set α := fun i => E ∩ W i
  have hm : ∀ i, MeasurableSet (disjointed u i) :=
    MeasurableSet.disjointed fun i => hE.inter (hW i)
  have hu : (⋃ i, disjointed u i) = E := by
    rw [iUnion_disjointed]
    change (⋃ i, E ∩ W i) = E
    rw [← inter_iUnion, inter_eq_self_of_subset_left hcover]
  have hsum (ρ : Measure α) : ρ E = ∑' i, ρ (disjointed u i) := by
    exact (congrArg (fun s : Set α => ρ s) hu.symm).trans
      (measure_iUnion (disjoint_disjointed u) hm)
  rw [hsum μ, hsum ν, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i =>
    hlocal i _ (hm i) ((disjointed_subset u i).trans inter_subset_right)

#print axioms patch_bound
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
