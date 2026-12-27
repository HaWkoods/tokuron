import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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

/- Revision 3. No change-of-variables theorem in the following arguments. -/
open Topology TopologicalSpace
section Radon
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ ν : Measure Y} [μ.Regular]

/-- The positive-test comparison does not assume the open set has finite mass. -/
theorem cutoff_open_le
    (h : ∀ f : Y → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      (∫⁻ y, ENNReal.ofReal (f y) ∂μ) ≤ ∫⁻ y, ENNReal.ofReal (f y) ∂ν)
    {G : Set Y} (ho : IsOpen G) : μ G ≤ ν G := by
  rw [ho.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hKG => iSup_le fun hK => ?_
  obtain ⟨f, h1, hc, hs, hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK ho hKG
  calc
    μ K = ∫⁻ y, K.indicator 1 y ∂μ := (lintegral_indicator_one hK.measurableSet).symm
    _ ≤ ∫⁻ y, ENNReal.ofReal (f y) ∂μ := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ K
      · simp [hy, h1 hy]
      · simp [hy]
    _ ≤ ∫⁻ y, ENNReal.ofReal (f y) ∂ν :=
      h f f.continuous (hasCompactSupport_def.mpr hc) (fun y => (hb y).1)
    _ ≤ ∫⁻ y, G.indicator 1 y ∂ν := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ G
      · simpa [hy] using ENNReal.ofReal_le_ofReal (hb y).2
      · have hz : y ∉ tsupport (⇑f) := fun h' => hy (hs h')
        simp [hy, image_eq_zero_of_notMem_tsupport hz]
    _ = ν G := lintegral_indicator_one ho.measurableSet

theorem positive_test_ext [ν.Regular]
    (h : ∀ f : Y → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      (∫⁻ y, ENNReal.ofReal (f y) ∂μ) = ∫⁻ y, ENNReal.ofReal (f y) ∂ν) :
    μ = ν := by
  apply Measure.OuterRegular.ext_isOpen
  intro G ho
  exact le_antisymm (cutoff_open_le (fun f a b c => (h f a b c).le) ho)
    (cutoff_open_le (fun f a b c => (h f a b c).ge) ho)
end Radon

open scoped Convolution
/-- Test-function error when the kernel is supported in a small ball. -/
theorem averaging_error {k φ : X → ℝ} {x : X} {R ε : ℝ} (he : 0 ≤ ε)
    (hs : Function.support k ⊆ Metric.ball 0 R) (hn : ∀ u, 0 ≤ k u)
    (hi : ∫ u, k u = 1) (hc : Continuous φ)
    (hv : ∀ y ∈ Metric.ball x R, dist (φ y) (φ x) ≤ ε) :
    dist ((k ⋆ φ) x) (φ x) ≤ ε :=
  MeasureTheory.dist_convolution_le he hs hn hi hc.aestronglyMeasurable hv

/-- Pairing with a fixed test after exchanging the two integrals. -/
theorem two_pairing_limits {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y)
    (u v : ℕ → Y → ℝ) (f g c d : Y → ℝ)
    (h : ∀ i, (∫ y, u i y ∂μ) = ∫ y, v i y ∂ν)
    (hu : ∀ i, AEStronglyMeasurable (u i) μ) (hv : ∀ i, AEStronglyMeasurable (v i) ν)
    (hc : Integrable c μ) (hd : Integrable d ν)
    (huc : ∀ i, ∀ᵐ y ∂μ, ‖u i y‖ ≤ c y) (hvd : ∀ i, ∀ᵐ y ∂ν, ‖v i y‖ ≤ d y)
    (hf : ∀ᵐ y ∂μ, Tendsto (fun i => u i y) atTop (𝓝 (f y)))
    (hg : ∀ᵐ y ∂ν, Tendsto (fun i => v i y) atTop (𝓝 (g y))) :
    (∫ y, f y ∂μ) = ∫ y, g y ∂ν := by
  have hu' := tendsto_integral_of_dominated_convergence c hu hc huc hf
  have hv' := tendsto_integral_of_dominated_convergence d hv hd hvd hg
  have heq : (fun i => ∫ y, u i y ∂μ) = (fun i => ∫ y, v i y ∂ν) := funext h
  rw [heq] at hu'
  exact tendsto_nhds_unique hu' hv'

#print axioms cutoff_open_le
#print axioms positive_test_ext
#print axioms averaging_error
#print axioms two_pairing_limits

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
