import Mathlib

open Set Filter MeasureTheory
open scoped ENNReal MeasureTheory Topology

namespace Tokuron.ANA2

variable {α β : Type*}

theorem caratheodory_null (m : OuterMeasure α) {s : Set α} (h : m s = 0) :
    m.IsCaratheodory s :=
  m.isCaratheodory_of_measure_eq_zero h

theorem caratheodory_countable_union (m : OuterMeasure α) {s : ℕ → Set α}
    (h : ∀ n, m.IsCaratheodory (s n)) : m.IsCaratheodory (⋃ n, s n) :=
  m.isCaratheodory_iUnion h

theorem lebesgue_interval (a b : ℝ) :
    volume (Icc a b) = ENNReal.ofReal (b - a) :=
  Real.volume_Icc

variable [MeasurableSpace α] [MeasurableSpace β]

theorem nonnegative_integral_mono (μ : Measure α) {f g : α → ℝ≥0∞}
    (h : f ≤ g) : (∫⁻ x, f x ∂μ) ≤ ∫⁻ x, g x ∂μ :=
  lintegral_mono h

theorem monotone_convergence (μ : Measure α) {f : ℕ → α → ℝ≥0∞}
    (hm : ∀ n, Measurable (f n)) (h : Monotone f) :
    (∫⁻ x, ⨆ n, f n x ∂μ) = ⨆ n, ∫⁻ x, f n x ∂μ :=
  lintegral_iSup hm h

theorem fatou (μ : Measure α) {f : ℕ → α → ℝ≥0∞}
    (hm : ∀ n, Measurable (f n)) :
    (∫⁻ x, liminf (fun n => f n x) atTop ∂μ) ≤
      liminf (fun n => ∫⁻ x, f n x ∂μ) atTop :=
  lintegral_liminf_le hm

theorem dominated_nonnegative (μ : Measure α) {f : ℕ → α → ℝ≥0∞} {g : α → ℝ≥0∞}
    (bound : α → ℝ≥0∞) (hm : ∀ n, Measurable (f n))
    (hb : ∀ n, f n ≤ᵐ[μ] bound) (hfin : (∫⁻ x, bound x ∂μ) ≠ ∞)
    (hc : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫⁻ x, f n x ∂μ) atTop (𝓝 (∫⁻ x, g x ∂μ)) :=
  tendsto_lintegral_of_dominated_convergence bound hm hb hfin hc

theorem integral_linearity_add (μ : Measure α) {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x + g x ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ :=
  integral_add hf hg

theorem integral_order (μ : Measure α) {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (h : f ≤ᵐ[μ] g) :
    (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ :=
  integral_mono_ae hf hg h

theorem product_rectangle (μ : Measure α) (ν : Measure β) [SigmaFinite ν]
    (s : Set α) (t : Set β) : μ.prod ν (s ×ˢ t) = μ s * ν t :=
  Measure.prod_prod s t

theorem tonelli (μ : Measure α) (ν : Measure β) [SigmaFinite ν]
    (f : α × β → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ :=
  lintegral_prod f hf.aemeasurable

theorem fubini (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    (f : α × β → ℝ) (hf : Integrable f (μ.prod ν)) :
    (∫ z, f z ∂μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ :=
  integral_prod f hf

theorem finite_hahn (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ s, MeasurableSet s ∧ (∀ t, MeasurableSet t → t ⊆ s → ν t ≤ μ t) ∧
      ∀ t, MeasurableSet t → t ⊆ sᶜ → μ t ≤ ν t :=
  hahn_decomposition μ ν

theorem radon_nikodym (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    (h : ν ≪ μ) : ∃ f : α → ℝ≥0∞, Measurable f ∧ μ.withDensity f = ν :=
  ⟨ν.rnDeriv μ, Measure.measurable_rnDeriv _ _, Measure.withDensity_rnDeriv_eq _ _ h⟩

theorem rn_unique (μ : Measure α) [SigmaFinite μ] {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (h : μ.withDensity f = μ.withDensity g) :
    f =ᵐ[μ] g := by
  calc
    f =ᵐ[μ] (μ.withDensity f).rnDeriv μ := (Measure.rnDeriv_withDensity μ hf).symm
    _ =ᵐ[μ] (μ.withDensity g).rnDeriv μ := by rw [h]
    _ =ᵐ[μ] g := Measure.rnDeriv_withDensity μ hg

#print axioms caratheodory_null
#print axioms caratheodory_countable_union
#print axioms lebesgue_interval
#print axioms nonnegative_integral_mono
#print axioms monotone_convergence
#print axioms fatou
#print axioms dominated_nonnegative
#print axioms integral_linearity_add
#print axioms integral_order
#print axioms product_rectangle
#print axioms tonelli
#print axioms fubini
#print axioms finite_hahn
#print axioms radon_nikodym
#print axioms rn_unique

end Tokuron.ANA2
