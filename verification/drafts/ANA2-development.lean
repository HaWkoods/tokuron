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

-- Second development batch: bridge the mathematical statements omitted in batch 001.
theorem measure_continuous_below (μ : Measure α) {s : ℕ → Set α}
    (h : Monotone s) : μ (⋃ n, s n) = ⨆ n, μ (s n) :=
  h.measure_iUnion

theorem stieltjes_interval (F : StieltjesFunction ℝ) (a b : ℝ) :
    F.measure (Ioc a b) = ENNReal.ofReal (F b - F a) :=
  F.measure_Ioc a b

theorem dominated_real (μ : Measure α) {F : ℕ → α → ℝ} {f : α → ℝ}
    (g : α → ℝ) (hm : ∀ n, Measurable (F n)) (hg : Integrable g μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ g x)
    (hc : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_of_dominated_convergence g (fun n => (hm n).aestronglyMeasurable)
    hg hb hc

theorem egorov (μ : Measure α) [IsFiniteMeasure μ] {F : ℕ → α → ℝ} {f : α → ℝ}
    (hm : ∀ n, Measurable (F n))
    (hc : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t, MeasurableSet t ∧ μ t ≤ ε ∧ TendstoUniformlyOn F f atTop tᶜ :=
  tendstoUniformlyOn_of_ae_tendsto' (fun n => (hm n).aestronglyMeasurable) hc hε

theorem ae_to_measure (μ : Measure α) [IsFiniteMeasure μ] {F : ℕ → α → ℝ} {f : α → ℝ}
    (hm : ∀ n, Measurable (F n))
    (hc : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    TendstoInMeasure μ F atTop f :=
  tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable) hc

theorem measure_to_ae_subsequence (μ : Measure α) {F : ℕ → α → ℝ} {f : α → ℝ}
    (h : TendstoInMeasure μ F atTop f) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ,
      Tendsto (fun i => F (ns i) x) atTop (𝓝 (f x)) :=
  h.exists_seq_tendsto_ae

theorem L1_complete (μ : Measure α) : CompleteSpace (Lp ℝ (1 : ℝ≥0∞) μ) := by
  letI : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  infer_instance

theorem pushforward_apply (μ : Measure α) {T : α → β} (hT : Measurable T)
    {s : Set β} (hs : MeasurableSet s) :
    μ.map T s = μ (T ⁻¹' s) :=
  Measure.map_apply hT hs

theorem pushforward_integral (μ : Measure α) {T : α → β} {f : β → ℝ≥0∞}
    (hT : Measurable T) (hf : Measurable f) :
    (∫⁻ y, f y ∂μ.map T) = ∫⁻ x, f (T x) ∂μ :=
  lintegral_map hf hT

theorem lebesgue_decomposition (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    Measurable (ν.rnDeriv μ) ∧ ν.singularPart μ ⟂ₘ μ ∧
      ν = ν.singularPart μ + μ.withDensity (ν.rnDeriv μ) :=
  Measure.haveLebesgueDecomposition_spec ν μ

theorem radon_nikodym_set_integral (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    (h : ν ≪ μ) {s : Set α} (hs : MeasurableSet s) :
    (∫⁻ x in s, ν.rnDeriv μ x ∂μ) = ν s :=
  Measure.setLIntegral_rnDeriv' h hs

theorem rn_finite_ae (μ ν : Measure α) [SigmaFinite ν] :
    ∀ᵐ x ∂μ, ν.rnDeriv μ x < ∞ :=
  Measure.rnDeriv_lt_top ν μ

#print axioms measure_continuous_below
#print axioms stieltjes_interval
#print axioms dominated_real
#print axioms egorov
#print axioms ae_to_measure
#print axioms measure_to_ae_subsequence
#print axioms L1_complete
#print axioms pushforward_apply
#print axioms pushforward_integral
#print axioms lebesgue_decomposition
#print axioms radon_nikodym_set_integral
#print axioms rn_finite_ae

end Tokuron.ANA2

/- ANA2-C-13.16.  Independent of the nonlinear Jacobian formula.
   In finite dimension a continuous linear equivalence represents a nonsingular
   matrix.  NullMeasurableSet is measurability in the completion of volume. -/
namespace Tokuron.ANA2

variable {n : ℕ}

theorem affine_image_volume
    (B : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ) (s : Set (Fin n → ℝ)) :
    volume ((fun x => B x + b) '' s) =
      ENNReal.ofReal |LinearMap.det (B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| * volume s := by
  calc
    _ = volume ((fun y => y + b) '' (B '' s)) := by rw [image_image]
    _ = volume (B '' s) := by rw [image_add_right, measure_preimage_add_right]
    _ = _ := Measure.addHaar_image_continuousLinearEquiv volume B s

theorem affine_image_nullMeasurable
    (B : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ)
    {s : Set (Fin n → ℝ)} (hs : NullMeasurableSet s volume) :
    NullMeasurableSet ((fun x => B x + b) '' s) volume := by
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun x => B x + b
  have hc : Continuous f := B.continuous.add continuous_const
  have hi : Function.Injective f := by
    intro x y h
    exact B.injective (add_right_cancel (show B x + b = B y + b from h))
  rcases hs.exists_measurable_subset_ae_eq with ⟨t, hts, ht, hte⟩
  have hnull : volume (f '' (s \ t)) = 0 := by
    dsimp only [f]
    rw [affine_image_volume, (ae_eq_set.1 hte).2, mul_zero]
  have heq : f '' s =ᵐ[volume] f '' t := by
    have hu : s = t ∪ (s \ t) := by simp [union_eq_self_of_subset_left hts]
    rw [hu, image_union]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hnull)
  exact (ht.image_of_continuousOn_injOn hc.continuousOn hi.injOn).nullMeasurableSet.congr heq.symm

#print axioms affine_image_volume
#print axioms affine_image_nullMeasurable

end Tokuron.ANA2

/- ANA2-D-14.1.  The text uses ordinary real partial sums. We first
   restrict a signed measure to measurable sets, then prove absolute
   convergence from the two textbook conditions alone. -/
namespace Tokuron.ANA2

variable {α : Type*} [MeasurableSpace α]

theorem signed_empty (η : SignedMeasure α) : η ∅ = 0 :=
  VectorMeasure.empty η

theorem signed_partial_sums (η : SignedMeasure α) (A : ℕ → Set α)
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, η (A i)) atTop (𝓝 (η (⋃ i, A i))) :=
  (VectorMeasure.m_iUnion η (f := A) hm hd).tendsto_sum_nat

theorem signed_absolute_from_partial_sums (η : Set α → ℝ) (h0 : η ∅ = 0)
    (hadd : ∀ B : ℕ → Set α, (∀ i, MeasurableSet (B i)) →
      (Pairwise fun i j => Disjoint (B i) (B j)) →
      Tendsto (fun n => ∑ i ∈ Finset.range n, η (B i)) atTop (𝓝 (η (⋃ i, B i))))
    (A : ℕ → Set α) (hm : ∀ i, MeasurableSet (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ L : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n, |η (A i)|) atTop (𝓝 L) := by
  let B (i : ℕ) := if 0 ≤ η (A i) then A i else ∅
  let C (i : ℕ) := if 0 ≤ η (A i) then ∅ else A i
  have restrict_sum (D : ℕ → Set α) (h : ∀ i, D i = A i ∨ D i = ∅) :
      Tendsto (fun n => ∑ i ∈ Finset.range n, η (D i)) atTop (𝓝 (η (⋃ i, D i))) := by
    refine hadd D (fun i => ?_) ?_
    · rcases h i with hi | hi
      · rw [hi]; exact hm i
      · rw [hi]; exact MeasurableSet.empty
    · have sub (i : ℕ) : D i ⊆ A i := by
        rcases h i with hi | hi
        · exact hi.subset
        · rw [hi]; exact empty_subset _
      exact fun ⦃i j⦄ hij => (hd hij).mono (sub i) (sub j)
  have hB := restrict_sum B (fun i => by unfold B; split <;> simp)
  have hC := restrict_sum C (fun i => by unfold C; split <;> simp)
  have eq (i : ℕ) : |η (A i)| = η (B i) - η (C i) := by
    by_cases hi : 0 ≤ η (A i)
    · simp [B, C, hi, h0, abs_of_nonneg hi]
    · simp [B, C, hi, h0, abs_of_neg (lt_of_not_ge hi)]
  refine ⟨η (⋃ i, B i) - η (⋃ i, C i), ?_⟩
  simp only [eq, Finset.sum_sub_distrib]
  exact hB.sub hC

theorem finite_measure_difference (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ η : SignedMeasure α, ∀ A : Set α, MeasurableSet A → η A = μ.real A - ν.real A :=
  ⟨μ.toSignedMeasure - ν.toSignedMeasure, fun _ h => Measure.toSignedMeasure_sub_apply h⟩

#print axioms signed_empty
#print axioms signed_partial_sums
#print axioms signed_absolute_from_partial_sums
#print axioms finite_measure_difference

end Tokuron.ANA2
