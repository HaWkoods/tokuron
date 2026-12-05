import Mathlib

open Set Filter MeasureTheory
open scoped Topology BigOperators NNReal

namespace Tokuron.CAL2

-- CAL2-001: initial checks. Interval and measure integrals in Mathlib are
-- Lebesgue integrals, not the Darboux/Jordan definitions in the lecture.
-- Their correspondence and the printed proofs are separate obligations.

section Darboux
-- Abstract Darboux criterion, after refinement/cross bounds and sup/inf
-- characterization have been established for the actual partitions.
theorem darboux_gap_criterion {ι : Type*} [Nonempty ι]
    (L U : ι → ℝ) (l u : ℝ)
    (hl : ∀ p, L p ≤ l) (hu : ∀ p, u ≤ U p) (hle : l ≤ u)
    (happrox : ∀ ε > 0, ∃ p, l - ε < L p ∧ U p < u + ε) :
    l = u ↔ ∀ ε > 0, ∃ p, U p - L p < ε := by
  constructor
  · intro he ε hε
    obtain ⟨p,hp,hq⟩ := happrox (ε/2) (by linarith)
    exact ⟨p,by linarith⟩
  · intro h
    by_contra hn
    have hpos : 0 < u-l := by
      rcases lt_or_eq_of_le hle with hlt | he
      · linarith
      · exact False.elim (hn he)
    obtain ⟨p,hp⟩ := h (u-l) hpos
    linarith [hl p, hu p]

end Darboux

section Interval

theorem continuous_interval_integrable (f : ℝ → ℝ) (a b : ℝ)
    (h : ContinuousOn f (uIcc a b)) :
    IntervalIntegrable f volume a b := h.intervalIntegrable

theorem integral_additivity (f g : ℝ → ℝ) (a b : ℝ)
    (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) :
    (∫ x in a..b, f x + g x) =
      (∫ x in a..b, f x) + (∫ x in a..b, g x) :=
  intervalIntegral.integral_add hf hg

theorem integral_scalar (f : ℝ → ℝ) (a b c : ℝ) :
    (∫ x in a..b, c * f x) = c * (∫ x in a..b, f x) :=
  intervalIntegral.integral_const_mul c f

theorem integral_order (f g : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Icc a b, f x ≤ g x) :
    (∫ x in a..b, f x) ≤ (∫ x in a..b, g x) :=
  intervalIntegral.integral_mono_on hab hf hg h

theorem integral_absolute_bound (f : ℝ → ℝ) (a b : ℝ) (h : a ≤ b) :
    |∫ x in a..b, f x| ≤ ∫ x in a..b, |f x| := by
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_integral_norm (f := f) h)

theorem integral_interval_add (f : ℝ → ℝ) (a b c : ℝ)
    (hab : IntervalIntegrable f volume a b)
    (hbc : IntervalIntegrable f volume b c) :
    (∫ x in a..c, f x) = (∫ x in a..b, f x) + (∫ x in b..c, f x) :=
  (intervalIntegral.integral_add_adjacent_intervals hab hbc).symm

theorem integral_norm_bound (f : ℝ → ℝ) (a b C : ℝ)
    (h : ∀ x ∈ uIoc a b, |f x| ≤ C) :
    |∫ x in a..b, f x| ≤ C * |b-a| := by
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (fun x hx => by simpa only [Real.norm_eq_abs] using h x hx))

theorem fundamental_theorem_one (f : ℝ → ℝ) (a b : ℝ)
    (hf : IntervalIntegrable f volume a b)
    (hm : StronglyMeasurableAtFilter f (𝓝 b))
    (hc : ContinuousAt f b) :
    HasDerivAt (fun u => ∫ x in a..u, f x) (f b) b :=
  intervalIntegral.integral_hasDerivAt_right hf hm hc

theorem fundamental_theorem_two (F f : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (hi : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x) = F b-F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi

theorem log_inverse (x t : ℝ) (hx : 0 < x) :
    Real.exp (Real.log x) = x ∧ Real.log (Real.exp t) = t :=
  ⟨Real.exp_log hx, Real.log_exp t⟩

theorem log_increasing : StrictMonoOn Real.log (Ioi 0) :=
  Real.strictMonoOn_log

theorem log_product (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.log (x*y) = Real.log x + Real.log y :=
  Real.log_mul hx.ne' hy.ne'

theorem log_derivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'

theorem exp_add_derivative (s t : ℝ) :
    Real.exp (s+t) = Real.exp s * Real.exp t ∧
    HasDerivAt Real.exp (Real.exp s) s :=
  ⟨Real.exp_add s t, Real.hasDerivAt_exp s⟩

theorem real_power_derivative (x p : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ p) (p * x ^ (p-1)) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.ne')

end Interval

section Series

theorem complex_cauchy_complete (u : ℕ → ℂ) (h : CauchySeq u) :
    ∃ z : ℂ, Tendsto u atTop (𝓝 z) :=
  cauchySeq_tendsto_of_complete h

theorem series_terms_zero (a : ℕ → ℂ) (h : Summable a) :
    Tendsto a atTop (𝓝 0) := h.tendsto_atTop_zero

theorem absolute_series (a : ℕ → ℂ) (h : Summable (fun n => ‖a n‖)) :
    Summable a := h.of_norm

theorem rearrangement (a : ℕ → ℂ) (e : ℕ ≃ ℕ) :
    (∑' n, a (e n)) = ∑' n, a n :=
  e.tsum_eq a

theorem p_series (p : ℝ) :
    Summable (fun n : ℕ => 1 / (n : ℝ)^p) ↔ 1 < p :=
  Real.summable_one_div_nat_rpow

theorem comparison_series (a b : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hab : ∀ n, a n ≤ b n)
    (hb : Summable b) : Summable a :=
  Summable.of_nonneg_of_le ha hab hb

end Series

section Euclidean

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem euclidean_complete (n : ℕ) (u : ℕ → Euc n) (h : CauchySeq u) :
    ∃ x : Euc n, Tendsto u atTop (𝓝 x) :=
  cauchySeq_tendsto_of_complete h

theorem euclidean_compact (n : ℕ) (K : Set (Euc n)) :
    IsCompact K ↔ IsClosed K ∧ Bornology.IsBounded K :=
  isCompact_iff_isClosed_bounded

theorem closure_frontier_closed {n : ℕ} (S : Set (Euc n)) :
    IsClosed (closure S) ∧ IsClosed (frontier S) :=
  ⟨isClosed_closure,isClosed_frontier⟩

theorem compact_image {n m : ℕ} (K : Set (Euc n)) (f : Euc n → Euc m)
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    IsCompact (f '' K) := hK.image_of_continuousOn hf

theorem compact_uniform_continuity {n m : ℕ} (K : Set (Euc n)) (f : Euc n → Euc m)
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    UniformContinuousOn f K := hK.uniformContinuousOn_of_continuous hf

theorem continuous_composition {n m p : ℕ}
    (f : Euc n → Euc m) (g : Euc m → Euc p)
    (hf : Continuous f) (hg : Continuous g) : Continuous (g ∘ f) := hg.comp hf

end Euclidean

section Derivatives
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem operator_bound (A : E →L[ℝ] F) (x : E) :
    ‖A x‖ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x

theorem operator_composition_bound (A : E →L[ℝ] F) (B : F →L[ℝ] G) :
    ‖B.comp A‖ ≤ ‖B‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le B A

theorem operator_sum_bound (A B : E →L[ℝ] F) :
    ‖A+B‖ ≤ ‖A‖+‖B‖ := norm_add_le A B

theorem derivative_unique (f : E → F) (x : E) (A B : E →L[ℝ] F)
    (ha : HasFDerivAt f A x) (hb : HasFDerivAt f B x) : A = B :=
  ha.fderiv.symm.trans hb.fderiv

theorem derivative_continuity (f : E → F) (x : E) (A : E →L[ℝ] F)
    (h : HasFDerivAt f A x) : ContinuousAt f x := h.continuousAt

theorem derivative_add (f g : E → F) (x : E) (A B : E →L[ℝ] F)
    (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B x) :
    HasFDerivAt (fun y => f y+g y) (A+B) x := hf.add hg

theorem derivative_chain (f : E → F) (g : F → G) (x : E)
    (A : E →L[ℝ] F) (B : F →L[ℝ] G)
    (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B (f x)) :
    HasFDerivAt (g ∘ f) (B.comp A) x := hg.comp x hf

theorem convex_mean_value_bound (f : E → F) (s : Set E) (C : ℝ)
    (hs : Convex ℝ s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ C)
    (a b : E) (ha : a ∈ s) (hb' : b ∈ s) :
    ‖f b-f a‖ ≤ C*‖b-a‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le hd hb ha hb'

end Derivatives

section PositiveDefinite
theorem positive_definite_two (a b c : ℝ) :
    (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) →
      0 < a*x^2 + 2*b*x*y + c*y^2) ↔
      0 < a ∧ 0 < a*c-b^2 := by
  constructor
  · intro h
    have ha : 0 < a := by simpa using h 1 0 (Or.inl one_ne_zero)
    have hq := h (-b) a (Or.inr (ne_of_gt ha))
    have heq : a * (-b)^2 + 2*b*(-b)*a + c*a^2 =
        a*(a*c-b^2) := by ring
    rw [heq] at hq
    refine ⟨ha, ?_⟩
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le hn)) hq
  · rintro ⟨ha, hd⟩ x y hxy
    have heq : a*(a*x^2 + 2*b*x*y + c*y^2) =
        (a*x+b*y)^2 + (a*c-b^2)*y^2 := by ring
    have hp : 0 < a*(a*x^2 + 2*b*x*y + c*y^2) := by
      rw [heq]
      by_cases hy : y = 0
      · subst y
        have hx : x ≠ 0 := hxy.resolve_right (by simp)
        have hax : a*x ≠ 0 := mul_ne_zero (ne_of_gt ha) hx
        simpa using (sq_pos_of_ne_zero hax)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos hd (sq_pos_of_ne_zero hy))
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le hn)) hp
end PositiveDefinite

section FixedPoint
variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]

theorem contraction_fixedpoint (T : X → X) (q : ℝ≥0)
    (h : ContractingWith q T) : ∃! x : X, T x = x := by
  refine ⟨h.fixedPoint, h.fixedPoint_isFixedPt, ?_⟩
  intro y hy
  exact h.fixedPoint_unique hy

end FixedPoint

section Inverse
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem inverse_local_smooth (f : E → F) (a : E) (A : E ≃L[ℝ] F)
    (hf : ContDiffAt ℝ 1 f a) (hd : HasFDerivAt f (A : E →L[ℝ] F) a) :
    ∃ g : F → E, g (f a) = a ∧ ContDiffAt ℝ 1 g (f a) := by
  exact ⟨hf.localInverse hd (by norm_num), hf.localInverse_apply_image hd (by norm_num),
    hf.to_localInverse hd (by norm_num)⟩

end Inverse

section Volume
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem linear_measure_volume (A : Matrix n n ℝ) (s : Set (n → ℝ)) :
    volume (A.mulVecLin '' s) = ENNReal.ofReal |A.det| * volume s := by
  rw [MeasureTheory.Measure.addHaar_image_linearMap, Matrix.det_mulVecLin]

end Volume

theorem gaussian_value :
    (∫ x : ℝ, Real.exp (-x^2)) = Real.sqrt Real.pi := by
  simpa using integral_gaussian 1

#print axioms darboux_gap_criterion
#print axioms continuous_interval_integrable
#print axioms integral_additivity
#print axioms integral_scalar
#print axioms integral_order
#print axioms integral_absolute_bound
#print axioms integral_interval_add
#print axioms integral_norm_bound
#print axioms fundamental_theorem_one
#print axioms fundamental_theorem_two
#print axioms log_inverse
#print axioms log_increasing
#print axioms log_product
#print axioms log_derivative
#print axioms exp_add_derivative
#print axioms real_power_derivative
#print axioms complex_cauchy_complete
#print axioms series_terms_zero
#print axioms absolute_series
#print axioms rearrangement
#print axioms p_series
#print axioms comparison_series
#print axioms euclidean_complete
#print axioms euclidean_compact
#print axioms closure_frontier_closed
#print axioms compact_image
#print axioms compact_uniform_continuity
#print axioms continuous_composition
#print axioms operator_bound
#print axioms operator_composition_bound
#print axioms operator_sum_bound
#print axioms derivative_unique
#print axioms derivative_continuity
#print axioms derivative_add
#print axioms derivative_chain
#print axioms convex_mean_value_bound
#print axioms positive_definite_two
#print axioms contraction_fixedpoint
#print axioms inverse_local_smooth
#print axioms linear_measure_volume
#print axioms gaussian_value

#eval IO.println "END CAL2-001"
end Tokuron.CAL2
