import Mathlib

open Set Filter MeasureTheory
open scoped Topology BigOperators NNReal

namespace Tokuron.CAL2

-- CAL2-005: repair filter proof and local binder warnings. Interval and measure integrals in Mathlib are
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
  Metric.isCompact_iff_isClosed_bounded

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

omit [CompleteSpace F] in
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


section ConcreteDarboux

-- Partition points and tags; endpoints and strict monotonicity are explicit.
structure Partition (a b : ℝ) where
  n : ℕ
  points : Fin (n+1) → ℝ
  first : points 0 = a
  last : points (Fin.last n) = b
  strict : StrictMono points

def width {a b : ℝ} (P : Partition a b) (i : Fin P.n) : ℝ :=
  P.points i.succ - P.points i.castSucc

def cell {a b : ℝ} (P : Partition a b) (i : Fin P.n) : Set ℝ :=
  Icc (P.points i.castSucc) (P.points i.succ)

noncomputable def upperSum {a b : ℝ} (f : ℝ → ℝ) (P : Partition a b) : ℝ :=
  ∑ i : Fin P.n, sSup (f '' cell P i) * width P i

noncomputable def lowerSum {a b : ℝ} (f : ℝ → ℝ) (P : Partition a b) : ℝ :=
  ∑ i : Fin P.n, sInf (f '' cell P i) * width P i

noncomputable def taggedSum {a b : ℝ} (f : ℝ → ℝ) (P : Partition a b)
    (tag : Fin P.n → ℝ) : ℝ :=
  ∑ i : Fin P.n, f (tag i) * width P i

def DarbouxIntegrable {a b : ℝ} (f : ℝ → ℝ) : Prop :=
  sSup (Set.range (lowerSum (a := a) (b := b) f)) =
    sInf (Set.range (upperSum (a := a) (b := b) f))

theorem width_nonnegative {a b : ℝ} (P : Partition a b) (i : Fin P.n) :
    0 ≤ width P i := by
  apply sub_nonneg.mpr
  apply P.strict.monotone
  exact Fin.castSucc_le_succ i

theorem tagged_sum_bounds {a b : ℝ} (f : ℝ → ℝ) (P : Partition a b)
    (tag : Fin P.n → ℝ) (ht : ∀ i, tag i ∈ cell P i)
    (hl : ∀ i, BddBelow (f '' cell P i))
    (hu : ∀ i, BddAbove (f '' cell P i)) :
    lowerSum f P ≤ taggedSum f P tag ∧ taggedSum f P tag ≤ upperSum f P := by
  constructor
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (csInf_le (hl i) ⟨tag i,ht i,rfl⟩)
      (width_nonnegative P i)
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (le_csSup (hu i) ⟨tag i,ht i,rfl⟩)
      (width_nonnegative P i)

theorem tagged_error_from_gap {l u t I ε : ℝ}
    (htl : l ≤ t) (htu : t ≤ u) (hil : l ≤ I) (hiu : I ≤ u)
    (h : u-l < ε) : |t-I| < ε := by
  rw [abs_lt]
  constructor <;> linarith

theorem refinement_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ι → ℝ) (m' : κ → ℝ) (w : κ → ℝ) (p : κ → ι)
    (hw : ∀ j, 0 ≤ w j) (hm : ∀ j, m (p j) ≤ m' j) :
    (∑ j, m (p j) * w j) ≤ ∑ j, m' j * w j := by
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hm j) (hw j)

theorem refinement_upper_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : ι → ℝ) (M' : κ → ℝ) (w : κ → ℝ) (p : κ → ι)
    (hw : ∀ j, 0 ≤ w j) (hm : ∀ j, M' j ≤ M (p j)) :
    (∑ j, M' j * w j) ≤ ∑ j, M (p j) * w j := by
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hm j) (hw j)

end ConcreteDarboux

section FurtherInterval

theorem monotone_interval_integrable (f : ℝ → ℝ) (a b : ℝ)
    (h : MonotoneOn f (uIcc a b) ∨ AntitoneOn f (uIcc a b)) :
    IntervalIntegrable f volume a b := by
  rcases h with h | h
  · exact h.intervalIntegrable
  · exact h.intervalIntegrable

theorem integral_linear_integrable (f g : ℝ → ℝ) (a b c d : ℝ)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x => c*f x+d*g x) volume a b ∧
      (∫ x in a..b, c*f x+d*g x) =
        c*(∫ x in a..b, f x)+d*(∫ x in a..b, g x) := by
  have hcf := hf.const_mul c
  have hdg := hg.const_mul d
  exact ⟨hcf.add hdg, by rw [intervalIntegral.integral_add hcf hdg,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]⟩

theorem integral_abs_integrable (f : ℝ → ℝ) (a b : ℝ)
    (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x => |f x|) volume a b := h.abs

theorem integral_product_continuous (f g : ℝ → ℝ) (a b : ℝ)
    (hf : IntervalIntegrable f volume a b) (hg : ContinuousOn g (uIcc a b)) :
    IntervalIntegrable (fun x => f x*g x) volume a b := hf.mul_continuousOn hg

theorem integral_split_iff (f : ℝ → ℝ) (a b c : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c) :
    IntervalIntegrable f volume a c ↔
      IntervalIntegrable f volume a b ∧ IntervalIntegrable f volume b c := by
  constructor
  · intro h
    refine ⟨h.mono_set ?_, h.mono_set ?_⟩
    · rw [uIcc_of_le hab,uIcc_of_le (hab.trans hbc)]
      exact Icc_subset_Icc le_rfl hbc
    · rw [uIcc_of_le hbc,uIcc_of_le (hab.trans hbc)]
      exact Icc_subset_Icc hab le_rfl
  · exact fun h => h.1.trans h.2

theorem integral_two_sided_bound (f : ℝ → ℝ) (a b m M : ℝ)
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : ∀ x ∈ Icc a b, m ≤ f x ∧ f x ≤ M) :
    m*(b-a) ≤ (∫ x in a..b, f x) ∧
      (∫ x in a..b, f x) ≤ M*(b-a) := by
  constructor
  · have h' := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (c := m)) hf (fun x hx => (h x hx).1)
    simpa [intervalIntegral.integral_const,mul_comm] using h'
  · have h' := intervalIntegral.integral_mono_on hab hf
      (intervalIntegrable_const (c := M)) (fun x hx => (h x hx).2)
    simpa [intervalIntegral.integral_const,mul_comm] using h'

theorem primitive_lipschitz_estimate (f : ℝ → ℝ) (a x y C : ℝ)
    (hax : IntervalIntegrable f volume a x) (hxy : IntervalIntegrable f volume x y)
    (hb : ∀ t ∈ uIoc x y, |f t| ≤ C) :
    |(∫ t in a..y, f t) - (∫ t in a..x, f t)| ≤ C * |y-x| := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hax hxy, add_sub_cancel_left]
  exact integral_norm_bound f x y C hb

theorem integral_mean_value_from_intermediate (f : ℝ → ℝ) (a b m M : ℝ)
    (hab : a < b) (hf : IntervalIntegrable f volume a b)
    (hb : ∀ x ∈ Icc a b, m ≤ f x ∧ f x ≤ M)
    (hiv : ∀ t ∈ Icc m M, ∃ c ∈ Icc a b, f c = t) :
    ∃ c ∈ Icc a b, (∫ x in a..b, f x) = f c*(b-a) := by
  have h := integral_two_sided_bound f a b m M hab.le hf hb
  have hp : 0 < b-a := sub_pos.mpr hab
  obtain ⟨c,hc,he⟩ := hiv ((∫ x in a..b, f x)/(b-a))
    ⟨(le_div_iff₀ hp).mpr h.1,(div_le_iff₀ hp).mpr h.2⟩
  refine ⟨c,hc,?_⟩
  rw [he,div_mul_cancel₀ _ hp.ne']

theorem substitution_integral (f f' g : ℝ → ℝ) (a b : ℝ)
    (h : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hc : ContinuousOn f' (uIcc a b)) (hg : ContinuousOn g (f '' uIcc a b)) :
    (∫ x in a..b, g (f x)*f' x) = ∫ x in f a..f b, g x :=
  intervalIntegral.integral_comp_mul_deriv' h hc hg

theorem integration_by_parts (u v u' v' : ℝ → ℝ) (a b : ℝ)
    (hu : ∀ x ∈ uIcc a b, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ uIcc a b, HasDerivAt v (v' x) x)
    (hiu : IntervalIntegrable u' volume a b)
    (hiv : IntervalIntegrable v' volume a b) :
    (∫ x in a..b, u x*v' x) = u b*v b-u a*v a-(∫ x in a..b, u' x*v x) :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hiu hiv

-- Tail Cauchy criterion for any real-valued primitive; integral additivity
-- identifies the difference with the interval integral.
theorem primitive_cauchy_criterion (F : ℕ → ℝ) :
    CauchySeq F ↔ ∃ l : ℝ, Tendsto F atTop (𝓝 l) :=
  ⟨cauchySeq_tendsto_of_complete, fun ⟨_,h⟩ => h.cauchySeq⟩

theorem improper_absolute_convergence (f : ℝ → ℝ) (a b : ℕ → ℝ)
    (h : Integrable f) (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => ∫ x in a n..b n, f x) atTop (𝓝 (∫ x, f x)) :=
  intervalIntegral_tendsto_integral h ha hb

theorem improper_comparison (f g : ℝ → ℝ)
    (hf : AEStronglyMeasurable f volume) (hg : Integrable g)
    (h : ∀ x, |f x| ≤ g x) : Integrable f := by
  apply hg.mono' hf
  exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using h x

end FurtherInterval

section FurtherSeries

theorem complex_components_tendsto (u : ℕ → ℂ) (z : ℂ)
    (h : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun n => (u n).re) atTop (𝓝 z.re) ∧
      Tendsto (fun n => (u n).im) atTop (𝓝 z.im) :=
  ⟨Complex.continuous_re.continuousAt.tendsto.comp h,
    Complex.continuous_im.continuousAt.tendsto.comp h⟩

theorem series_partial_cauchy (a : ℕ → ℂ) (h : Summable a) :
    CauchySeq (fun n => ∑ k ∈ Finset.range n, a k) :=
  h.hasSum.tendsto_sum_nat.cauchySeq

theorem series_positive_criterion (a : ℕ → ℝ) (h : ∀ n, 0 ≤ a n) :
    Summable a ↔ ¬ Tendsto (fun n => ∑ k ∈ Finset.range n, a k) atTop atTop :=
  summable_iff_not_tendsto_nat_atTop_of_nonneg h

theorem series_rearrangement_summable (a : ℕ → ℂ) (e : ℕ ≃ ℕ)
    (h : Summable a) :
    Summable (fun n => a (e n)) := (e.summable_iff).mpr h

theorem series_ratio_converges (a : ℕ → ℂ) (q : ℝ) (hq : q < 1)
    (h : ∀ᶠ n in atTop, ‖a (n+1)‖ ≤ q*‖a n‖) :
    Summable (fun n => ‖a n‖) := by
  apply summable_of_ratio_norm_eventually_le hq
  simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using h

theorem series_ratio_diverges (a : ℕ → ℂ) (q : ℝ) (hq : 1 < q)
    (hn : ∃ᶠ n in atTop, ‖a n‖ ≠ 0)
    (h : ∀ᶠ n in atTop, q*‖a n‖ ≤ ‖a (n+1)‖) :
    ¬ Summable a := not_summable_of_ratio_norm_eventually_ge hq hn h

theorem series_geometric_majorant (a : ℕ → ℂ) (q : ℝ)
    (hq : |q| < 1) (h : ∀ n, ‖a n‖ ≤ q^n) :
    Summable (fun n => ‖a n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h
    (summable_geometric_of_abs_lt_one hq)

-- Integral test: the two finite comparison bounds are the input here.
theorem integral_test_bounded_equivalence (S I : ℕ → ℝ) (c : ℝ)
    (h : ∀ n, I n ≤ S n ∧ S n ≤ c+I n) :
    (∃ M, ∀ n, S n ≤ M) ↔ (∃ M, ∀ n, I n ≤ M) := by
  constructor
  · rintro ⟨M,hM⟩
    exact ⟨M,fun n => (h n).1.trans (hM n)⟩
  · rintro ⟨M,hM⟩
    exact ⟨c+M,fun n => by linarith [(h n).2,hM n]⟩

-- Alternating-series remainder once consecutive partial sums bracket the limit.
theorem alternating_remainder_bound (S T L b : ℝ)
    (h : min S T ≤ L ∧ L ≤ max S T) (hb : |T-S| ≤ b) :
    |L-S| ≤ b := by
  rw [abs_le] at hb ⊢
  rcases le_total S T with hst | hts
  · rw [min_eq_left hst,max_eq_right hst] at h
    constructor <;> linarith [h.1,h.2,hb.1,hb.2]
  · rw [min_eq_right hts,max_eq_left hts] at h
    constructor <;> linarith [h.1,h.2,hb.1,hb.2]

end FurtherSeries

section FurtherEuclidean

theorem euclidean_sequential_compact {n : ℕ} (K : Set (Euc n)) :
    IsSeqCompact K ↔ IsClosed K ∧ Bornology.IsBounded K := by
  rw [← isCompact_iff_isSeqCompact, euclidean_compact]

theorem euclidean_bounded_subsequence {n : ℕ} (u : ℕ → Euc n)
    (h : Bornology.IsBounded (Set.range u)) :
    ∃ x : Euc n, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  obtain ⟨x,_,φ,hφ,ht⟩ := tendsto_subseq_of_bounded h (fun k => ⟨k,rfl⟩)
  exact ⟨x,φ,hφ,ht⟩

theorem closed_sequence_direction {n : ℕ} (K : Set (Euc n)) (hK : IsClosed K)
    (u : ℕ → Euc n) (x : Euc n) (hu : ∀ k, u k ∈ K)
    (ht : Tendsto u atTop (𝓝 x)) : x ∈ K :=
  hK.mem_of_tendsto ht (Eventually.of_forall hu)

theorem compact_finite_subcover {n : ℕ} (K : Set (Euc n)) (hK : IsCompact K)
    {ι : Type*} (U : ι → Set (Euc n)) (ho : ∀ i, IsOpen (U i))
    (hc : K ⊆ ⋃ i, U i) :
    ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i :=
  hK.elim_finite_subcover U ho hc

theorem continuous_preimage_open {n m : ℕ} (f : Euc n → Euc m)
    (hf : Continuous f) (V : Set (Euc m)) (hV : IsOpen V) :
    IsOpen (f ⁻¹' V) := hV.preimage hf

theorem compact_extrema {n : ℕ} (K : Set (Euc n)) (hK : IsCompact K)
    (hn : K.Nonempty) (f : Euc n → ℝ) (hf : ContinuousOn f K) :
    (∃ x ∈ K, ∀ y ∈ K, f x ≤ f y) ∧
    (∃ x ∈ K, ∀ y ∈ K, f y ≤ f x) := by
  exact ⟨hK.exists_isMinOn hn hf,hK.exists_isMaxOn hn hf⟩

end FurtherEuclidean

section FurtherDerivative
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem continuous_linear_continuous (A : E →L[ℝ] F) : Continuous A := A.continuous

theorem c1_characterization (f : E → F) :
    ContDiff ℝ 1 f ↔ Differentiable ℝ f ∧ Continuous (fderiv ℝ f) :=
  contDiff_one_iff_fderiv

theorem derivative_scalar (f : E → F) (a : E) (A : E →L[ℝ] F)
    (c : ℝ) (hf : HasFDerivAt f A a) :
    HasFDerivAt (c • f) (c • A) a := hf.const_smul c

theorem derivative_product (f g : E → ℝ) (a : E) (A B : E →L[ℝ] ℝ)
    (hf : HasFDerivAt f A a) (hg : HasFDerivAt g B a) :
    HasFDerivAt (f*g) (f a • B + g a • A) a := hf.mul hg

theorem direction_derivative (f : E → F) (a v : E) (A : E →L[ℝ] F)
    (hf : HasFDerivAt f A a) :
    HasDerivAt (fun t : ℝ => f (a+t • v)) (A v) 0 := by
  have h : HasDerivAt (fun t : ℝ => a+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  exact hf.comp_hasDerivAt_of_eq 0 h (by simp)

theorem local_min_stationary (f : E → ℝ) (a : E) (h : IsLocalMin f a) :
    fderiv ℝ f a = 0 := h.fderiv_eq_zero

theorem local_max_stationary (f : E → ℝ) (a : E) (h : IsLocalMax f a) :
    fderiv ℝ f a = 0 := h.fderiv_eq_zero

theorem second_derivative_symmetry (f : E → F) (a : E)
    (h : ContDiffAt ℝ 2 f a) :
    IsSymmSndFDerivAt ℝ f a := h.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])

theorem quadratic_positive_remainder {q r c t : ℝ}
    (ht : 0 < t) (hc : 0 < c) (hq : c*t^2 ≤ q) (hr : |r| ≤ c/2*t^2) :
    0 < q+r := by
  have hp : 0 < c*t^2 := mul_pos hc (sq_pos_of_pos ht)
  have hn := (abs_le.mp hr).1
  nlinarith

theorem quadratic_negative_remainder {q r c t : ℝ}
    (ht : 0 < t) (hc : 0 < c) (hq : q ≤ -c*t^2) (hr : |r| ≤ c/2*t^2) :
    q+r < 0 := by
  have hp : 0 < c*t^2 := mul_pos hc (sq_pos_of_pos ht)
  have hn := (abs_le.mp hr).2
  nlinarith

end FurtherDerivative

section Taylor
theorem taylor_line_remainder (g : ℝ → ℝ) (k : ℕ)
    (h : ContDiffOn ℝ (k+1) g (uIcc 0 1)) :
    ∃ t ∈ uIoo (0 : ℝ) 1,
      g 1 - taylorWithinEval g k (uIcc 0 1) 0 1 =
        iteratedDeriv (k+1) g t * (1-0 : ℝ)^(k+1)/(Nat.factorial (k+1) : ℝ) :=
  taylor_mean_remainder_lagrange_iteratedDeriv (by norm_num) h
end Taylor

section FurtherInverse
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem inverse_local_two_sided (f : E → F) (a : E) (A : E ≃L[ℝ] F)
    (h : HasStrictFDerivAt f (A : E →L[ℝ] F) a) :
    ∃ g : F → E, (∀ᶠ x in 𝓝 a, g (f x) = x) ∧
      (∀ᶠ y in 𝓝 (f a), f (g y) = y) ∧
      HasFDerivAt g (A.symm : F →L[ℝ] E) (f a) :=
  ⟨h.localInverse f A a,h.eventually_left_inverse,h.eventually_right_inverse,
    h.to_localInverse.hasFDerivAt⟩

theorem everywhere_invertible_open (f : E → F) (A : E → E ≃L[ℝ] F)
    (h : ∀ x, HasStrictFDerivAt f (A x : E →L[ℝ] F) x) :
    IsOpenMap f := isOpenMap_of_hasStrictFDerivAt_equiv h

end FurtherInverse

section Implicit
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem implicit_local_equations (d : ImplicitFunctionData ℝ E F G) :
    (∀ᶠ x in 𝓝 d.pt, d.leftFun x = d.leftFun d.pt ↔
      d.implicitFunction (d.leftFun d.pt) (d.rightFun x) = x) ∧
    DifferentiableAt ℝ (d.implicitFunction (d.leftFun d.pt)) (d.rightFun d.pt) :=
  ⟨d.leftFun_eq_iff_implicitFunction,d.differentiableAt_implicitFunction⟩

theorem implicit_tangent_derivative (d : ImplicitFunctionData ℝ E F G) (v : G) :
    d.leftDeriv (fderiv ℝ (d.implicitFunction (d.leftFun d.pt)) (d.rightFun d.pt) v) = 0 ∧
    d.rightDeriv (fderiv ℝ (d.implicitFunction (d.leftFun d.pt)) (d.rightFun d.pt) v) = v :=
  ⟨d.leftDeriv_fderiv_implicitFunction v,d.rightDeriv_fderiv_implicitFunction v⟩

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] in
theorem implicit_derivative_algebra (A : E →L[ℝ] F) (B : G ≃L[ℝ] F)
    (D : E →L[ℝ] G) (h : ∀ v, A v + B (D v) = 0) :
    ∀ v, D v = -B.symm (A v) := by
  intro v
  apply B.injective
  rw [map_neg,B.apply_symm_apply]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h v)

omit [CompleteSpace E] [CompleteSpace F] in
theorem constraint_curve_tangent (F₀ : E → F) (γ : ℝ → E)
    (v : E) (A : E →L[ℝ] F)
    (hg : HasDerivAt γ v 0) (hF : HasFDerivAt F₀ A (γ 0))
    (hc : ∀ t, F₀ (γ t) = 0) : A v = 0 := by
  have hd := hF.comp_hasDerivAt 0 hg
  have he : F₀ ∘ γ = fun _ : ℝ => (0 : F) := funext hc
  rw [he] at hd
  exact hd.unique (hasDerivAt_const 0 (0 : F))

theorem lagrange_general_multipliers (f : E → F) (g : E → ℝ) (a : E)
    (A : E →L[ℝ] F) (B : E →L[ℝ] ℝ)
    (he : IsLocalExtrOn g {x | f x = f a} a)
    (hf : HasStrictFDerivAt f A a) (hg : HasStrictFDerivAt g B a) :
    ∃ (L : Module.Dual ℝ F) (c : ℝ), (L,c) ≠ 0 ∧
      ∀ x, L (A x)+c • B x=0 :=
  he.exists_linear_map_of_hasStrictFDerivAt hf hg

end Implicit

section JordanReduction
-- Finite closed rectangular covers, using explicit products of side lengths.
-- The volume is not defined to be Lebesgue measure.
def boxSet {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i => Icc (a i) (b i))

noncomputable def boxVolume {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  ∏ i, max (b i-a i) 0

def JordanNull {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∀ ε > 0, ∃ (k : ℕ) (a b : Fin k → Fin n → ℝ),
    S ⊆ ⋃ j, boxSet (a j) (b j) ∧ (∑ j, boxVolume (a j) (b j)) < ε

def JordanMeasurable {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  Bornology.IsBounded S ∧ JordanNull (frontier S)

theorem jordan_null_subset {n : ℕ} (S T : Set (Fin n → ℝ))
    (h : JordanNull T) (hs : S ⊆ T) : JordanNull S := by
  intro ε hε
  obtain ⟨k,a,b,hc,hv⟩ := h ε hε
  exact ⟨k,a,b,hs.trans hc,hv⟩

theorem jordan_box_volume_nonnegative {n : ℕ} (a b : Fin n → ℝ) :
    0 ≤ boxVolume a b := Finset.prod_nonneg fun _ _ => le_max_right _ _

theorem jordan_coordinate_flat_box {n : ℕ} (a b : Fin n → ℝ)
    (i : Fin n) (h : a i = b i) : boxVolume a b = 0 := by
  unfold boxVolume
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [h,sub_self,max_self]

theorem jordan_boundary_null_from_indicator_oscillation {n : ℕ}
    (S : Set (Fin n → ℝ)) (h : JordanNull (frontier S))
    (hb : Bornology.IsBounded S) : JordanMeasurable S := ⟨hb,h⟩

-- Do not count the preceding boundary-definition theorem as the Darboux
-- equivalence. The indicator-function bridge must still be proved.
theorem jordan_null_closed_cover {n : ℕ} (S : Set (Fin n → ℝ))
    (h : JordanNull S) : JordanNull (closure S) := by
  intro ε hε
  obtain ⟨k,a,b,hc,hv⟩ := h ε hε
  have hb : ∀ j : Fin k, IsClosed (boxSet (a j) (b j)) := by
    intro j
    exact isClosed_set_pi fun i _ => isClosed_Icc
  exact ⟨k,a,b,closure_minimal hc (isClosed_iUnion_of_finite hb),hv⟩

theorem box_continuous_measure_integrable {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (a b : Fin n → ℝ) (h : ContinuousOn f (boxSet a b)) :
    IntegrableOn f (boxSet a b) := by
  apply h.integrableOn_compact
  exact isCompact_univ_pi fun i => isCompact_Icc

-- Squeezing slice integrals between lower and upper rectangular sums.
theorem fubini_slice_squeeze (L I U J ε : ℝ)
    (hI : L ≤ I ∧ I ≤ U) (hJ : L ≤ J ∧ J ≤ U)
    (he : U-L < ε) : |I-J| < ε :=
  tagged_error_from_gap hI.1 hI.2 hJ.1 hJ.2 he

theorem graph_region_closed {n : ℕ} (Q : Set (Fin n → ℝ))
    (u v : (Fin n → ℝ) → ℝ) (hQ : IsClosed Q)
    (hu : Continuous u) (hv : Continuous v) :
    IsClosed {p : (Fin n → ℝ) × ℝ | p.1 ∈ Q ∧ u p.1 ≤ p.2 ∧ p.2 ≤ v p.1} := by
  exact (hQ.preimage continuous_fst).inter
    ((isClosed_le (hu.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (hv.comp continuous_fst)))

end JordanReduction

section ProductIntegral
theorem fubini_measure (f : ℝ × ℝ → ℝ) (Q R : Set ℝ)
    (h : IntegrableOn f (Q ×ˢ R) (volume.prod volume)) :
    (∫ z in Q ×ˢ R, f z ∂(volume.prod volume)) =
      ∫ x in Q, ∫ y in R, f (x,y) :=
  MeasureTheory.setIntegral_prod f h

theorem fubini_indicator_measure (f : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ))
    (h : Integrable (S.indicator f) (volume.prod volume)) :
    (∫ z, S.indicator f z ∂(volume.prod volume)) =
      ∫ x, ∫ y, S.indicator f (x,y) :=
  MeasureTheory.integral_prod _ h
end ProductIntegral

section Jacobian
open MeasureTheory.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]

theorem differentiable_null_image_measure (f : E → E) (S : Set E)
    (hd : DifferentiableOn ℝ f S) (h : μ S = 0) :
    μ (f '' S) = 0 :=
  MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hd h

theorem volume_change_measure (f : E → E) (D : E → E →L[ℝ] E)
    (S : Set E) (hs : MeasurableSet S)
    (hd : ∀ x ∈ S, HasFDerivWithinAt f (D x) S x) (hi : InjOn f S) :
    μ (f '' S) = ∫⁻ x in S, ENNReal.ofReal |(D x).det| ∂μ :=
  (MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image μ hs hd hi).symm

theorem change_variables_measure (f : E → E) (D : E → E →L[ℝ] E)
    (S : Set E) (hs : MeasurableSet S)
    (hd : ∀ x ∈ S, HasFDerivWithinAt f (D x) S x) (hi : InjOn f S)
    (g : E → ℝ) :
    (∫ y in f '' S, g y ∂μ) =
      ∫ x in S, |(D x).det| • g (f x) ∂μ :=
  MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul μ hs hd hi g

theorem local_volume_measure_estimate (A : E →L[ℝ] E) (m : ℝ≥0)
    (h : ENNReal.ofReal |A.det| < m) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), ∀ (S : Set E) (f : E → E),
      ApproximatesLinearOn f A S δ → μ (f '' S) ≤ m * μ S :=
  MeasureTheory.addHaar_image_le_mul_of_det_lt μ A h

end Jacobian

section Polar
theorem polar_measure_formula (f : ℝ × ℝ → ℝ) :
    (∫ p in polarCoord.target, p.1 • f (polarCoord.symm p)) = ∫ p, f p :=
  integral_comp_polarCoord_symm f

theorem disk_area_radial_calculation (R : ℝ) :
    (∫ r in 0..R, (2*Real.pi)*r) = Real.pi*R^2 := by
  rw [intervalIntegral.integral_const_mul]
  rw [integral_id]
  ring

theorem gaussian_integrable : Integrable (fun x : ℝ => Real.exp (-x^2)) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) one_pos

theorem gaussian_improper_value (a b : ℕ → ℝ)
    (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => ∫ x in a n..b n, Real.exp (-x^2)) atTop (𝓝 (Real.sqrt Real.pi)) := by
  rw [← gaussian_value]
  exact intervalIntegral_tendsto_integral gaussian_integrable ha hb

end Polar


section DarbouxBridge

-- Common refinements are an explicit hypothesis, rather than silently
-- assuming the refinement geometry has been formalized.
theorem darboux_actual_criterion {a b : ℝ} (f : ℝ → ℝ)
    (hne : Nonempty (Partition a b))
    (hl : BddAbove (Set.range (lowerSum (a := a) (b := b) f)))
    (hu : BddBelow (Set.range (upperSum (a := a) (b := b) f)))
    (hcross : ∀ P Q : Partition a b, lowerSum f P ≤ upperSum f Q)
    (href : ∀ P Q : Partition a b, ∃ R : Partition a b,
      lowerSum f P ≤ lowerSum f R ∧ upperSum f R ≤ upperSum f Q) :
    DarbouxIntegrable (a := a) (b := b) f ↔
      ∀ ε > 0, ∃ P : Partition a b, upperSum f P - lowerSum f P < ε := by
  let := hne
  let l := sSup (Set.range (lowerSum (a := a) (b := b) f))
  let u := sInf (Set.range (upperSum (a := a) (b := b) f))
  have hlow : ∀ P : Partition a b, lowerSum f P ≤ l :=
    fun P => le_csSup hl ⟨P,rfl⟩
  have hupp : ∀ P : Partition a b, u ≤ upperSum f P :=
    fun P => csInf_le hu ⟨P,rfl⟩
  have hle : l ≤ u := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨Q,rfl⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨P,rfl⟩
    exact hcross P Q
  have hap : ∀ ε > 0, ∃ P : Partition a b,
      l-ε < lowerSum f P ∧ upperSum f P < u+ε := by
    intro ε hε
    obtain ⟨x,hx,hx'⟩ := exists_lt_of_lt_csSup (Set.range_nonempty
      (lowerSum (a := a) (b := b) f)) (show l-ε < l by linarith)
    obtain ⟨P,rfl⟩ := hx
    obtain ⟨y,hy,hy'⟩ := exists_lt_of_csInf_lt (Set.range_nonempty
      (upperSum (a := a) (b := b) f)) (show u < u+ε by linarith)
    obtain ⟨Q,rfl⟩ := hy
    obtain ⟨R,hR,hR'⟩ := href P Q
    exact ⟨R,hx'.trans_le hR,hR'.trans_lt hy'⟩
  exact darboux_gap_criterion _ _ l u hlow hupp hle hap

-- A bridge from certified integral bounds to equality of Darboux and
-- Lebesgue values, without assuming the two values are equal.
theorem darboux_value_identification {a b : ℝ} (f : ℝ → ℝ)
    (hne : Nonempty (Partition a b))
    (_hl : BddAbove (Set.range (lowerSum (a := a) (b := b) f)))
    (_hu : BddBelow (Set.range (upperSum (a := a) (b := b) f)))
    (h : DarbouxIntegrable (a := a) (b := b) f)
    (hb : ∀ P : Partition a b,
      lowerSum f P ≤ (∫ x in a..b, f x) ∧
        (∫ x in a..b, f x) ≤ upperSum f P) :
    sSup (Set.range (lowerSum (a := a) (b := b) f)) = ∫ x in a..b, f x := by
  let := hne
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨P,rfl⟩
    exact (hb P).1
  · change sSup (Set.range (lowerSum (a := a) (b := b) f)) =
      sInf (Set.range (upperSum (a := a) (b := b) f)) at h
    rw [h]
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨P,rfl⟩
    exact (hb P).2

theorem partition_cell_integral_bounds {a b : ℝ} (f : ℝ → ℝ)
    (P : Partition a b) (i : Fin P.n)
    (hf : IntervalIntegrable f volume (P.points i.castSucc) (P.points i.succ))
    (hl : BddBelow (f '' cell P i)) (hu : BddAbove (f '' cell P i)) :
    sInf (f '' cell P i) * width P i ≤
        (∫ x in P.points i.castSucc..P.points i.succ, f x) ∧
      (∫ x in P.points i.castSucc..P.points i.succ, f x) ≤
        sSup (f '' cell P i) * width P i := by
  exact integral_two_sided_bound f _ _ _ _
    (P.strict.monotone (Fin.castSucc_le_succ i)) hf
    (fun x hx => ⟨csInf_le hl ⟨x,hx,rfl⟩,le_csSup hu ⟨x,hx,rfl⟩⟩)

theorem log_integral_definition (x : ℝ) (hx : 0 < x) :
    (∫ t in 1..x, t⁻¹) = Real.log x := by
  rw [integral_inv_of_pos one_pos hx, div_one]

end DarbouxBridge

section FurtherSeriesAudit
theorem alternating_convergence_and_error (b : ℕ → ℝ)
    (hm : Antitone b) (hn : ∀ n, 0 ≤ b n)
    (hz : Tendsto b atTop (𝓝 0)) :
    ∃ L : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n, (-1)^i*b i) atTop (𝓝 L) ∧
      ∀ n, |L - (∑ i ∈ Finset.range n, (-1)^i*b i)| ≤ b n := by
  obtain ⟨L,hL⟩ := hm.tendsto_alternating_series_of_tendsto_zero hz
  refine ⟨L,hL,?_⟩
  intro n
  let S := fun k : ℕ => ∑ i ∈ Finset.range k, (-1 : ℝ)^i*b i
  have hstep : S (n+1) - S n = (-1 : ℝ)^n*b n := by
    simp [S, Finset.sum_range_succ]
  have habs : |S (n+1)-S n| ≤ b n := by
    rw [hstep,abs_mul,abs_pow]
    simp [abs_of_nonneg (hn n)]
  have heven : ∀ k : ℕ, S (2*k) ≤ L := fun k => hm.alternating_series_le_tendsto hL k
  have hodd : ∀ k : ℕ, L ≤ S (2*k+1) := fun k => hm.tendsto_le_alternating_series hL k
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · have he : n = 2*k := by omega
    have hs : S n ≤ L := he ▸ heven k
    have ht : L ≤ S (n+1) := by rw [he]; exact hodd k
    exact alternating_remainder_bound (S n) (S (n+1)) L (b n)
      ⟨min_le_iff.mpr (Or.inl hs),le_max_iff.mpr (Or.inr ht)⟩ habs
  · have he : n = 2*k+1 := by omega
    have hs : L ≤ S n := he ▸ hodd k
    have ht : S (n+1) ≤ L := by
      rw [show n+1 = 2*(k+1) by omega]
      exact heven (k+1)
    exact alternating_remainder_bound (S n) (S (n+1)) L (b n)
      ⟨min_le_iff.mpr (Or.inr ht),le_max_iff.mpr (Or.inl hs)⟩ habs

theorem series_root_divergence_from_frequent_lower_bound (a : ℕ → ℂ)
    (h : ∃ᶠ n in atTop, 1 ≤ ‖a n‖) : ¬ Summable a := by
  intro hs
  have ht : Tendsto (fun n => ‖a n‖) atTop (𝓝 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  apply h
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
  exact not_le.mpr hn

end FurtherSeriesAudit

section JordanBridge
open scoped ENNReal

theorem box_volume_measure_agreement {n : ℕ} (a b : Fin n → ℝ) :
    volume (boxSet a b) = ENNReal.ofReal (boxVolume a b) := by
  rw [boxSet, Set.pi_univ_Icc, Real.volume_Icc_pi]
  unfold boxVolume
  rw [ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    by_cases h : 0 ≤ b i-a i
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h), ENNReal.ofReal_zero,
        ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]
  · exact fun _ _ => le_max_right _ _

theorem jordan_null_measure_bound {n : ℕ} (S : Set (Fin n → ℝ))
    (h : JordanNull S) (ε : ℝ) (hε : 0 < ε) :
    volume S ≤ ENNReal.ofReal ε := by
  obtain ⟨k,a,b,hc,hv⟩ := h ε hε
  calc
    volume S ≤ volume (⋃ j, boxSet (a j) (b j)) := measure_mono hc
    _ ≤ ∑' j, volume (boxSet (a j) (b j)) := measure_iUnion_le _
    _ = ENNReal.ofReal (∑ j, boxVolume (a j) (b j)) := by
      rw [tsum_fintype]
      simp_rw [box_volume_measure_agreement]
      rw [ENNReal.ofReal_sum_of_nonneg]
      exact fun j _ => jordan_box_volume_nonnegative (a j) (b j)
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hv.le

theorem jordan_null_is_measure_zero {n : ℕ} (S : Set (Fin n → ℝ))
    (h : JordanNull S) : volume S = 0 := by
  have hb := jordan_null_measure_bound S h 1 one_pos
  have ht : volume S ≠ ⊤ := ne_of_lt (hb.trans_lt ENNReal.ofReal_lt_top)
  by_contra hn
  have hp : 0 < (volume S).toReal := ENNReal.toReal_pos hn ht
  have he := jordan_null_measure_bound S h ((volume S).toReal/2) (by linarith)
  have he' := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ (volume S).toReal/2)] at he'
  linarith

theorem jordan_null_compact_measure_zero {n : ℕ} (S : Set (Fin n → ℝ))
    (h : JordanNull S) : volume (closure S) = 0 :=
  jordan_null_is_measure_zero _ (jordan_null_closed_cover S h)

theorem jordan_measurable_frontier_measure_zero {n : ℕ} (S : Set (Fin n → ℝ))
    (h : JordanMeasurable S) : volume (frontier S) = 0 :=
  jordan_null_is_measure_zero _ h.2

end JordanBridge

section LagrangeNormalization
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem lagrange_regular_multipliers (f : E → F) (g : E → ℝ) (a : E)
    (A : E →L[ℝ] F) (B : E →L[ℝ] ℝ)
    (he : IsLocalExtrOn g {x | f x = f a} a)
    (hf : HasStrictFDerivAt f A a) (hg : HasStrictFDerivAt g B a)
    (hs : Function.Surjective A) :
    ∃ L : Module.Dual ℝ F, ∀ x, B x = L (A x) := by
  obtain ⟨L,c,hn,h⟩ := lagrange_general_multipliers f g a A B he hf hg
  have hc : c ≠ 0 := by
    intro hc
    have hz : L = 0 := by
      ext y
      obtain ⟨x,rfl⟩ := hs y
      simpa [hc] using h x
    exact hn (by simp [hz,hc])
  refine ⟨(-c⁻¹) • L,?_⟩
  intro x
  have hx := h x
  change L (A x)+c*B x=0 at hx
  change B x = -c⁻¹*L (A x)
  field_simp
  nlinarith

end LagrangeNormalization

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

#print axioms width_nonnegative
#print axioms tagged_sum_bounds
#print axioms tagged_error_from_gap
#print axioms refinement_lower_bound
#print axioms refinement_upper_bound
#print axioms monotone_interval_integrable
#print axioms integral_linear_integrable
#print axioms integral_abs_integrable
#print axioms integral_product_continuous
#print axioms integral_split_iff
#print axioms integral_two_sided_bound
#print axioms primitive_lipschitz_estimate
#print axioms integral_mean_value_from_intermediate
#print axioms substitution_integral
#print axioms integration_by_parts
#print axioms primitive_cauchy_criterion
#print axioms improper_absolute_convergence
#print axioms improper_comparison
#print axioms complex_components_tendsto
#print axioms series_partial_cauchy
#print axioms series_positive_criterion
#print axioms series_rearrangement_summable
#print axioms series_ratio_converges
#print axioms series_ratio_diverges
#print axioms series_geometric_majorant
#print axioms integral_test_bounded_equivalence
#print axioms alternating_remainder_bound
#print axioms euclidean_sequential_compact
#print axioms euclidean_bounded_subsequence
#print axioms closed_sequence_direction
#print axioms compact_finite_subcover
#print axioms continuous_preimage_open
#print axioms compact_extrema
#print axioms continuous_linear_continuous
#print axioms c1_characterization
#print axioms derivative_scalar
#print axioms derivative_product
#print axioms direction_derivative
#print axioms local_min_stationary
#print axioms local_max_stationary
#print axioms second_derivative_symmetry
#print axioms quadratic_positive_remainder
#print axioms quadratic_negative_remainder
#print axioms taylor_line_remainder
#print axioms inverse_local_two_sided
#print axioms everywhere_invertible_open
#print axioms implicit_local_equations
#print axioms implicit_tangent_derivative
#print axioms implicit_derivative_algebra
#print axioms constraint_curve_tangent
#print axioms lagrange_general_multipliers
#print axioms jordan_null_subset
#print axioms jordan_box_volume_nonnegative
#print axioms jordan_coordinate_flat_box
#print axioms jordan_boundary_null_from_indicator_oscillation
#print axioms jordan_null_closed_cover
#print axioms box_continuous_measure_integrable
#print axioms fubini_slice_squeeze
#print axioms graph_region_closed
#print axioms fubini_measure
#print axioms fubini_indicator_measure
#print axioms differentiable_null_image_measure
#print axioms volume_change_measure
#print axioms change_variables_measure
#print axioms local_volume_measure_estimate
#print axioms polar_measure_formula
#print axioms disk_area_radial_calculation
#print axioms gaussian_integrable
#print axioms gaussian_improper_value

#print axioms darboux_actual_criterion
#print axioms darboux_value_identification
#print axioms partition_cell_integral_bounds
#print axioms log_integral_definition
#print axioms alternating_convergence_and_error
#print axioms series_root_divergence_from_frequent_lower_bound
#print axioms box_volume_measure_agreement
#print axioms jordan_null_measure_bound
#print axioms jordan_null_is_measure_zero
#print axioms jordan_null_compact_measure_zero
#print axioms jordan_measurable_frontier_measure_zero
#print axioms lagrange_regular_multipliers

#eval IO.println "END CAL2-005"
end Tokuron.CAL2
