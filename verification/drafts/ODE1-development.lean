import Mathlib

/-!
# Tokuron ODE1: Mathlib-first development, batch 001
Not a formal submission. Planned targets: plans/ODE1.md.
Pinned Mathlib: fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The ambient Banach-space statements specialize to finite-dimensional real spaces.
-/
noncomputable section
open Set Metric Function Filter
open scoped NNReal Topology
open intervalIntegral MeasureTheory

namespace Tokuron.ODE1

section Integral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Differential form on an open time domain. -/
def SolvesOn (f : ℝ → E → E) (I : Set ℝ) (y : ℝ → E) : Prop :=
  ∀ t ∈ I, HasDerivAt y (f t (y t)) t

def InitialSolution (f : ℝ → E → E) (I : Set ℝ) (t₀ : ℝ) (x₀ : E)
    (y : ℝ → E) : Prop :=
  t₀ ∈ I ∧ y t₀ = x₀ ∧ SolvesOn f I y

theorem solvesOn_continuousOn {f : ℝ → E → E} {I : Set ℝ} {y : ℝ → E}
    (h : SolvesOn f I y) : ContinuousOn y I :=
  HasDerivAt.continuousOn h

-- Lecture 1: integral equation, with all evaluations confined to the interval.
theorem solution_eq_integral {f : ℝ → E → E} {I : Set ℝ} {y : ℝ → E}
    {s t : ℝ} (h : SolvesOn f I y) (hI : uIcc s t ⊆ I)
    (hc : ContinuousOn (Function.uncurry f) (I ×ˢ univ)) :
    y t = y s + ∫ u in s..t, f u (y u) := by
  have hp := ODE.picard_eq_of_hasDerivAt
    (hc.mono (Set.prod_mono hI (subset_refl univ)))
    (fun u hu => (h u (hI hu)).hasDerivWithinAt)
    (fun _ _ => trivial : MapsTo y (uIcc s t) univ)
  exact hp.symm

theorem primitive_solves (g : ℝ → E) (hg : Continuous g) (s : ℝ) (x : E) :
    InitialSolution (fun t _ => g t) univ s x
      (fun t => x + ∫ u in s..t, g u) := by
  refine ⟨trivial, by simp, fun t _ => ?_⟩
  exact (hg.integral_hasStrictDerivAt s t).hasDerivAt.const_add x

theorem integral_solution_converse {f : ℝ → E → E} {a b s : ℝ}
    {x : E} {y : ℝ → E} (hs : s ∈ Icc a b)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hy : ContinuousOn y (Icc a b))
    (heq : ∀ t ∈ Icc a b, y t = x + ∫ u in s..t, f u (y u)) :
    y s = x ∧ SolvesOn f (Ioo a b) y := by
  refine ⟨by simpa using heq s hs, fun t ht => ?_⟩
  have h := ODE.hasDerivWithinAt_picard_Icc hs hf hy (fun _ _ => trivial) x
    (Ioo_subset_Icc_self ht)
  apply (h.congr_of_mem (fun u hu => (heq u hu).symm) (Ioo_subset_Icc_self ht)).hasDerivAt
  exact Icc_mem_nhds ht.1 ht.2

-- Lecture 8: the integral bound (for continuous functions it is also the Riemann bound).
theorem integral_norm_bound (g : ℝ → E) (a b C : ℝ)
    (h : ∀ t ∈ uIcc a b, ‖g t‖ ≤ C) :
    ‖∫ t in a..b, g t‖ ≤ C * |b - a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t ht => h t (uIoc_subset_uIcc ht))

end Integral

section Scalar
-- Lecture 2: separating variables is exactly the chain rule.
theorem separation_identity {y G F g f : ℝ → ℝ} {t : ℝ}
    (hy : HasDerivAt y (f t * g (y t)) t)
    (hg : g (y t) ≠ 0) (hG : HasDerivAt G (1 / g (y t)) (y t))
    (hF : HasDerivAt F (f t) t) :
    HasDerivAt (fun u => G (y u) - F u) 0 t := by
  have h := (hG.comp t hy).sub hF
  convert h using 1
  field_simp
  <;> ring

theorem separation_converse {y G F g f : ℝ → ℝ} {t v : ℝ}
    (hy : HasDerivAt y v t) (hg : g (y t) ≠ 0)
    (hG : HasDerivAt G (1 / g (y t)) (y t))
    (hF : HasDerivAt F (f t) t)
    (hzero : HasDerivAt (fun u => G (y u) - F u) 0 t) :
    HasDerivAt y (f t * g (y t)) t := by
  have h := ((hG.comp t hy).sub hF).unique hzero
  have hv : v = f t * g (y t) := by
    field_simp at h
    <;> nlinarith
  rwa [← hv]

-- Lecture 3: integrating factor, with a primitive of the coefficient.
theorem integrating_factor {A y a b : ℝ → ℝ} {t : ℝ}
    (hA : HasDerivAt A (a t) t)
    (hy : HasDerivAt y (b t - a t * y t) t) :
    HasDerivAt (fun u => Real.exp (A u) * y u)
      (Real.exp (A t) * b t) t := by
  have h := hA.exp.mul hy
  convert h using 1 <;> ring

theorem scalar_linear_formula (a b : ℝ → ℝ) (ha : Continuous a)
    (hb : Continuous b) (s x : ℝ) :
    InitialSolution (fun t y => b t - a t * y) univ s x
      (fun t => Real.exp (-(∫ u in s..t, a u)) *
        (x + ∫ u in s..t, Real.exp (∫ v in s..u, a v) * b u)) := by
  let A : ℝ → ℝ := fun t => ∫ u in s..t, a u
  have hA (t : ℝ) : HasDerivAt A (a t) t := (ha.integral_hasStrictDerivAt s t).hasDerivAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  let B : ℝ → ℝ := fun t => Real.exp (A t) * b t
  have hB : Continuous B := (Real.continuous_exp.comp hAc).mul hb
  refine ⟨trivial, by simp, fun t _ => ?_⟩
  change HasDerivAt (fun t => Real.exp (-A t) * (x + ∫ u in s..t, B u))
    (b t - a t * (Real.exp (-A t) * (x + ∫ u in s..t, B u))) t
  have h := (hA t).neg.exp.mul ((hB.integral_hasStrictDerivAt s t).hasDerivAt.const_add x)
  convert h using 1
  dsimp [B]
  rw [show Real.exp (-A t) * (Real.exp (A t) * b t) = b t by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]]
  ring

-- Lecture 5: local superposition at a point for scalar linear equations.
theorem scalar_linear_superposition {a b c y z : ℝ → ℝ} {t r s : ℝ}
    (hy : HasDerivAt y (b t - a t * y t) t)
    (hz : HasDerivAt z (c t - a t * z t) t) :
    HasDerivAt (fun u => r * y u + s * z u)
      (r * b t + s * c t - a t * (r * y t + s * z t)) t := by
  convert (hy.const_mul r).add (hz.const_mul s) using 1 <;> ring

end Scalar

section Existence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

-- Lecture 9: explicit closed rectangle hypotheses, including the solution's range.
theorem picard_rectangle {f : ℝ → E → E} {a b : ℝ} {t₀ : Icc a b}
    {x₀ x : E} {R r L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ x₀ R r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ y : ℝ → E, Continuous y ∧ y t₀ = x ∧
      MapsTo y (Icc a b) (closedBall x₀ R) ∧
      (∀ t ∈ Icc a b, y t = ODE.picard f t₀ x y t) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t) := by
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  have hmem : MapsTo α.compProj (Icc a b) (closedBall x₀ R) :=
    fun _ _ => α.compProj_mem_closedBall hf.mul_max_le
  have heq (t : ℝ) (ht : t ∈ Icc a b) :
      α.compProj t = ODE.picard f t₀ x α.compProj t := by
    rw [ODE.FunSpace.compProj_of_mem ht]
    exact (ODE.FunSpace.isFixedPt_next_iff hf hx).mp hα ⟨t, ht⟩
  refine ⟨α.compProj, α.continuous_compProj, ?_, hmem, heq, fun t ht => ?_⟩
  · rw [heq _ t₀.2, ODE.picard_apply₀]
  · exact (ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
      α.continuous_compProj.continuousOn hmem x ht).congr_of_mem
      (fun t' ht' => (heq t' ht').symm) ht

theorem picard_local_autonomous {f : E → E} {x₀ : E}
    (hf : ContDiffAt ℝ 1 f x₀) (t₀ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ y : ℝ → E,
      InitialSolution (fun _ => f) (Ioo (t₀ - ε) (t₀ + ε)) t₀ x₀ y := by
  obtain ⟨y, hy, ε, hε, hsol⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  exact ⟨ε, hε, y, ⟨by constructor <;> linarith, hy, hsol⟩⟩

-- Exact Mathlib uniqueness on a time-dependent state domain.
theorem unique_on_open_interval {f : ℝ → E → E} {D : ℝ → Set E}
    {K : ℝ≥0} {a b s : ℝ} {y z : ℝ → E}
    (hf : ∀ t ∈ Ioo a b, LipschitzOnWith K (f t) (D t))
    (hs : s ∈ Ioo a b)
    (hy : SolvesOn f (Ioo a b) y) (hym : ∀ t ∈ Ioo a b, y t ∈ D t)
    (hz : SolvesOn f (Ioo a b) z) (hzm : ∀ t ∈ Ioo a b, z t ∈ D t)
    (h : y s = z s) : EqOn y z (Ioo a b) :=
  ODE_solution_unique_of_mem_Ioo hf hs (fun t ht => ⟨hy t ht,hym t ht⟩)
    (fun t ht => ⟨hz t ht,hzm t ht⟩) h

theorem unique_local {f : ℝ → E → E} {D : ℝ → Set E}
    {K : ℝ≥0} {s : ℝ} {y z : ℝ → E}
    (hf : ∀ᶠ t in 𝓝 s, LipschitzOnWith K (f t) (D t))
    (hy : ∀ᶠ t in 𝓝 s, HasDerivAt y (f t (y t)) t ∧ y t ∈ D t)
    (hz : ∀ᶠ t in 𝓝 s, HasDerivAt z (f t (z t)) t ∧ z t ∈ D t)
    (h : y s = z s) : y =ᶠ[𝓝 s] z :=
  ODE_solution_unique_of_eventually hf hy hz h

end Existence

section Gronwall
-- Lecture 11: integral form with variable coefficient. The elementary proof
-- needs only the fundamental theorem, the integrating factor, and monotonicity.
theorem gronwall_integral (u a : ℝ → ℝ) (hu : Continuous u) (ha : Continuous a)
    (s t c : ℝ) (hst : s ≤ t) (ha0 : ∀ x ∈ Icc s t, 0 ≤ a x)
    (h : ∀ x ∈ Icc s t, u x ≤ c + ∫ v in s..x, a v * u v) :
    u t ≤ c * Real.exp (∫ v in s..t, a v) := by
  let A : ℝ → ℝ := fun x => ∫ v in s..x, a v
  let w : ℝ → ℝ := fun x => c + ∫ v in s..x, a v * u v
  have hA (x : ℝ) : HasDerivAt A (a x) x := (ha.integral_hasStrictDerivAt s x).hasDerivAt
  have hw (x : ℝ) : HasDerivAt w (a x * u x) x :=
    ((ha.mul hu).integral_hasStrictDerivAt s x).hasDerivAt.const_add c
  let F : ℝ → ℝ := fun x => Real.exp (-A x) * w x
  have hF (x : ℝ) : HasDerivAt F
      (Real.exp (-A x) * (a x * (u x - w x))) x := by
    convert (hA x).neg.exp.mul (hw x) using 1 <;> ring
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hant : AntitoneOn F (Icc s t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t) hFc.continuousOn
      (fun x _ => (hF x).hasDerivWithinAt) (by
        intro x hx
        have hx' : x ∈ Icc s t := interior_subset hx
        have huw : u x - w x ≤ 0 := sub_nonpos.mpr (h x hx')
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (mul_nonpos_of_nonneg_of_nonpos (ha0 x hx') huw))
  have hs : F s = c := by simp [F,A,w]
  have ht : F t ≤ c := (hant ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst).trans_eq hs
  have hwt : w t ≤ c * Real.exp (A t) := by
    have hmul := mul_le_mul_of_nonneg_left ht (Real.exp_pos (A t)).le
    change Real.exp (A t) * (Real.exp (-A t) * w t) ≤ Real.exp (A t) * c at hmul
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    simpa [mul_comm] using hmul
  exact (h t ⟨hst,le_rfl⟩).trans hwt

-- Differential form, directly reusing Mathlib's stronger right-derivative inequality.
theorem gronwall_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y y' : ℝ → E} {a b c K : ℝ}
    (hy : ContinuousOn y (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (h0 : ‖y a‖ ≤ c) (h : ∀ t ∈ Ico a b, ‖y' t‖ ≤ K * ‖y t‖) :
    ∀ t ∈ Icc a b, ‖y t‖ ≤ c * Real.exp (K * (t - a)) := by
  intro t ht
  have H := norm_le_gronwallBound_of_norm_deriv_right_le
    (ε := 0) hy hd h0 (fun x hx => by simpa using h x hx) t ht
  simpa only [gronwallBound_ε0] using H

end Gronwall

end Tokuron.ODE1

#print axioms Tokuron.ODE1.SolvesOn
#print axioms Tokuron.ODE1.InitialSolution
#print axioms Tokuron.ODE1.solvesOn_continuousOn
#print axioms Tokuron.ODE1.solution_eq_integral
#print axioms Tokuron.ODE1.primitive_solves
#print axioms Tokuron.ODE1.integral_solution_converse
#print axioms Tokuron.ODE1.integral_norm_bound
#print axioms Tokuron.ODE1.separation_identity
#print axioms Tokuron.ODE1.separation_converse
#print axioms Tokuron.ODE1.integrating_factor
#print axioms Tokuron.ODE1.scalar_linear_formula
#print axioms Tokuron.ODE1.scalar_linear_superposition
#print axioms Tokuron.ODE1.picard_rectangle
#print axioms Tokuron.ODE1.picard_local_autonomous
#print axioms Tokuron.ODE1.unique_on_open_interval
#print axioms Tokuron.ODE1.unique_local
#print axioms Tokuron.ODE1.gronwall_integral
#print axioms Tokuron.ODE1.gronwall_norm
