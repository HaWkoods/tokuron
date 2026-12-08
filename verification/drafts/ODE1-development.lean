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
set_option maxHeartbeats 2000000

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
  apply (h.congr_of_mem (fun u hu => heq u hu) (Ioo_subset_Icc_self ht)).hasDerivAt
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
  have hv : (1 / g (y t)) * (f t * g (y t)) - f t = 0 := by
    field_simp
    <;> ring
  convert h using 1 <;> first | rfl | exact hv.symm | exact hv | (funext u; rfl) | simp only [Function.comp_def, Pi.sub_apply, hv]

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
      (fun t' ht' => heq t' ht') ht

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
    convert (hA x).neg.exp.mul (hw x) using 1 <;> simp only [Pi.neg_apply] <;> ring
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


/-! Lecture 12: general homogeneous linear systems. The independent proof
of the generic linear system in CUR's executed draft (commit d5734c7) is
reused here. It only uses Mathlib Picard-Lindelof, compactness, and gluing;
no differential geometry or same-semester knowledge is imported. -/
section LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Specialization of Mathlib's integral-curve predicate to a homogeneous system. -/
def LinearSolutionOn (A : ℝ → E →L[ℝ] E) (I : Set ℝ)
    (y : ℝ → E) : Prop :=
  IsIntegralCurveOn y (fun t x => A t x) I

theorem linear_short_interval (A : ℝ → E →L[ℝ] E) (a b t₀ : ℝ)
    (ht₀ : t₀ ∈ Icc a b) (x₀ : E) (K : ℝ≥0)
    (hA : ContinuousOn A (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    (hshort : 2*(K:ℝ)*(b-a) ≤ 1) :
    ∃ y : ℝ → E, y t₀=x₀ ∧ LinearSolutionOn A (Icc a b) y := by
  let R : ℝ≥0 := ‖x₀‖₊+1
  let L : ℝ≥0 := 2*K*R
  let t : Icc a b := ⟨t₀,ht₀⟩
  have hp : IsPicardLindelof (fun s x => A s x) t x₀ R 0 L K := by
    constructor
    · intro s hs
      exact ((ContinuousLinearMap.opNorm_le_iff_lipschitzWith).mp (hK s hs)).lipschitzOnWith
    · intro x hx
      exact hA.clm_apply continuousOn_const
    · intro s hs x hx
      have hxr : ‖x-x₀‖ ≤ R := by simpa [Metric.mem_closedBall,dist_eq_norm] using hx
      have hxn : ‖x‖ ≤ 2*(R:ℝ) := by
        have hh := norm_add_le (x-x₀) x₀
        rw [sub_add_cancel] at hh
        have hR : (R:ℝ)=‖x₀‖+1 := by simp [R]
        linarith
      calc
        ‖A s x‖ ≤ ‖A s‖*‖x‖ := (A s).le_opNorm x
        _ ≤ (K:ℝ)*(2*(R:ℝ)) :=
          mul_le_mul (hK s hs) hxn (norm_nonneg _) K.coe_nonneg
        _ = (L:ℝ) := by simp [L]; ring
    · change (L:ℝ)*max (b-t₀) (t₀-a) ≤ (R:ℝ)-0
      have hmax : max (b-t₀) (t₀-a) ≤ b-a :=
        max_le (by linarith [ht₀.1]) (by linarith [ht₀.2])
      calc
        (L:ℝ)*max (b-t₀) (t₀-a) ≤ (L:ℝ)*(b-a) :=
          mul_le_mul_of_nonneg_left hmax L.coe_nonneg
        _ = (R:ℝ)*(2*(K:ℝ)*(b-a)) := by simp [L]; ring
        _ ≤ (R:ℝ)*1 := mul_le_mul_of_nonneg_left hshort R.coe_nonneg
        _ = _ := by ring
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

theorem linear_glue_intervals (A : ℝ → E →L[ℝ] E) {a c b : ℝ}
    (hac : a≤c) (hcb : c≤b) (y z : ℝ → E)
    (hy : LinearSolutionOn A (Icc a c) y)
    (hz : LinearSolutionOn A (Icc c b) z)
    (he : y c=z c) :
    ∃ w : ℝ → E, EqOn w y (Icc a c) ∧ EqOn w z (Icc c b) ∧
      LinearSolutionOn A (Icc a b) w := by
  let w := fun t => if t≤c then y t else z t
  have hwy : EqOn w y (Icc a c) := by
    intro t ht
    exact if_pos ht.2
  have hwz : EqOn w z (Icc c b) := by
    intro t ht
    dsimp [w]
    by_cases h : t≤c
    · have ht' : t=c := le_antisymm h ht.1
      subst t
      rw [if_pos le_rfl,he]
    · exact if_neg h
  refine ⟨w,hwy,hwz,?_⟩
  intro t ht
  rcases lt_trichotomy t c with hlt | heq | hgt
  · have htc : t ∈ Icc a c := ⟨ht.1,hlt.le⟩
    have hd := (hy t htc).congr_of_mem hwy htc
    rw [← hwy htc] at hd
    apply hd.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds hlt)] with s hs hsc
    exact ⟨hs.1,hsc.le⟩
  · subst t
    have htc₁ : c ∈ Icc a c := ⟨hac,le_rfl⟩
    have htc₂ : c ∈ Icc c b := ⟨le_rfl,hcb⟩
    have hd₁ := (hy c htc₁).congr_of_mem hwy htc₁
    have hd₂ := (hz c htc₂).congr_of_mem hwz htc₂
    rw [← hwy htc₁] at hd₁
    rw [← hwz htc₂] at hd₂
    have hh := hd₁.union hd₂
    apply hh.mono
    intro s hs
    by_cases hsc : s≤c
    · left; exact ⟨hs.1,hsc⟩
    · right; exact ⟨le_of_lt (lt_of_not_ge hsc),hs.2⟩
  · have htc : t ∈ Icc c b := ⟨hgt.le,ht.2⟩
    have hd := (hz t htc).congr_of_mem hwz htc
    rw [← hwz htc] at hd
    apply hd.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds hgt)] with s hs hsc
    exact ⟨hsc.le,hs.2⟩

theorem linear_interval_pow_bound (A : ℝ → E →L[ℝ] E) (K : ℝ≥0)
    (n : ℕ) (a b t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b) (x₀ : E)
    (hA : ContinuousOn A (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    (hlen : 2*(K:ℝ)*(b-a) ≤ (2:ℝ)^n) :
    ∃ y : ℝ → E, y t₀=x₀ ∧ LinearSolutionOn A (Icc a b) y := by
  induction n generalizing a b t₀ x₀ with
  | zero =>
    exact linear_short_interval A a b t₀ ht₀ x₀ K hA hK (by simpa using hlen)
  | succ n ih =>
    let c := (a+b)/2
    have hab : a≤b := ht₀.1.trans ht₀.2
    have hac : a≤c := by dsimp [c]; linarith
    have hcb : c≤b := by dsimp [c]; linarith
    have hl : Icc a c ⊆ Icc a b := fun t ht => ⟨ht.1,ht.2.trans hcb⟩
    have hr : Icc c b ⊆ Icc a b := fun t ht => ⟨hac.trans ht.1,ht.2⟩
    have hll : 2*(K:ℝ)*(c-a) ≤ (2:ℝ)^n := by
      rw [pow_succ] at hlen
      dsimp [c]
      nlinarith only [hlen]
    have hrr : 2*(K:ℝ)*(b-c) ≤ (2:ℝ)^n := by
      rw [pow_succ] at hlen
      dsimp [c]
      nlinarith only [hlen]
    by_cases htc : t₀≤c
    · have ht : t₀ ∈ Icc a c := ⟨ht₀.1,htc⟩
      obtain ⟨y,hy₀,hy⟩ := ih a c t₀ ht x₀ (hA.mono hl)
        (fun t ht => hK t (hl ht)) hll
      obtain ⟨z,hz₀,hz⟩ := ih c b c ⟨le_rfl,hcb⟩ (y c) (hA.mono hr)
        (fun t ht => hK t (hr ht)) hrr
      obtain ⟨w,hwy,hwz,hw⟩ := linear_glue_intervals A hac hcb y z hy hz hz₀.symm
      exact ⟨w,(hwy ht).trans hy₀,hw⟩
    · have ht : t₀ ∈ Icc c b := ⟨le_of_lt (lt_of_not_ge htc),ht₀.2⟩
      obtain ⟨z,hz₀,hz⟩ := ih c b t₀ ht x₀ (hA.mono hr)
        (fun t ht => hK t (hr ht)) hrr
      obtain ⟨y,hy₀,hy⟩ := ih a c c ⟨hac,le_rfl⟩ (z c) (hA.mono hl)
        (fun t ht => hK t (hl ht)) hll
      obtain ⟨w,hwy,hwz,hw⟩ := linear_glue_intervals A hac hcb y z hy hz hy₀
      exact ⟨w,(hwz ht).trans hz₀,hw⟩

-- ODE1-Lecture12: existence on an arbitrary compact interval for a continuous
-- linear operator coefficient. No restriction on the size of the interval.
theorem compact_linear_exists (A : ℝ → E →L[ℝ] E) (a b t₀ : ℝ)
    (ht₀ : t₀ ∈ Icc a b) (x₀ : E) (hA : ContinuousOn A (Icc a b)) :
    ∃ y : ℝ → E, y t₀=x₀ ∧ LinearSolutionOn A (Icc a b) y := by
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc a b).Nonempty from ⟨t₀,ht₀⟩) hA.norm
  let K := ‖A p‖₊
  have hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K := fun t ht => hmax ht
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*(K:ℝ)*(b-a)) (by norm_num : (1:ℝ)<2)
  exact linear_interval_pow_bound A K n a b t₀ ht₀ x₀ hA hK hn.le

-- Uniqueness in the relative interior, using the compact-interval bound
-- on the operator norm. Endpoints follow by continuous extension.
theorem open_linear_unique (A : ℝ → E →L[ℝ] E) (a b t₀ : ℝ)
    (ht₀ : t₀ ∈ Ioo a b) (hA : ContinuousOn A (Icc a b))
    (y z : ℝ → E)
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (A t (y t)) t)
    (hz : ∀ t ∈ Ioo a b, HasDerivAt z (A t (z t)) t)
    (h₀ : y t₀=z t₀) : EqOn y z (Ioo a b) := by
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc a b).Nonempty from ⟨t₀,Ioo_subset_Icc_self ht₀⟩) hA.norm
  let K := ‖A p‖₊
  apply ODE_solution_unique_of_mem_Ioo
    (v := fun t x => A t x) (s := fun _ => univ) (K := K) _ ht₀ _ _ h₀
  · intro t ht
    exact ((ContinuousLinearMap.opNorm_le_iff_lipschitzWith).mp
      (hmax (Ioo_subset_Icc_self ht))).lipschitzOnWith
  · exact fun t ht => ⟨hy t ht,trivial⟩
  · exact fun t ht => ⟨hz t ht,trivial⟩

end LinearODE

section LinearODEGlobal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem linearSolutionOn_mono (A : ℝ → E →L[ℝ] E) {I J : Set ℝ}
    (y : ℝ → E) (h : LinearSolutionOn A I y) (hJI : J⊆I) :
    LinearSolutionOn A J y :=
  fun t ht => (h t (hJI ht)).mono hJI

theorem linear_compact_unique (A : ℝ → E →L[ℝ] E) (a b t₀ : ℝ)
    (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b))
    (y z : ℝ → E) (hy : LinearSolutionOn A (Icc a b) y)
    (hz : LinearSolutionOn A (Icc a b) z) (h₀ : y t₀=z t₀) :
    EqOn y z (Icc a b) := by
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc a b).Nonempty from ⟨t₀,ht₀⟩) hA.norm
  let K := ‖A p‖₊
  have hLip : ∀ t ∈ Icc a b, LipschitzOnWith K (A t) univ := by
    intro t ht
    exact ((ContinuousLinearMap.opNorm_le_iff_lipschitzWith).mp
      (hmax ht)).lipschitzOnWith
  have hyc : ContinuousOn y (Icc a b) := HasDerivWithinAt.continuousOn hy
  have hzc : ContinuousOn z (Icc a b) := HasDerivWithinAt.continuousOn hz
  have hright : Icc t₀ b⊆Icc a b := fun t ht => ⟨ht₀.1.trans ht.1,ht.2⟩
  have hleft : Icc a t₀⊆Icc a b := fun t ht => ⟨ht.1,ht.2.trans ht₀.2⟩
  have hr (f : ℝ → E) (hf : LinearSolutionOn A (Icc a b) f) :
      ∀ t ∈ Ico t₀ b, HasDerivWithinAt f (A t (f t)) (Ici t) t := by
    intro t ht
    have htI : t ∈ Icc a b := ⟨ht₀.1.trans ht.1,ht.2.le⟩
    apply (hf t htI).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds ht.2)] with s hs hsb
    exact ⟨htI.1.trans hs,hsb.le⟩
  have hl (f : ℝ → E) (hf : LinearSolutionOn A (Icc a b) f) :
      ∀ t ∈ Ioc a t₀, HasDerivWithinAt f (A t (f t)) (Iic t) t := by
    intro t ht
    have htI : t ∈ Icc a b := ⟨ht.1.le,ht.2.trans ht₀.2⟩
    apply (hf t htI).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds ht.1)] with s hs hsa
    exact ⟨hsa.le,hs.trans htI.2⟩
  have heR : EqOn y z (Icc t₀ b) := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun t x => A t x) (s := fun _ => univ) (K := K)
      (fun t ht => hLip t (hright ⟨ht.1,ht.2.le⟩))
      (hyc.mono hright) (hr y hy) (fun _ _ => trivial)
      (hzc.mono hright) (hr z hz) (fun _ _ => trivial) h₀
  have heL : EqOn y z (Icc a t₀) := by
    apply ODE_solution_unique_of_mem_Icc_left
      (v := fun t x => A t x) (s := fun _ => univ) (K := K)
      (fun t ht => hLip t (hleft ⟨ht.1.le,ht.2⟩))
      (hyc.mono hleft) (hl y hy) (fun _ _ => trivial)
      (hzc.mono hleft) (hl z hz) (fun _ _ => trivial) h₀
  intro t ht
  by_cases h : t≤t₀
  · exact heL ⟨ht.1,h⟩
  · exact heR ⟨le_of_lt (lt_of_not_ge h),ht.2⟩

-- Every point of an interval has a compact subinterval containing that
-- point and the initial point, and forming a relative neighborhood.
theorem interval_compact_nhds (I : Set ℝ)
    (hI : ∀ a ∈ I, ∀ b ∈ I, Icc a b ⊆ I)
    (s t : ℝ) (hs : s∈I) (ht : t∈I) :
    ∃ a b : ℝ, a∈I ∧ b∈I ∧ s∈Icc a b ∧ t∈Icc a b ∧
      Icc a b ⊆ I ∧ Icc a b ∈ 𝓝[I] t := by
  have ha : ∃ a∈I, a ≤ s ∧ a ≤ t ∧ Ici a ∈ 𝓝[I] t := by
    by_cases h : ∃ a∈I, a<t
    · obtain ⟨u,hu,hut⟩ := h
      let a := min u s
      have haI : a∈I := by
        rcases min_choice u s with h|h
        · rw [show a=u from h]; exact hu
        · rw [show a=s from h]; exact hs
      have hat : a<t := lt_of_le_of_lt (min_le_left _ _) hut
      exact ⟨a,haI,min_le_right _ _,hat.le,
        mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hat)⟩
    · have hle : ∀ x∈I, t ≤ x := by
        intro x hx
        exact le_of_not_gt (fun hxt => h ⟨x,hx,hxt⟩)
      exact ⟨t,ht,hle s hs,le_rfl,
        mem_of_superset self_mem_nhdsWithin (fun x hx => hle x hx)⟩
  have hb : ∃ b∈I, s ≤ b ∧ t ≤ b ∧ Iic b ∈ 𝓝[I] t := by
    by_cases h : ∃ b∈I, t<b
    · obtain ⟨u,hu,htu⟩ := h
      let b := max u s
      have hbI : b∈I := by
        rcases max_choice u s with h|h
        · rw [show b=u from h]; exact hu
        · rw [show b=s from h]; exact hs
      have htb : t<b := lt_of_lt_of_le htu (le_max_left _ _)
      exact ⟨b,hbI,le_max_right _ _,htb.le,
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htb)⟩
    · have hle : ∀ x∈I, x ≤ t := by
        intro x hx
        exact le_of_not_gt (fun htx => h ⟨x,hx,htx⟩)
      exact ⟨t,ht,hle s hs,le_rfl,
        mem_of_superset self_mem_nhdsWithin (fun x hx => hle x hx)⟩
  obtain ⟨a,ha,has,hat,hna⟩ := ha
  obtain ⟨b,hb,hsb,htb,hnb⟩ := hb
  exact ⟨a,b,ha,hb,⟨has,hsb⟩,⟨hat,htb⟩,hI a ha b hb,inter_mem hna hnb⟩

-- The pointwise chosen compact solutions agree on every compact
-- subinterval containing the initial point. This is the global
-- solution, not merely the assertion of local existence.
theorem interval_linear_exists_unique (A : ℝ → E →L[ℝ] E)
    (I : Set ℝ) (hI : ∀ a ∈ I, ∀ b ∈ I, Icc a b ⊆ I)
    (s : ℝ) (hs : s∈I) (x₀ : E) (hA : ContinuousOn A I) :
    ∃ y : ℝ → E, y s=x₀ ∧ LinearSolutionOn A I y ∧
      ∀ z : ℝ → E, z s=x₀ → LinearSolutionOn A I z → EqOn z y I := by
  classical
  have hsub (t : I) : Icc (min s (t:ℝ)) (max s (t:ℝ)) ⊆ I := by
    rcases min_choice s (t:ℝ) with hl|hl <;>
      rcases max_choice s (t:ℝ) with hr|hr <;>
      rw [hl,hr] <;> apply hI <;> first | exact hs | exact t.property
  have hsol (t : I) : ∃ y : ℝ → E, y s=x₀ ∧
      LinearSolutionOn A (Icc (min s (t:ℝ)) (max s (t:ℝ))) y :=
    compact_linear_exists A _ _ s ⟨min_le_left _ _,le_max_left _ _⟩ x₀
      (hA.mono (hsub t))
  choose u hu₀ hu using hsol
  let y : ℝ → E := fun t => if ht : t∈I then u ⟨t,ht⟩ t else 0
  have hys : y s=x₀ := by
    simp only [y,dif_pos hs,hu₀]
  have hcohere (a b : ℝ) (hJ : Icc a b ⊆ I) (hsJ : s∈Icc a b)
      (w : ℝ → E) (hw₀ : w s=x₀) (hw : LinearSolutionOn A (Icc a b) w) :
      EqOn y w (Icc a b) := by
    intro t ht
    have htI := hJ ht
    have hJt : Icc (min s t) (max s t) ⊆ Icc a b := by
      intro x hx
      exact ⟨(le_min hsJ.1 ht.1).trans hx.1,hx.2.trans (max_le hsJ.2 ht.2)⟩
    have he := linear_compact_unique A (min s t) (max s t) s
      ⟨min_le_left _ _,le_max_left _ _⟩ (hA.mono (hsub ⟨t,htI⟩))
      (u ⟨t,htI⟩) w (hu ⟨t,htI⟩)
      (linearSolutionOn_mono A w hw hJt) ((hu₀ ⟨t,htI⟩).trans hw₀.symm)
    simp only [y,dif_pos htI]
    exact he ⟨min_le_right _ _,le_max_right _ _⟩
  refine ⟨y,hys,?_,?_⟩
  · intro t ht
    obtain ⟨a,b,ha,hb,hsJ,htJ,hJ,hn⟩ := interval_compact_nhds I hI s t hs ht
    obtain ⟨w,hw₀,hw⟩ := compact_linear_exists A a b s hsJ x₀ (hA.mono hJ)
    have he := hcohere a b hJ hsJ w hw₀ hw
    have hd := (hw t htJ).congr_of_mem he htJ
    rw [← he htJ] at hd
    exact hd.mono_of_mem_nhdsWithin hn
  · intro z hz₀ hz t ht
    let a := min s t
    let b := max s t
    have hJ : Icc a b ⊆ I := hsub ⟨t,ht⟩
    have hJ₀ : s∈Icc a b := ⟨min_le_left _ _,le_max_left _ _⟩
    have he := hcohere a b hJ hJ₀ z hz₀ (linearSolutionOn_mono A z hz hJ)
    exact (he ⟨min_le_right _ _,le_max_right _ _⟩).symm

end LinearODEGlobal


section AffineSystems
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

-- Lecture 12: the affine system is the restriction of a homogeneous
-- linear system on E × ℝ to the invariant hyperplane of last coordinate 1.
def affineLift (A : E →L[ℝ] E) (b : E) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (A p.1 + p.2 • b, 0)
      map_add' := by
        intro p q
        ext <;> simp [add_smul, add_assoc, add_left_comm, add_comm]
      map_smul' := by
        intro c p
        ext <;> simp [smul_add, mul_smul] }

theorem affineLift_continuous :
    Continuous (fun p : (E →L[ℝ] E) × E => affineLift p.1 p.2) := by
  let L : ((E →L[ℝ] E) × E) →ₗ[ℝ] ((E × ℝ) →L[ℝ] (E × ℝ)) :=
    { toFun := fun p => affineLift p.1 p.2
      map_add' := by
        intro p q
        apply ContinuousLinearMap.ext
        intro v
        apply Prod.ext
        · change (p.1 + q.1) v.1 + v.2 • (p.2 + q.2) =
            (p.1 v.1 + v.2 • p.2) + (q.1 v.1 + v.2 • q.2)
          rw [ContinuousLinearMap.add_apply, smul_add]
          abel
        · change (0 : ℝ) = 0 + 0
          simp
      map_smul' := by
        intro c p
        apply ContinuousLinearMap.ext
        intro v
        apply Prod.ext
        · change (c • p.1) v.1 + v.2 • (c • p.2) =
            c • (p.1 v.1 + v.2 • p.2)
          simp only [ContinuousLinearMap.smul_apply, smul_add, smul_comm v.2 c]
        · change (0 : ℝ) = c • (0 : ℝ)
          simp }
  exact L.continuous_of_finiteDimensional

/-- Specialization of the same predicate to an inhomogeneous system. -/
def AffineSolutionOn (A : ℝ → E →L[ℝ] E) (b : ℝ → E)
    (I : Set ℝ) (y : ℝ → E) : Prop :=
  IsIntegralCurveOn y (fun t x => A t x + b t) I

theorem affine_solution_lift {A : ℝ → E →L[ℝ] E} {b : ℝ → E}
    {I : Set ℝ} {y : ℝ → E} (hy : AffineSolutionOn A b I y) :
    LinearSolutionOn (fun t => affineLift (A t) (b t)) I
      (fun t => (y t, (1 : ℝ))) := by
  intro t ht
  have h := (hy t ht).prodMk (hasDerivWithinAt_const t I (1 : ℝ))
  simpa [affineLift] using h

theorem interval_affine_exists_unique (A : ℝ → E →L[ℝ] E) (b : ℝ → E)
    (I : Set ℝ) (hI : ∀ a ∈ I, ∀ b ∈ I, Icc a b ⊆ I)
    (s : ℝ) (hs : s ∈ I) (x : E) (hA : ContinuousOn A I)
    (hb : ContinuousOn b I) :
    ∃ y : ℝ → E, y s = x ∧ AffineSolutionOn A b I y ∧
      ∀ z : ℝ → E, z s = x → AffineSolutionOn A b I z → EqOn z y I := by
  let B : ℝ → (E × ℝ) →L[ℝ] (E × ℝ) := fun t => affineLift (A t) (b t)
  have hB : ContinuousOn B I :=
    affineLift_continuous.comp_continuousOn (hA.prodMk hb)
  obtain ⟨w,hw₀,hw,huniq⟩ := interval_linear_exists_unique B I hI s hs (x, (1:ℝ)) hB
  have hw₂ : ∀ t ∈ I, HasDerivWithinAt (fun u => (w u).2) (0:ℝ) I t := by
    intro t ht
    have H := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hw t ht)
    simpa [B,affineLift,Function.comp_def] using H
  have hconst : EqOn (fun t => (w t).2) (fun _ => (1:ℝ)) I := by
    obtain ⟨v,hv₀,hv,hvuniq⟩ := interval_linear_exists_unique
      (fun _ => (0:ℝ →L[ℝ] ℝ)) I hI s hs 1 continuousOn_const
    have h1 : (w s).2 = (1:ℝ) := congrArg Prod.snd hw₀
    have hw' : LinearSolutionOn (fun _ => (0:ℝ →L[ℝ] ℝ)) I (fun t => (w t).2) := by
      intro t ht
      simpa using hw₂ t ht
    have hc' : LinearSolutionOn (fun _ => (0:ℝ →L[ℝ] ℝ)) I (fun _ => (1:ℝ)) := by
      intro t ht
      simpa using hasDerivWithinAt_const t I (1:ℝ)
    have he := hvuniq _ h1 hw'
    have hc := hvuniq _ rfl hc'
    intro t ht
    exact (he ht).trans (hc ht).symm
  let y := fun t => (w t).1
  have hy₀ : y s = x := congrArg Prod.fst hw₀
  have hy : AffineSolutionOn A b I y := by
    intro t ht
    have H := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hw t ht)
    simpa [y,B,affineLift,Function.comp_def,hconst ht] using H
  refine ⟨y,hy₀,hy,fun z hz₀ hz t ht => ?_⟩
  have hz' := affine_solution_lift hz
  have h₀ : (z s, (1:ℝ)) = (x, (1:ℝ)) := by rw [hz₀]
  exact congrArg Prod.fst (huniq _ h₀ hz' ht)

end AffineSystems

section Superposition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Lecture 5/12: linear combinations of solutions and affine solution sets.
theorem homogeneous_add {A : ℝ → E →L[ℝ] E} {I : Set ℝ} {y z : ℝ → E}
    (hy : LinearSolutionOn A I y) (hz : LinearSolutionOn A I z) :
    LinearSolutionOn A I (fun t => y t + z t) := by
  intro t ht
  change HasDerivWithinAt (y + z) (A t (y t + z t)) I t
  rw [map_add]
  exact (hy t ht).add (hz t ht)

theorem homogeneous_smul {A : ℝ → E →L[ℝ] E} {I : Set ℝ} {y : ℝ → E}
    (hy : LinearSolutionOn A I y) (c : ℝ) :
    LinearSolutionOn A I (fun t => c • y t) := by
  intro t ht
  change HasDerivWithinAt (c • y) (A t (c • y t)) I t
  rw [map_smul]
  exact (hy t ht).const_smul c

theorem affine_difference {A : ℝ → E →L[ℝ] E} {b : ℝ → E} {I : Set ℝ} {y z : ℝ → E}
    (hy : AffineSolutionOn A b I y) (hz : AffineSolutionOn A b I z) :
    LinearSolutionOn A I (fun t => y t - z t) := by
  intro t ht
  have H := (hy t ht).sub (hz t ht)
  convert H using 1
  change A t (y t - z t) = (A t (y t) + b t) - (A t (z t) + b t)
  rw [map_sub]
  abel

theorem affine_add_homogeneous {A : ℝ → E →L[ℝ] E} {b : ℝ → E}
    {I : Set ℝ} {y z : ℝ → E}
    (hy : AffineSolutionOn A b I y) (hz : LinearSolutionOn A I z) :
    AffineSolutionOn A b I (fun t => y t + z t) := by
  intro t ht
  have H := (hy t ht).add (hz t ht)
  convert H using 1
  change A t (y t + z t) + b t = (A t (y t) + b t) + A t (z t)
  rw [map_add]
  abel

end Superposition


section LocalTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A local rectangle contained in the domain, with a uniform bound and
state-variable Lipschitz constant. On Euclidean spaces, joint continuity
and a locally uniform state Lipschitz condition imply these data. -/
def RectangleData (f : ℝ → E → E) (D : Set (ℝ × E)) (s : ℝ) (x : E) : Prop :=
  ∃ δ : ℝ, ∃ R L K : ℝ≥0, 0 < δ ∧ 0 < R ∧
    (Icc (s-δ) (s+δ) ×ˢ closedBall x R) ⊆ D ∧
    (∀ t ∈ Icc (s-δ) (s+δ), LipschitzOnWith K (f t) (closedBall x R)) ∧
    (∀ y ∈ closedBall x R, ContinuousOn (fun t => f t y) (Icc (s-δ) (s+δ))) ∧
    (∀ t ∈ Icc (s-δ) (s+δ), ∀ y ∈ closedBall x R, ‖f t y‖ ≤ L)

/-- Existence in an open domain, from explicit local bounds. No globally
Lipschitz or globally bounded vector field is required. -/
theorem rectangle_local_exists {f : ℝ → E → E} {D : Set (ℝ × E)}
    {s : ℝ} {x : E} (hd : RectangleData f D s x) :
    ∃ ε > (0:ℝ), ∃ y : ℝ → E,
      InitialSolution f (Ioo (s-ε) (s+ε)) s x y ∧
      ∀ t ∈ Ioo (s-ε) (s+ε), (t,y t) ∈ D := by
  obtain ⟨δ,R,L,K,hδ,hR,hD,hK,hc,hL⟩ := hd
  let ε : ℝ := min δ ((R:ℝ)/(L+1))
  have hε : 0 < ε := lt_min hδ (by positivity)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hsub : Icc (s-ε) (s+ε) ⊆ Icc (s-δ) (s+δ) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let t₀ : Icc (s-ε) (s+ε) := ⟨s, by constructor <;> linarith⟩
  have hp : IsPicardLindelof f t₀ x R 0 L K := by
    constructor
    · exact fun t ht => hK t (hsub ht)
    · exact fun z hz => (hc z hz).mono hsub
    · exact fun t ht z hz => hL t (hsub ht) z hz
    · change (L:ℝ) * max (s+ε-s) (s-(s-ε)) ≤ (R:ℝ)-0
      have hle : ε ≤ (R:ℝ)/((L:ℝ)+1) := min_le_right _ _
      have hprod := (le_div_iff₀ (by positivity : 0 < (L:ℝ)+1)).mp hle
      rw [show s+ε-s=ε by ring, show s-(s-ε)=ε by ring, max_self,sub_zero]
      nlinarith
  obtain ⟨y,hyc,hy₀,hym,hyI,hy⟩ := picard_rectangle hp
    (mem_closedBall_self (show (0:ℝ) ≤ (0:ℝ≥0) by simp))
  refine ⟨ε,hε,y,⟨by constructor <;> linarith,hy₀,?_⟩,?_⟩
  · intro t ht
    exact (hy t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · intro t ht
    exact hD ⟨hsub (Ioo_subset_Icc_self ht),hym (Ioo_subset_Icc_self ht)⟩


-- In finite dimension the local bound on the RHS is obtained by compactness,
-- not an additional regularity assumption.
theorem rectangleData_of_continuousOn {f : ℝ → E → E} {D : Set (ℝ × E)}
    [FiniteDimensional ℝ E] {s : ℝ} {x : E} {δ : ℝ} {R K : ℝ≥0}
    (hδ : 0 < δ) (hR : 0 < R)
    (hD : (Icc (s-δ) (s+δ) ×ˢ closedBall x R) ⊆ D)
    (hc : ContinuousOn (Function.uncurry f) D)
    (hK : ∀ t ∈ Icc (s-δ) (s+δ), LipschitzOnWith K (f t) (closedBall x R)) :
    RectangleData f D s x := by
  let Q := Icc (s-δ) (s+δ) ×ˢ closedBall x R
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hQne : Q.Nonempty :=
    ⟨(s,x), ⟨by constructor <;> linarith,mem_closedBall_self R.coe_nonneg⟩⟩
  have hqc : ContinuousOn (Function.uncurry f) Q := hc.mono hD
  obtain ⟨p,hp,hmax⟩ := hQ.exists_isMaxOn hQne hqc.norm
  refine ⟨δ,R,‖f p.1 p.2‖₊,K,hδ,hR,hD,hK,?_,?_⟩
  · intro y hy
    exact hqc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht,hy⟩)
  · intro t ht y hy
    exact hmax (show (t,y) ∈ Q from ⟨ht,hy⟩)

-- The coincidence set is open by local uniqueness and relatively closed
-- by continuity. The preconnectedness theorem is from Mathlib.
theorem coincidence_global {y z : ℝ → E} {I : Set ℝ} (hI : IsOpen I)
    (hconn : IsPreconnected I) (hy : ContinuousOn y I) (hz : ContinuousOn z I)
    {s : ℝ} (hs : s ∈ I) (he : y s = z s)
    (hloc : ∀ t ∈ I, y t = z t → y =ᶠ[𝓝 t] z) :
    EqOn y z I := by
  let U : Set ℝ := {t | t ∈ I ∧ y t = z t}
  have hUI : U ⊆ I := fun _ ht => ht.1
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact Filter.inter_mem (hI.mem_nhds ht.1) (hloc t ht.1 ht.2)
  have hEq : EqOn y z U := fun _ ht => ht.2
  have hEq' : EqOn y z (closure U ∩ I) :=
    hEq.of_subset_closure (hy.mono inter_subset_right) (hz.mono inter_subset_right)
      (fun _ ht => ⟨subset_closure ht,hUI ht⟩) inter_subset_left
  have hcl : closure U ∩ I ⊆ U := fun t ht => ⟨ht.2,hEq' ht⟩
  have hsU : s ∈ U := ⟨hs,he⟩
  have hsub := hconn.subset_of_closure_inter_subset hU ⟨s,hs,hsU⟩ hcl
  exact fun t ht => (hsub ht).2

theorem unique_on_domain {f : ℝ → E → E} {D : Set (ℝ × E)}
    {I : Set ℝ} (hI : IsOpen I) (hconn : IsPreconnected I)
    (hD : ∀ p ∈ D, RectangleData f D p.1 p.2)
    {y z : ℝ → E} {s : ℝ} (hs : s ∈ I)
    (hy : SolvesOn f I y) (hz : SolvesOn f I z)
    (hym : ∀ t ∈ I, (t,y t) ∈ D) (he : y s = z s) :
    EqOn y z I := by
  apply coincidence_global hI hconn (solvesOn_continuousOn hy) (solvesOn_continuousOn hz) hs he
  intro t ht htEq
  obtain ⟨δ,R,L,K,hδ,hR,hsub,hK,hc,hL⟩ := hD (t,y t) (hym t ht)
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have hBall := closedBall_mem_nhds (y t) hR'
  have hyc := (hy t ht).continuousAt
  have hzc := (hz t ht).continuousAt
  have hY : ∀ᶠ u in 𝓝 t, y u ∈ closedBall (y t) R :=
    hyc.tendsto hBall
  have hZ : ∀ᶠ u in 𝓝 t, z u ∈ closedBall (y t) R := by
    have hzBall : closedBall (y t) (R:ℝ) ∈ 𝓝 (z t) := by rw [← htEq]; exact hBall
    exact hzc.tendsto hzBall
  have htime : Icc (t-δ) (t+δ) ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hLip : ∀ᶠ u in 𝓝 t, LipschitzOnWith K (f u) (closedBall (y t) R) :=
    Filter.Eventually.mono htime (fun u hu => hK u hu)
  have hY' : ∀ᶠ u in 𝓝 t, HasDerivAt y (f u (y u)) u ∧ y u ∈ closedBall (y t) R := by
    filter_upwards [hI.mem_nhds ht,hY] with u hu hmem
    exact ⟨hy u hu,hmem⟩
  have hZ' : ∀ᶠ u in 𝓝 t, HasDerivAt z (f u (z u)) u ∧ z u ∈ closedBall (y t) R := by
    filter_upwards [hI.mem_nhds ht,hZ] with u hu hmem
    exact ⟨hz u hu,hmem⟩
  exact unique_local (D := fun _ => closedBall (y t) R) hLip hY' hZ' htEq

end LocalTheory


/-! Common interface: the mathematical notion of solution is the same as
Mathlib's integral curve on an open time domain. The closed-interval
predicate uses within-derivatives, so no artificial endpoint data are needed. -/
section CurveInterface
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem solvesOn_iff_integralCurveOn {f : ℝ → E → E} {I : Set ℝ}
    {y : ℝ → E} (hI : IsOpen I) :
    SolvesOn f I y ↔ IsIntegralCurveOn y f I := by
  constructor
  · exact fun h t ht => (h t ht).hasDerivWithinAt
  · exact fun h t ht => (h t ht).hasDerivAt (hI.mem_nhds ht)

theorem solvesOn_mono {f : ℝ → E → E} {I J : Set ℝ}
    {y : ℝ → E} (h : SolvesOn f I y) (hJI : J ⊆ I) :
    SolvesOn f J y :=
  fun t ht => h t (hJI ht)

theorem solvesOn_congr {f : ℝ → E → E} {I : Set ℝ} {y z : ℝ → E}
    (hI : IsOpen I) (hy : SolvesOn f I y) (he : EqOn z y I) :
    SolvesOn f I z := by
  intro t ht
  have hEq : z =ᶠ[𝓝 t] y := he.eventuallyEq_of_mem (hI.mem_nhds ht)
  rw [he ht]
  exact (hy t ht).congr_of_eventuallyEq hEq

theorem equilibrium_solves {f : ℝ → E → E} {I : Set ℝ} {x : E}
    (h : ∀ t ∈ I, f t x = 0) :
    SolvesOn f I (fun _ => x) := by
  intro t ht
  rw [h t ht]
  exact hasDerivAt_const t x

end CurveInterface

section DomainIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

-- In the earlier wrapper the field was continuous on I × univ.
-- Only continuity on the actual graph's containing time/state domain is needed.
theorem solution_eq_integral_on_domain {f : ℝ → E → E}
    {I : Set ℝ} {U : Set E} {y : ℝ → E} {s t : ℝ}
    (hy : SolvesOn f I y) (hI : uIcc s t ⊆ I)
    (hf : ContinuousOn (Function.uncurry f) (I ×ˢ U))
    (hm : MapsTo y I U) :
    y t = y s + ∫ u in s..t, f u (y u) := by
  exact (ODE.picard_eq_of_hasDerivAt
    (hf.mono (Set.prod_mono hI (subset_refl U)))
    (fun u hu => (hy u (hI hu)).hasDerivWithinAt)
    (fun u hu => hm (hI hu))).symm

theorem integral_solution_on_domain {f : ℝ → E → E}
    {a b s : ℝ} {U : Set E} {x : E} {y : ℝ → E}
    (hs : s ∈ Icc a b)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ U))
    (hy : ContinuousOn y (Icc a b)) (hm : MapsTo y (Icc a b) U)
    (he : ∀ t ∈ Icc a b, y t = x + ∫ u in s..t, f u (y u)) :
    y s = x ∧ IsIntegralCurveOn y f (Icc a b) := by
  refine ⟨by simpa using he s hs, fun t ht => ?_⟩
  exact (ODE.hasDerivWithinAt_picard_Icc hs hf hy hm x ht).congr_of_mem
    (fun u hu => he u hu) ht

end DomainIntegral


section MaximalSolution
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A genuine solution with its open interval of definition.
The values of the representing function outside this interval are irrelevant. -/
structure IVPBranch (f : ℝ → E → E) (D : Set (ℝ × E)) (s : ℝ) (x : E) where
  time : Set ℝ
  curve : ℝ → E
  time_open : IsOpen time
  time_convex : Convex ℝ time
  initial : InitialSolution f time s x curve
  graph_mem : ∀ t ∈ time, (t,curve t) ∈ D

theorem IVPBranch.agree {f : ℝ → E → E} {D : Set (ℝ × E)}
    {s : ℝ} {x : E}
    (hD : ∀ p ∈ D, RectangleData f D p.1 p.2)
    (u v : IVPBranch f D s x) :
    EqOn u.curve v.curve (u.time ∩ v.time) := by
  apply unique_on_domain (u.time_open.inter v.time_open)
    (u.time_convex.inter v.time_convex).isPreconnected hD
    (s := s) ⟨u.initial.1,v.initial.1⟩
  · exact solvesOn_mono u.initial.2.2 inter_subset_left
  · exact solvesOn_mono v.initial.2.2 inter_subset_right
  · exact fun t ht => u.graph_mem t ht.1
  · exact u.initial.2.1.trans v.initial.2.1.symm

/-- Union of the intervals of all solutions of this IVP. -/
def maximalTime (f : ℝ → E → E) (D : Set (ℝ × E)) (s : ℝ) (x : E) : Set ℝ :=
  ⋃ u : IVPBranch f D s x, u.time

theorem maximalTime_open (f : ℝ → E → E) (D : Set (ℝ × E)) (s : ℝ) (x : E) :
    IsOpen (maximalTime f D s x) :=
  isOpen_iUnion fun u => u.time_open

theorem maximalTime_preconnected (f : ℝ → E → E) (D : Set (ℝ × E)) (s : ℝ) (x : E) :
    IsPreconnected (maximalTime f D s x) :=
  isPreconnected_iUnion
    ⟨s, mem_iInter.mpr fun u => u.initial.1⟩
    (fun u => u.time_convex.isPreconnected)

/-- The maximal solution, obtained by gluing all local branches of one IVP.
Uniqueness is equality on the time domain, not equality of arbitrary extensions. -/
theorem maximal_solution_exists {f : ℝ → E → E} {D : Set (ℝ × E)}
    {s : ℝ} {x : E} (hs : (s,x) ∈ D)
    (hD : ∀ p ∈ D, RectangleData f D p.1 p.2) :
    ∃ w : IVPBranch f D s x,
      w.time = maximalTime f D s x ∧
      ∀ u : IVPBranch f D s x, u.time ⊆ w.time ∧ EqOn w.curve u.curve u.time := by
  classical
  obtain ⟨ε,hε,y,hy,hm⟩ := rectangle_local_exists (hD (s,x) hs)
  let u₀ : IVPBranch f D s x :=
    ⟨Ioo (s-ε) (s+ε), y, isOpen_Ioo, convex_Ioo _ _, hy, hm⟩
  let J := maximalTime f D s x
  have hJopen : IsOpen J := maximalTime_open f D s x
  have hJconn : IsPreconnected J := maximalTime_preconnected f D s x
  have hJconv : Convex ℝ J := convex_iff_ordConnected.mpr hJconn.ordConnected
  have hsJ : s ∈ J := mem_iUnion.mpr ⟨u₀,u₀.initial.1⟩
  have hchoose (t : ℝ) (ht : t ∈ J) : ∃ u : IVPBranch f D s x, t ∈ u.time :=
    mem_iUnion.mp ht
  let w : ℝ → E := fun t => if ht : t ∈ J then (Classical.choose (hchoose t ht)).curve t else 0
  have hw (u : IVPBranch f D s x) : EqOn w u.curve u.time := by
    intro t ht
    have htJ : t ∈ J := mem_iUnion.mpr ⟨u,ht⟩
    simp only [w,dif_pos htJ]
    exact IVPBranch.agree hD (Classical.choose (hchoose t htJ)) u
      ⟨Classical.choose_spec (hchoose t htJ),ht⟩
  have hsol : SolvesOn f J w := by
    intro t ht
    obtain ⟨u,hu⟩ := hchoose t ht
    exact solvesOn_congr u.time_open u.initial.2.2 (hw u) t hu
  have hgraph : ∀ t ∈ J, (t,w t) ∈ D := by
    intro t ht
    obtain ⟨u,hu⟩ := hchoose t ht
    rw [hw u hu]
    exact u.graph_mem t hu
  let v : IVPBranch f D s x :=
    ⟨J,w,hJopen,hJconv,⟨hsJ,(hw u₀ u₀.initial.1).trans u₀.initial.2.1,hsol⟩,hgraph⟩
  exact ⟨v,rfl,fun u => ⟨fun t ht => mem_iUnion.mpr ⟨u,ht⟩,hw u⟩⟩

end MaximalSolution


section SolutionSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Canonical representatives of solutions on I, zero off I.
The off-interval condition is just a representation convention; no
regularity or differential equation is required there. -/
def solutionSpace (A : ℝ → E →L[ℝ] E) (I : Set ℝ) : Submodule ℝ (ℝ → E) where
  carrier := {y | LinearSolutionOn A I y ∧ ∀ t ∉ I, y t = 0}
  zero_mem' := by
    refine ⟨?_,fun t ht => rfl⟩
    intro t ht
    change HasDerivWithinAt (fun _ : ℝ => (0:E)) (A t 0) I t
    rw [map_zero]
    exact hasDerivWithinAt_const t I (0:E)
  add_mem' := by
    intro y z hy hz
    exact ⟨homogeneous_add hy.1 hz.1,fun t ht => by simp [hy.2 t ht,hz.2 t ht]⟩
  smul_mem' := by
    intro c y hy
    exact ⟨homogeneous_smul hy.1 c,fun t ht => by simp [hy.2 t ht]⟩

def evaluateSolution (A : ℝ → E →L[ℝ] E) (I : Set ℝ) (t : ℝ) :
    solutionSpace A I →ₗ[ℝ] E where
  toFun y := y.1 t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluateSolution_bijective (A : ℝ → E →L[ℝ] E) (I : Set ℝ)
    (hI : Convex ℝ I) (hA : ContinuousOn A I) {s : ℝ} (hs : s ∈ I) :
    Bijective (evaluateSolution A I s) := by
  classical
  have hJ : ∀ a ∈ I, ∀ b ∈ I, Icc a b ⊆ I :=
    fun a ha b hb => hI.ordConnected.out ha hb
  constructor
  · intro y z he
    have hy : LinearSolutionOn A I y.1 := y.2.1
    have hz : LinearSolutionOn A I z.1 := z.2.1
    have he' : y.1 s = z.1 s := he
    obtain ⟨w,hw₀,hw,huniq⟩ := interval_linear_exists_unique A I hJ s hs (y.1 s) hA
    have hyw := huniq y.1 rfl hy
    have hzw := huniq z.1 he'.symm hz
    apply Subtype.ext
    funext t
    by_cases ht : t ∈ I
    · exact (hyw ht).trans (hzw ht).symm
    · exact (y.2.2 t ht).trans (z.2.2 t ht).symm
  · intro x
    obtain ⟨y,hy₀,hy,_⟩ := interval_linear_exists_unique A I hJ s hs x hA
    let z : ℝ → E := I.indicator y
    have he : EqOn z y I := fun t ht => indicator_of_mem ht _
    have hz : LinearSolutionOn A I z := by
      intro t ht
      rw [he ht]
      exact (hy t ht).congr_of_mem (fun u hu => he hu) ht
    refine ⟨⟨z,hz,fun t ht => indicator_of_notMem ht _⟩,?_⟩
    change z s = x
    exact (he hs).trans hy₀

/-- Initial-value evaluation is a linear isomorphism, not merely a
bijection of individual solutions. -/
noncomputable def evaluationEquiv (A : ℝ → E →L[ℝ] E) (I : Set ℝ)
    (hI : Convex ℝ I) (hA : ContinuousOn A I) (s : I) :
    solutionSpace A I ≃ₗ[ℝ] E :=
  LinearEquiv.ofBijective (evaluateSolution A I s) (evaluateSolution_bijective A I hI hA s.2)

theorem solutionSpace_finrank (A : ℝ → E →L[ℝ] E) (I : Set ℝ)
    (hI : Convex ℝ I) (hA : ContinuousOn A I) (s : I) :
    Module.finrank ℝ (solutionSpace A I) = Module.finrank ℝ E :=
  (evaluationEquiv A I hI hA s).finrank_eq

/-- Fundamental evolution from time s to time t, intrinsically.
In a fixed basis its matrix is the usual transition matrix. -/
noncomputable def evolution (A : ℝ → E →L[ℝ] E) (I : Set ℝ)
    (hI : Convex ℝ I) (hA : ContinuousOn A I) (s t : I) : E ≃ₗ[ℝ] E :=
  (evaluationEquiv A I hI hA s).symm.trans (evaluationEquiv A I hI hA t)

theorem evolution_self (A : ℝ → E →L[ℝ] E) (I : Set ℝ)
    (hI : Convex ℝ I) (hA : ContinuousOn A I) (s : I) (x : E) :
    evolution A I hI hA s s x = x := by
  simp [evolution]

theorem evolution_comp (A : ℝ → E →L[ℝ] E) (I : Set ℝ)
    (hI : Convex ℝ I) (hA : ContinuousOn A I) (s t u : I) (x : E) :
    evolution A I hI hA t u (evolution A I hI hA s t x) =
      evolution A I hI hA s u x := by
  simp [evolution]

theorem evolution_inverse (A : ℝ → E →L[ℝ] E) (I : Set ℝ)
    (hI : Convex ℝ I) (hA : ContinuousOn A I) (s t : I) (x : E) :
    evolution A I hI hA t s (evolution A I hI hA s t x) = x := by
  rw [evolution_comp, evolution_self]

theorem evolution_curve_derivative (A : ℝ → E →L[ℝ] E) (I : Set ℝ)
    (hI : Convex ℝ I) (hA : ContinuousOn A I) (s : I) (x : E) :
    LinearSolutionOn A I ((evaluationEquiv A I hI hA s).symm x).1 :=
  ((evaluationEquiv A I hI hA s).symm x).2.1

end SolutionSpace


section PicardMechanism
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

-- Lecture 8. Supremum metric completeness is provided by Mathlib, not
-- reimplemented with pointwise convergence in the verification code.
theorem compact_curve_space_complete (a b : ℝ) :
    CompleteSpace C(Icc a b, E) := inferInstance

theorem picard_iterate_estimate {f : ℝ → E → E} {a b : ℝ} {t₀ : Icc a b}
    {x₀ x : E} {R r L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ x₀ R r L K) (hx : x ∈ closedBall x₀ r)
    (α β : ODE.FunSpace t₀ x₀ r L) (n : ℕ) :
    dist ((ODE.FunSpace.next hf hx)^[n] α) ((ODE.FunSpace.next hf hx)^[n] β) ≤
      (K * max (b - t₀) (t₀ - a)) ^ n / n ! * dist α β :=
  ODE.FunSpace.dist_iterate_next_iterate_next_le hf hx α β n

-- The usual first-iterate contraction estimate is the n = 1 case
-- of the more general factorial estimate in the library.
theorem picard_first_estimate {f : ℝ → E → E} {a b : ℝ} {t₀ : Icc a b}
    {x₀ x : E} {R r L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ x₀ R r L K) (hx : x ∈ closedBall x₀ r)
    (α β : ODE.FunSpace t₀ x₀ r L) :
    dist (ODE.FunSpace.next hf hx α) (ODE.FunSpace.next hf hx β) ≤
      K * max (b - t₀) (t₀ - a) * dist α β := by
  simpa using picard_iterate_estimate hf hx α β 1

end PicardMechanism

section VariationOfConstants
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Product rule behind variation of constants, independent of coordinates.
This is the computation used after constructing the fundamental operator. -/
theorem variation_product {A P : ℝ → E →L[ℝ] E} {b c : ℝ → E}
    {t : ℝ} (hP : HasDerivAt P ((A t).comp (P t)) t)
    (hc : HasDerivAt c (b t) t) :
    HasDerivAt (fun u => P u (c u))
      (A t (P t (c t)) + P t (b t)) t := by
  exact hP.clm_apply hc

/-- Variation of constants for a differentiable fundamental operator P
with a continuous inverse Q. Establishing these properties for the
canonical evolution operator is a separate finite-dimensional bridge. -/
theorem variation_formula {A P Q : ℝ → E →L[ℝ] E} {b : ℝ → E}
    (hP : ∀ t, HasDerivAt P ((A t).comp (P t)) t)
    (hQ : Continuous Q) (hb : Continuous b)
    (hPQ : ∀ t x, P t (Q t x) = x)
    (s : ℝ) (x : E) :
    InitialSolution (fun t y => A t y + b t) univ s x
      (fun t => P t (Q s x + ∫ u in s..t, Q u (b u))) := by
  let g : ℝ → E := fun t => Q t (b t)
  have hg : Continuous g := hQ.clm_apply hb
  let c : ℝ → E := fun t => Q s x + ∫ u in s..t, g u
  have hc (t : ℝ) : HasDerivAt c (g t) t :=
    (hg.integral_hasStrictDerivAt s t).hasDerivAt.const_add (Q s x)
  refine ⟨trivial,by simp [hPQ],fun t _ => ?_⟩
  have h := variation_product (hP t) (hc t)
  simpa [g,c,hPQ] using h

end VariationOfConstants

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

#print axioms Tokuron.ODE1.LinearSolutionOn
#print axioms Tokuron.ODE1.linear_short_interval
#print axioms Tokuron.ODE1.linear_glue_intervals
#print axioms Tokuron.ODE1.linear_interval_pow_bound
#print axioms Tokuron.ODE1.compact_linear_exists
#print axioms Tokuron.ODE1.open_linear_unique
#print axioms Tokuron.ODE1.linearSolutionOn_mono
#print axioms Tokuron.ODE1.linear_compact_unique
#print axioms Tokuron.ODE1.interval_compact_nhds
#print axioms Tokuron.ODE1.interval_linear_exists_unique

#print axioms Tokuron.ODE1.affineLift
#print axioms Tokuron.ODE1.affineLift_continuous
#print axioms Tokuron.ODE1.AffineSolutionOn
#print axioms Tokuron.ODE1.affine_solution_lift
#print axioms Tokuron.ODE1.interval_affine_exists_unique
#print axioms Tokuron.ODE1.homogeneous_add
#print axioms Tokuron.ODE1.homogeneous_smul
#print axioms Tokuron.ODE1.affine_difference
#print axioms Tokuron.ODE1.affine_add_homogeneous

#print axioms Tokuron.ODE1.RectangleData
#print axioms Tokuron.ODE1.rectangle_local_exists

#print axioms Tokuron.ODE1.rectangleData_of_continuousOn
#print axioms Tokuron.ODE1.coincidence_global
#print axioms Tokuron.ODE1.unique_on_domain

#print axioms Tokuron.ODE1.solvesOn_iff_integralCurveOn
#print axioms Tokuron.ODE1.solvesOn_mono
#print axioms Tokuron.ODE1.solvesOn_congr
#print axioms Tokuron.ODE1.equilibrium_solves
#print axioms Tokuron.ODE1.solution_eq_integral_on_domain
#print axioms Tokuron.ODE1.integral_solution_on_domain

#print axioms Tokuron.ODE1.IVPBranch
#print axioms Tokuron.ODE1.IVPBranch.agree
#print axioms Tokuron.ODE1.maximalTime
#print axioms Tokuron.ODE1.maximalTime_open
#print axioms Tokuron.ODE1.maximalTime_preconnected
#print axioms Tokuron.ODE1.maximal_solution_exists

#print axioms Tokuron.ODE1.solutionSpace
#print axioms Tokuron.ODE1.evaluateSolution
#print axioms Tokuron.ODE1.evaluateSolution_bijective
#print axioms Tokuron.ODE1.evaluationEquiv
#print axioms Tokuron.ODE1.solutionSpace_finrank
#print axioms Tokuron.ODE1.evolution
#print axioms Tokuron.ODE1.evolution_self
#print axioms Tokuron.ODE1.evolution_comp
#print axioms Tokuron.ODE1.evolution_inverse
#print axioms Tokuron.ODE1.evolution_curve_derivative

#print axioms Tokuron.ODE1.compact_curve_space_complete
#print axioms Tokuron.ODE1.picard_iterate_estimate
#print axioms Tokuron.ODE1.picard_first_estimate
#print axioms Tokuron.ODE1.variation_product
#print axioms Tokuron.ODE1.variation_formula
