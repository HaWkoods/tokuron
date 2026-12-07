import Mathlib

/-!
# ANA1 — 解析学Ⅰ — verification development draft 007 (diagnostic repair in progress)

Fixed manuscript: verification/drafts/ANA1/*.tex, commit 6acca2d4ea5dd21af72921d049b8eab9dcc750f9.
PDF blob: 6094d4758c764f432dc96075d20eebe3ba3db0c6.
Ledger: b99fdfa03d5fa1622778bce0e6a91ff914056049.

This is NOT a complete submission. Candidate 007 has not been executed. The companion
coverage record distinguishes complete-statement candidates, partial results,
and missing targets. Mathlib alternative proofs and exact? searches are
attempts, not evidence of successful compilation. No unproved declarations
are introduced. Riemann integration is not silently replaced by Lebesgue
integration: the interval/circle results are explicitly partial bridges.
-/
namespace Tokuron.ANA1
open Set Filter Topology MeasureTheory AddCircle
open scoped BigOperators Topology NNReal ENNReal
noncomputable section
set_option maxHeartbeats 2000000
-- ANA1-D-1.1 [full_candidate]
section Norms
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

-- Mathlib's normed space includes the metric induced by its norm.
theorem d1_1 (x y : X) (a : 𝕜) :
    (‖x‖ = 0 ↔ x = 0) ∧ ‖a • x‖ = ‖a‖ * ‖x‖ ∧
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ ∧ dist x y = ‖x - y‖ := by
  exact ⟨norm_eq_zero, norm_smul a x, norm_add_le x y, dist_eq_norm x y⟩

-- ANA1-P-1.2 [full_candidate]
theorem p1_2 (x y : X) : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := by
  exact abs_norm_sub_norm_le x y

theorem p1_2_cont : Continuous (fun x : X => ‖x‖) := continuous_norm

-- ANA1-P-1.4 [full_candidate]
theorem p1_4 (x y : ℕ → X) (a : ℕ → 𝕜) (u v : X) (c : 𝕜)
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v))
    (ha : Tendsto a atTop (𝓝 c)) :
    Tendsto (fun n => x n + y n) atTop (𝓝 (u + v)) ∧
    Tendsto (fun n => a n • x n) atTop (𝓝 (c • u)) :=
  ⟨hx.add hy, ha.smul hx⟩
end Norms

-- ANA1-T-1.5 [partial_candidate]
-- Two norm structures on isomorphic finite-dimensional spaces.
-- Bounds below express equivalence of the two norms; the topology/Cauchy corollaries
-- still need their explicit correspondence declarations.
theorem t1_5_bounds {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
    (e : X ≃ₗ[𝕜] Y) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : X,
      c * ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ C * ‖x‖ := by
  let f : X →L[𝕜] Y := e.toLinearMap.toContinuousLinearMap
  let g : Y →L[𝕜] X := e.symm.toLinearMap.toContinuousLinearMap
  refine ⟨1 / (‖g‖ + 1), ‖f‖ + 1, by positivity, by positivity, ?_⟩
  intro x
  have h1 : ‖x‖ ≤ ‖g‖ * ‖e x‖ := by
    simpa [g] using g.le_opNorm (e x)
  have h2 : ‖e x‖ ≤ ‖f‖ * ‖x‖ := by
    simpa [f] using f.le_opNorm x
  constructor
  · have hp : 0 < ‖g‖ + 1 := by positivity
    rw [one_div, inv_mul_eq_div]
    apply (div_le_iff₀ hp).2
    nlinarith [norm_nonneg (e x)]
  · nlinarith [norm_nonneg x]

-- ANA1-P-1.7 [full_candidate]
theorem p1_7 {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] (x y : X) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  nlinarith [parallelogram_law_with_norm 𝕜 x y]

-- ANA1-D-2.1 [full_candidate]
section Series
variable {X : Type*} [NormedAddCommGroup X]
def PartialSums (a : ℕ → X) (N : ℕ) : X := ∑ i ∈ Finset.range N, a i

def SeriesConverges (a : ℕ → X) : Prop :=
  ∃ s : X, Tendsto (PartialSums a) atTop (𝓝 s)

def AbsConverges (a : ℕ → X) : Prop := Summable (fun n => ‖a n‖)
-- The Banach assumption is [CompleteSpace X] in the normed-space context.

-- ANA1-P-2.2 [full_candidate]
theorem p2_2_closed {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 X]
    [CompleteSpace X] (S : Submodule 𝕜 X) (h : IsClosed (S : Set X)) :
    CompleteSpace S := by
  exact h.isComplete.completeSpace_coe

theorem p2_2_finite {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 X]
    [FiniteDimensional 𝕜 X] : CompleteSpace X := FiniteDimensional.completeSpace 𝕜 X

theorem p2_2_finite_closed {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 X]
    (S : Submodule 𝕜 X) [FiniteDimensional 𝕜 S] : IsClosed (S : Set X) := by
  exact Submodule.isClosed_of_finiteDimensional S

-- ANA1-T-2.3 [full_candidate]
theorem t2_3_cauchy [CompleteSpace X] (a : ℕ → X) :
    SeriesConverges a ↔ CauchySeq (PartialSums a) := by
  constructor
  · rintro ⟨s, hs⟩
    exact hs.cauchySeq
  · exact cauchySeq_tendsto_of_complete

theorem t2_3_tail_cauchy [CompleteSpace X] (a : ℕ → X) :
    SeriesConverges a ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ m n : ℕ, N ≤ m → N ≤ n → ‖PartialSums a m - PartialSums a n‖ < ε := by
  rw [t2_3_cauchy]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp h) ε hε
    exact ⟨N, fun m n hm hn => by simpa only [dist_eq_norm] using hN m hm n hn⟩
  · intro h
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun m hm n hn => by simpa only [dist_eq_norm] using hN m n hm hn⟩

theorem t2_3_abs [CompleteSpace X] (a : ℕ → X) (h : AbsConverges a) :
    Summable a ∧ SeriesConverges a ∧ ‖∑' n, a n‖ ≤ ∑' n, ‖a n‖ := by
  have ha : Summable a := h.of_norm
  exact ⟨ha, ⟨∑' n, a n, ha.hasSum.tendsto_sum_nat⟩, by
    first | exact norm_tsum_le_tsum_norm h | exact?⟩

theorem t2_3_tail [CompleteSpace X] (a : ℕ → X) (h : AbsConverges a) (N : ℕ) :
    Summable (fun n => a (n+N)) ∧
      ‖∑' n, a (n+N)‖ ≤ ∑' n, ‖a (n+N)‖ := by
  have htail : Summable (fun n => ‖a (n+N)‖) := by
    exact (summable_nat_add_iff N).mpr h
  exact ⟨htail.of_norm, by first | exact norm_tsum_le_tsum_norm htail | exact?⟩

-- ANA1-T-2.4 [partial_candidate]
-- Forward implication; the converse requires construction of a summable telescoping
-- subsequence in an initially incomplete space and is not counted as finished.
theorem t2_4_forward [CompleteSpace X] (a : ℕ → X) (h : AbsConverges a) :
    SeriesConverges a := (t2_3_abs a h).2.1

-- ANA1-P-2.5 [full_candidate]
theorem p2_5 [CompleteSpace X] (a : ℕ → X) (h : AbsConverges a)
    (e : ℕ ≃ ℕ) :
    HasSum (fun n => a (e n)) (∑' n, a n) := by
  have ha : Summable a := h.of_norm
  exact (e.hasSum_iff).2 ha.hasSum

-- ANA1-P-2.7 [partial_candidate]
-- Linearity is stated in terms of the ordered partial sums, not unconditional sums.
theorem p2_7_linear {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 X]
    (a b : ℕ → X) (s t : X) (c d : 𝕜)
    (ha : Tendsto (PartialSums a) atTop (𝓝 s))
    (hb : Tendsto (PartialSums b) atTop (𝓝 t)) :
    Tendsto (PartialSums (fun n => c • a n + d • b n)) atTop (𝓝 (c • s + d • t)) := by
  have h := (ha.const_smul c).add (hb.const_smul d)
  have heq : PartialSums (fun n => c • a n + d • b n) =
      (fun n => c • PartialSums a n + d • PartialSums b n) := by
    funext n
    simp only [PartialSums, Finset.sum_add_distrib, Finset.smul_sum]
  rw [heq]
  exact h
end Series

-- ANA1-D-3.1 [full_candidate]
-- Discrete domain for all bounded functions, and arbitrary topological domain for BCF.
abbrev BoundedFunctions (D X : Type*) [NormedAddCommGroup X] :=
  lp (fun _ : D => X) (⊤ : ℝ≥0∞)

abbrev BoundedContinuousFunctions (D X : Type*) [TopologicalSpace D]
    [NormedAddCommGroup X] := BoundedContinuousFunction D X

-- ANA1-T-3.2 [full_candidate]
theorem t3_2_bounded (D X : Type*) [NormedAddCommGroup X] [CompleteSpace X] :
    CompleteSpace (BoundedFunctions D X) := inferInstance

theorem t3_2_continuous (D X : Type*) [TopologicalSpace D] [NormedAddCommGroup X]
    [CompleteSpace X] : CompleteSpace (BoundedContinuousFunctions D X) := inferInstance

-- ANA1-C-3.3 [full_candidate]
theorem c3_3_bounded {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup X] (f : C(K, X)) :
    ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := ⟨‖f‖, f.norm_coe_le_norm⟩

theorem c3_3_complete (K X : Type*) [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup X] [CompleteSpace X] : CompleteSpace C(K, X) := inferInstance

-- ANA1-D-3.4 [partial_candidate]
abbrev EllInf (𝕜 : Type*) [RCLike 𝕜] := lp (fun _ : ℕ => 𝕜) (⊤ : ℝ≥0∞)
abbrev EllOne (𝕜 : Type*) [RCLike 𝕜] := lp (fun _ : ℕ => 𝕜) (1 : ℝ≥0∞)
def IsCZero {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) : Prop :=
  Tendsto a atTop (𝓝 0)

-- c₀ represented as the normed subtype of ℓ∞; linear-subspace structure remains to be bundled.
abbrev CZero (𝕜 : Type*) [RCLike 𝕜] :=
  {a : EllInf 𝕜 // IsCZero (fun n => a n)}

-- ANA1-T-3.5 [partial_candidate]
theorem t3_5_inf (𝕜 : Type*) [RCLike 𝕜] : CompleteSpace (EllInf 𝕜) := inferInstance
theorem t3_5_one (𝕜 : Type*) [RCLike 𝕜] : CompleteSpace (EllOne 𝕜) := inferInstance

-- ANA1-D-3.7 [full_candidate]
abbrev EllTwo (𝕜 : Type*) [RCLike 𝕜] := lp (fun _ : ℕ => 𝕜) (2 : ℝ≥0∞)

-- ANA1-T-3.8 [partial_candidate]
theorem t3_8_complete (𝕜 : Type*) [RCLike 𝕜] : CompleteSpace (EllTwo 𝕜) := inferInstance

theorem t3_8_norm (𝕜 : Type*) [RCLike 𝕜] (a : EllTwo 𝕜) :
    ‖a‖ ^ 2 = ∑' n, ‖a n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) a
  simpa [Real.rpow_natCast] using h

-- ANA1-D-4.1 [full_candidate]
section Uniform
variable {D X : Type*} [NormedAddCommGroup X]
def Pointwise (f : ℕ → D → X) (g : D → X) : Prop :=
  ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))

def Uniformly (f : ℕ → D → X) (g : D → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x, ‖f n x - g x‖ < ε

theorem d4_1_iff (f : ℕ → D → X) (g : D → X) :
    Uniformly f g ↔ TendstoUniformly f g atTop := by
  rw [Metric.tendstoUniformly_iff]
  simp only [Uniformly, eventually_atTop, dist_eq_norm]
  constructor
  · intro h ε hε
    obtain ⟨N,hN⟩ := h ε hε
    exact ⟨N, fun n hn x => by simpa only [norm_sub_rev] using hN n hn x⟩
  · intro h ε hε
    obtain ⟨N,hN⟩ := h ε hε
    exact ⟨N, fun n hn x => by simpa only [norm_sub_rev] using hN n hn x⟩

-- ANA1-T-4.2 [full_candidate]
theorem t4_2 [CompleteSpace X] (f : ℕ → D → X) :
    (∃ g : D → X, Uniformly f g) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        ∀ x, ‖f m x - f n x‖ < ε := by
  constructor
  · rintro ⟨g, hg⟩ ε hε
    obtain ⟨N, hN⟩ := hg (ε/2) (by linarith)
    refine ⟨N, ?_⟩
    intro m hm n hn x
    calc
      ‖f m x - f n x‖ ≤ ‖f m x - g x‖ + ‖f n x - g x‖ := by
        simpa [dist_eq_norm, norm_sub_rev] using (dist_triangle (f m x) (g x) (f n x))
      _ < ε := by linarith [hN m hm x, hN n hn x]
  · intro h
    classical
    have hc (x : D) : CauchySeq (fun n => f n x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := h ε hε
      exact ⟨N, fun m hm n hn => by simpa [dist_eq_norm] using hN m hm n hn x⟩
    choose g hg using fun x => cauchySeq_tendsto_of_complete (hc x)
    refine ⟨g, ?_⟩
    intro ε hε
    obtain ⟨N, hN⟩ := h (ε/2) (by linarith)
    refine ⟨N, ?_⟩
    intro n hn x
    have ht : Tendsto (fun m => ‖f n x - f m x‖) atTop (𝓝 ‖f n x - g x‖) :=
      (tendsto_const_nhds.sub (hg x)).norm
    have he : ∀ᶠ m in atTop, ‖f n x - f m x‖ ≤ ε/2 :=
      eventually_atTop.2 ⟨N, fun m hm => (hN n hn m hm x).le⟩
    have hle := le_of_tendsto ht he
    linarith

-- ANA1-T-4.3 [full_candidate]
theorem t4_3 [TopologicalSpace D] (f : ℕ → D → X) (g : D → X)
    (hf : ∀ n, Continuous (f n)) (h : TendstoUniformly f g atTop) :
    Continuous g := by
  exact h.continuous (Filter.Eventually.of_forall hf).frequently

-- ANA1-D-4.5 [full_candidate]
def LocallyUniformOnCompacts [TopologicalSpace D] (f : ℕ → D → X) (g : D → X) : Prop :=
  ∀ K : Set D, IsCompact K → TendstoUniformlyOn f g atTop K

-- ANA1-P-4.6 [partial_candidate]
-- General neighborhood hypothesis, expressed by explicit compact neighborhoods.
theorem p4_6 [TopologicalSpace D] (f : ℕ → D → X) (g : D → X)
    (hf : ∀ n, Continuous (f n)) (h : LocallyUniformOnCompacts f g)
    (hK : ∀ x : D, ∃ K : Set D, IsCompact K ∧ K ∈ 𝓝 x) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨K, hkc, hkn⟩ := hK x
  have hcont : ContinuousOn g K := by
    exact (h K hkc).continuousOn (Filter.Eventually.of_forall (fun n => (hf n).continuousOn)).frequently
  exact hcont.continuousAt hkn
end Uniform

-- ANA1-T-4.7 [full_candidate]
theorem t4_7 {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : ℕ → K → ℝ) (g : K → ℝ)
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (hp : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hm : (∀ x, Monotone (fun n => f n x)) ∨ (∀ x, Antitone (fun n => f n x))) :
    TendstoUniformly f g atTop := by
  rcases hm with hm | hm
  · exact Monotone.tendstoUniformly_of_forall_tendsto hf (fun _ _ h x => hm x h) hg hp
  · exact Antitone.tendstoUniformly_of_forall_tendsto hf (fun _ _ h x => hm x h) hg hp

-- ANA1-D-4.9 [full_candidate]
def EquicontinuousMetric {K 𝕜 : Type*} [MetricSpace K] [RCLike 𝕜]
    (f : ℕ → K → 𝕜) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : K, dist x y < δ → ∀ n, ‖f n x - f n y‖ < ε

-- ANA1-T-4.10 [partial_candidate]
-- Auxiliary finite-net argument. The diagonal extraction on a countable dense
-- set remains a separate obligation for the complete Arzelà–Ascoli statement.
theorem t4_10_finite_net {K 𝕜 : Type*} [MetricSpace K] [RCLike 𝕜]
    (f : ℕ → K → 𝕜) (he : EquicontinuousMetric f)
    (hnet : ∀ δ : ℝ, 0 < δ → ∃ s : Finset K, ∀ x : K, ∃ y ∈ s, dist x y < δ)
    (hp : ∀ x, CauchySeq (fun n => f n x)) :
    ∃ g : K → 𝕜, Uniformly f g := by
  apply (t4_2 f).2
  intro ε hε
  obtain ⟨δ, hδ, hE⟩ := he (ε/3) (by linarith)
  obtain ⟨s, hs⟩ := hnet δ hδ
  classical
  have hN (y : K) : ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖f m y - f n y‖ < ε/3 := by
    obtain ⟨N, h⟩ := (Metric.cauchySeq_iff.mp (hp y)) (ε/3) (by linarith)
    exact ⟨N, fun m hm n hn => by simpa [dist_eq_norm] using h m hm n hn⟩
  choose N hN using hN
  refine ⟨s.sup N, ?_⟩
  intro m hm n hn x
  obtain ⟨y, hy, hxy⟩ := hs x
  have hle : N y ≤ s.sup N := Finset.le_sup hy
  have hmid := hN y m (hle.trans hm) n (hle.trans hn)
  have hleft := hE x y hxy m
  have hright := hE x y hxy n
  calc
    ‖f m x - f n x‖ ≤ ‖f m x - f m y‖ + ‖f m y - f n x‖ := by simpa only [dist_eq_norm] using dist_triangle (f m x) (f m y) (f n x)
    _ ≤ ‖f m x - f m y‖ + (‖f m y - f n y‖ + ‖f n y - f n x‖) :=
      add_le_add_right (by simpa only [dist_eq_norm] using dist_triangle (f m y) (f n y) (f n x)) _
    _ < ε := by rw [norm_sub_rev (f n y) (f n x)]; linarith

-- ANA1-D-5.2 [partial_candidate]
-- The Mathlib interval integral is a Bochner/Lebesgue integral.
-- These declarations are NOT a proof of Riemann integrability or its bridge.
def ComplexIntervalIntegral (f : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ x in a..b, f x

-- ANA1-P-5.3 [partial_candidate]
theorem p5_3_bochner_bound (f : ℝ → ℂ) (a b : ℝ) (hab : a ≤ b) :
    ‖∫ x in a..b, f x‖ ≤ ∫ x in a..b, ‖f x‖ := by
  exact intervalIntegral.norm_integral_le_integral_norm (f := f) hab

-- ANA1-T-5.4 [partial_candidate]
-- Derivative exchange component only. Existence of the uniform limit from
-- convergence at one point and the full closed-interval statement are not yet included.
theorem t5_4_deriv {𝕜 : Type*} [RCLike 𝕜]
    (f f' : ℕ → 𝕜 → 𝕜) (g g' : 𝕜 → 𝕜) (s : Set 𝕜)
    (hs : IsOpen s) (hd : ∀ n, ∀ x ∈ s, HasDerivAt (f n) (f' n x) x)
    (hu : TendstoUniformlyOn f' g' atTop s)
    (hp : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (x : 𝕜) (hx : x ∈ s) : HasDerivAt g (g' x) x := by
  exact hasDerivAt_of_tendstoUniformlyOn hs hu (Filter.Eventually.of_forall hd) hp hx

-- ANA1-D-6.1 [full_candidate]
def FunctionPartialSums {D X : Type*} [NormedAddCommGroup X]
    (f : ℕ → D → X) (N : ℕ) (x : D) : X := ∑ n ∈ Finset.range N, f n x

-- ANA1-T-6.2 [full_candidate]
theorem t6_2 {D X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (f : ℕ → D → X) (M : ℕ → ℝ) (hM : Summable M)
    (h : ∀ n x, ‖f n x‖ ≤ M n) :
    TendstoUniformly (FunctionPartialSums f) (fun x => ∑' n, f n x) atTop := by
  exact tendstoUniformly_tsum_nat hM h

theorem t6_2_tail {D X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (f : ℕ → D → X) (M : ℕ → ℝ) (hM : Summable M)
    (h : ∀ n x, ‖f n x‖ ≤ M n) (N : ℕ) (x : D) :
    ‖∑' n, f (n+N) x‖ ≤ ∑' n, M (n+N) := by
  have ht : Summable (fun n => M (n+N)) := by exact (summable_nat_add_iff N).mpr hM
  exact tsum_of_norm_bounded ht.hasSum (fun n => h (n+N) x)

-- ANA1-P-6.4 [partial_candidate]
-- Zero-based version of the finite summation-by-parts identity.
theorem p6_4 {𝕜 : Type*} [RCLike 𝕜] (a b : ℕ → 𝕜) (N : ℕ) :
    (∑ k ∈ Finset.range (N+1), a k * b k) =
      (∑ k ∈ Finset.range (N+1), a k) * b N +
        ∑ k ∈ Finset.range N, (∑ j ∈ Finset.range (k+1), a j) * (b k - b (k+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    linear_combination ih

-- ANA1-D-7.1 [partial_candidate]
def PowerSum (a : ℕ → ℂ) (c z : ℂ) : ℂ := ∑' n, a n * (z-c)^n
-- Mathlib formal scalar series radius; the reciprocal root-limsup identity is proved below.
def PowerRadius (a : ℕ → ℂ) : ℝ≥0∞ :=
  (FormalMultilinearSeries.ofScalars ℂ a).radius

-- ANA1-P-7.4 [partial_candidate]
-- Radius lower-bound mechanism: convergence at a nonzero point forces
-- absolute convergence at every strictly smaller radius.
set_option maxHeartbeats 8000000 in
theorem p7_4_inside (a : ℕ → ℂ) (z w : ℂ) (hz : z ≠ 0)
    (hw : ‖w‖ < ‖z‖) (h : Summable (fun n => a n * z^n)) :
    Summable (fun n => ‖a n * w^n‖) := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : (‖z‖₊ : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_tendsto (r := ‖z‖₊)
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, coe_nnNorm, norm_mul, norm_pow, norm_zero]
      using h.tendsto_atTop_zero.norm
  have hw' : (‖w‖₊ : ℝ≥0∞) < (‖z‖₊ : ℝ≥0∞) := by exact_mod_cast hw
  simpa only [p, FormalMultilinearSeries.ofScalars_norm, coe_nnNorm, norm_mul, norm_pow]
    using p.summable_norm_mul_pow (r := ‖w‖₊) (hw'.trans_le hrad)



-- ANA1-P-7.7 [partial_candidate]
theorem p7_7_comparison (a b : ℕ → ℂ) (z : ℂ) (C : ℝ) (hC : 0 < C)
    (h : ∀ᶠ n in atTop, ‖a n‖ ≤ C * ‖b n‖)
    (hb : Summable (fun n => ‖b n * z^n‖)) :
    Summable (fun n => ‖a n * z^n‖) := by
  have hs : Summable (fun n => C * ‖b n * z^n‖) := hb.mul_left C
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_eq (mul_assoc _ _ _)

-- ANA1-T-8.1 [partial_candidate]
def CauchyProduct (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), a k * b (n-k)


-- ANA1-D-9.1 [full_candidate]
-- The identity is the connection between the series definition and library exp.
theorem d9_1_series (z : ℂ) :
    HasSum (fun n : ℕ => z^n / (n.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

-- ANA1-T-9.2 [full_candidate]
theorem t9_2 (z w : ℂ) (x : ℝ) :
    Complex.exp (z+w) = Complex.exp z * Complex.exp w ∧
    Complex.exp 0 = 1 ∧ Complex.exp z ≠ 0 ∧
    Complex.exp (x : ℂ) = (Real.exp x : ℂ) :=
  ⟨Complex.exp_add z w, Complex.exp_zero, Complex.exp_ne_zero z,
    (Complex.ofReal_exp x).symm⟩

-- ANA1-C-9.3 [full_candidate]
theorem c9_3 (m : ℕ) :
    Tendsto (fun t : ℝ => t^m * Real.exp (-t)) atTop (𝓝 0) :=
  Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m

-- ANA1-D-9.4 [full_candidate]
theorem d9_4 (z : ℂ) :
    Complex.cos z = (Complex.exp (z*Complex.I) + Complex.exp (-z*Complex.I))/2 ∧
    Complex.sin z = (Complex.exp (z*Complex.I) - Complex.exp (-z*Complex.I))/(2*Complex.I) := by
  constructor
  · rfl
  · unfold Complex.sin
    simp only [neg_mul]
    field_simp [Complex.I_ne_zero]
    linear_combination (Complex.exp (-(z*Complex.I)) - Complex.exp (z*Complex.I)) * Complex.I_sq

-- ANA1-P-9.5 [partial_candidate]
theorem p9_5_euler (z : ℂ) :
    Complex.exp (z * Complex.I) = Complex.cos z + Complex.I * Complex.sin z := by
  rw [Complex.exp_mul_I, mul_comm (Complex.sin z) Complex.I]

theorem p9_5_real (x : ℝ) :
    Complex.cos (x : ℂ) = (Real.cos x : ℂ) ∧
    Complex.sin (x : ℂ) = (Real.sin x : ℂ) := by
  exact ⟨(Complex.ofReal_cos x).symm, (Complex.ofReal_sin x).symm⟩

-- ANA1-P-9.6 [partial_candidate]
theorem p9_6_norm (z : ℂ) : ‖Complex.exp z‖ = Real.exp z.re := by
  exact Complex.norm_exp z

theorem p9_6_period (z w : ℂ) :
    Complex.exp z = Complex.exp w ↔ ∃ k : ℤ,
      z - w = (k : ℂ) * (2 * Real.pi * Complex.I) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor <;> rintro ⟨k,hk⟩ <;> exact ⟨k, by linear_combination hk⟩

-- ANA1-P-9.8 [partial_candidate]
def CoshExp (z : ℂ) : ℂ := (Complex.exp z + Complex.exp (-z))/2
def SinhExp (z : ℂ) : ℂ := (Complex.exp z - Complex.exp (-z))/2

theorem p9_8_identity (z : ℂ) : CoshExp z ^ 2 - SinhExp z ^ 2 = 1 := by
  have h : Complex.exp z * Complex.exp (-z) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  unfold CoshExp SinhExp
  calc
    _ = Complex.exp z * Complex.exp (-z) := by ring
    _ = 1 := h

-- ANA1-D-10.1 [full_candidate]
def ComplexDifferentiable (f : ℂ → ℂ) (z : ℂ) : Prop := DifferentiableAt ℂ f z
def HolomorphicOn (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, ComplexDifferentiable f z

-- ANA1-P-10.2 [partial_candidate]
-- Complex derivative implies real Fréchet derivative; full converse and
-- coordinate Cauchy–Riemann statement still require separate proofs.
theorem p10_2_real (f : ℂ → ℂ) (z a : ℂ) (h : HasDerivAt f a z) :
    HasFDerivAt f ((1 : ℂ →L[ℂ] ℂ).smulRight a |>.restrictScalars ℝ) z := by
  exact h.hasFDerivAt.restrictScalars ℝ

-- ANA1-P-10.3 [full_candidate]
theorem p10_3 (f g : ℂ → ℂ) (z a b : ℂ)
    (hf : HasDerivAt f a z) (hg : HasDerivAt g b z) :
    HasDerivAt (fun w => f w + g w) (a+b) z ∧
    HasDerivAt (fun w => f w * g w) (a*g z+f z*b) z ∧
    (g z ≠ 0 → HasDerivAt (fun w => f w / g w)
      ((a*g z-f z*b)/(g z)^2) z) := by
  refine ⟨hf.add hg, hf.mul hg, ?_⟩
  intro hz
  exact hf.div hg hz

theorem p10_3_chain (f g : ℂ → ℂ) (z a b : ℂ)
    (hf : HasDerivAt f a z) (hg : HasDerivAt g b (f z)) :
    HasDerivAt (g ∘ f) (b*a) z := hg.comp z hf

-- ANA1-C-10.5 [full_candidate]
theorem c10_5 (z : ℂ) :
    HasDerivAt Complex.exp (Complex.exp z) z ∧
    HasDerivAt Complex.sin (Complex.cos z) z ∧
    HasDerivAt Complex.cos (-Complex.sin z) z :=
  ⟨Complex.hasDerivAt_exp z, Complex.hasDerivAt_sin z, Complex.hasDerivAt_cos z⟩

-- ANA1-P-10.7 [partial_candidate]
theorem p10_7_scale (a v : ℂ) : ‖a*v‖ = ‖a‖ * ‖v‖ := norm_mul a v

theorem p10_7_injective (a : ℂ) (ha : a ≠ 0) :
    Function.Injective (fun v : ℂ => a*v) := by
  intro v w h
  exact mul_left_cancel₀ ha h

-- ANA1-T-11.1 [full_candidate]
section Operators
variable {𝕜 X Y Z : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

theorem t11_1 (T : X →ₗ[𝕜] Y) :
    (Continuous T ↔ ContinuousAt T 0) ∧
    (Continuous T ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖T x‖ ≤ C * ‖x‖) := by
  constructor
  · constructor
    · exact fun h => h.continuousAt
    · intro h
      exact?
  · constructor
    · intro h
      let S : X →L[𝕜] Y := ⟨T, h⟩
      exact ⟨‖S‖, norm_nonneg _, S.le_opNorm⟩
    · rintro ⟨C, hC, h⟩
      exact (T.mkContinuous C h).continuous

-- ANA1-D-11.2 [full_candidate]
-- X →L[𝕜] Y is the bundled bounded linear map space.
theorem d11_2 (T : X →L[𝕜] Y) :
    ‖T‖ = sSup {r : ℝ | ∃ x : X, ‖x‖ ≤ 1 ∧ r = ‖T x‖} := by
  let S : Set ℝ := {r : ℝ | ∃ x : X, ‖x‖ ≤ 1 ∧ r = ‖T x‖}
  have hne : S.Nonempty := ⟨0, 0, by simp, by simp⟩
  have hb : BddAbove S := ⟨‖T‖, by
    rintro r ⟨x,hx,rfl⟩
    exact T.unit_le_opNorm x hx⟩
  change ‖T‖ = sSup S
  apply le_antisymm _ (csSup_le hne (by
    rintro r ⟨x,hx,rfl⟩
    exact T.unit_le_opNorm x hx))
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (f := T)
  · exact le_csSup hb (show 0 ∈ S from ⟨0, by simp, by simp⟩)
  · intro x hx
    exact le_csSup hb (show ‖T x‖ ∈ S from ⟨x,hx.le,rfl⟩)

-- ANA1-P-11.3 [full_candidate]
theorem p11_3 (T : X →L[𝕜] Y) (S : Y →L[𝕜] Z) (x : X) :
    ‖T x‖ ≤ ‖T‖ * ‖x‖ ∧ ‖S.comp T‖ ≤ ‖S‖ * ‖T‖ :=
  ⟨T.le_opNorm x, S.opNorm_comp_le T⟩

-- ANA1-T-11.4 [full_candidate]
theorem t11_4 [CompleteSpace Y] : CompleteSpace (X →L[𝕜] Y) := inferInstance

-- ANA1-T-11.5 [partial_candidate]
-- Geometric-series part; inverse identity and norm bound still pending.
theorem t11_5_series [CompleteSpace X] (A : X →L[𝕜] X) (h : ‖A‖ < 1) :
    Summable (fun n : ℕ => A^n) := summable_geometric_of_norm_lt_one h

-- ANA1-P-11.8 [full_candidate]
theorem p11_8 [FiniteDimensional 𝕜 X] (T : X →ₗ[𝕜] Y) : Continuous T :=
  T.toContinuousLinearMap.continuous
end Operators

-- ANA1-D-12.1 [partial_candidate]
-- Fourier coefficients below use the complex Bochner interval integral.
-- Riemann-to-Bochner equality for the printed hypotheses has not been established.
def FourierCoeffInterval (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ x in -Real.pi..Real.pi, f x * Complex.exp (-(k : ℂ) * x * Complex.I)

def FourierSumInterval (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    FourierCoeffInterval f k * Complex.exp ((k : ℂ) * x * Complex.I)

-- ANA1-P-12.2 [partial_candidate]
-- Orthogonality on the normalized Haar circle. This is not yet the
-- printed Riemann interval identity.
theorem p12_2_circle {T : ℝ} [Fact (0 < T)] :
    Orthonormal ℂ (fun n : ℤ =>
      (AddCircle.fourierLp (T := T) 2 n : MeasureTheory.Lp ℂ 2
        (@AddCircle.haarAddCircle T inferInstance))) :=
  AddCircle.orthonormal_fourier

-- ANA1-D-12.3 [partial_candidate]
def MeanSquare (f : ℝ → ℂ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ x in -Real.pi..Real.pi, ‖f x‖^2

def IntegralInner (f g : ℝ → ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ x in -Real.pi..Real.pi, f x * star (g x)

-- ANA1-D-13.1 [partial_candidate]
def PeriodicConvolution (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ t in -Real.pi..Real.pi, f (x-t)*g t

-- ANA1-P-13.2 [partial_candidate]
def DirichletKernel (N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Complex.exp ((k : ℂ)*t*Complex.I)

theorem p13_2_zero (N : ℕ) :
    DirichletKernel N 0 = (2 * N + 1 : ℂ) := by
  have hc : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2*N+1 := by
    rw [Int.card_Icc]
    omega
  simp [DirichletKernel,hc] <;> push_cast <;> ring


-- ANA1-D-14.1 [full_candidate]
def FejerAverage (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  (1 / (N+1 : ℂ)) * ∑ j ∈ Finset.range (N+1), FourierSumInterval f j x

def FejerKernel (N : ℕ) (t : ℝ) : ℂ :=
  (1 / (N+1 : ℂ)) * ∑ j ∈ Finset.range (N+1), DirichletKernel j t

-- ANA1-C-14.4 [partial_candidate]
-- Mathlib uses Stone–Weierstrass on the circle, an alternative proof of density.
-- The finite trigonometric-polynomial approximation and uniqueness consequences
-- must still be extracted and connected to the manuscript.
theorem c14_4_circle_dense {T : ℝ} [Fact (0 < T)] :
    (Submodule.span ℂ (Set.range (@AddCircle.fourier T))).topologicalClosure = ⊤ :=
  AddCircle.span_fourier_closure_eq_top

-- ANA1-T-15.1 [partial_candidate]
-- Parseval and mean-square series in Mathlib's L² quotient.
-- The real interval/Riemann identification and convergence along symmetric
-- finite intervals are additional obligations before full correspondence.
theorem t15_1_parseval {T : ℝ} [Fact (0 < T)]
    (f : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle T inferInstance)) :
    (∑' n : ℤ, ‖AddCircle.fourierCoeff f n‖^2) =
      ∫ t : AddCircle T, ‖f t‖^2 ∂AddCircle.haarAddCircle :=
  AddCircle.tsum_sq_fourierCoeff f

theorem t15_1_sum {T : ℝ} [Fact (0 < T)]
    (f : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle T inferInstance)) :
    HasSum (fun n : ℤ => AddCircle.fourierCoeff f n • AddCircle.fourierLp 2 n) f :=
  AddCircle.hasSum_fourier_series_L2 f

-- ANA1-P-15.2 [partial_candidate]
-- General L² identity for the interval; Riemann piecewise-continuity-to-L²
-- and symmetric partial sum convergence must be proved for the exact lecture target.
theorem p15_2_interval_parseval {a b : ℝ} {f : ℝ → ℂ}
    (hab : a < b) (h : MemLp f 2 (volume.restrict (Ioc a b))) :
    (∑' n : ℤ, ‖AddCircle.fourierCoeffOn hab f n‖^2) =
      (b-a)⁻¹ • ∫ x in a..b, ‖f x‖^2 :=
  AddCircle.tsum_sq_fourierCoeffOn hab h

-- ANA1-T-15.3 [partial_candidate]
-- Once coefficient summability is proved, Mathlib yields convergence in C(T,ℂ).
-- The C² derivative estimate and interval representation have not been formalized.
theorem t15_3_summable {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) (h : Summable (AddCircle.fourierCoeff f)) :
    HasSum (fun n : ℤ => AddCircle.fourierCoeff f n • AddCircle.fourier n) f :=
  AddCircle.hasSum_fourier_series_of_summable h


-- ANA1-T-8.1 [full_candidate / supplement]
-- Direct Cauchy product, including absolute summability of the coefficients.
theorem t8_1_full (a b : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
    (hb : Summable (fun n => ‖b n‖)) :
    Summable (fun n => ‖CauchyProduct a b n‖) ∧
    HasSum (CauchyProduct a b) ((∑' n, a n) * (∑' n, b n)) := by
  exact ⟨summable_norm_sum_mul_range_of_summable_norm ha hb,
    hasSum_sum_range_mul_of_summable_norm ha hb⟩


-- ANA1-C-8.2 [partial_candidate / supplement]
-- The hypothesis is the absolute convergence consequence of the radius condition.
-- The exact radius characterization in 7.2 is still needed.
theorem c8_2_product (a b : ℕ → ℂ) (z : ℂ)
    (ha : Summable (fun n => ‖a n*z^n‖))
    (hb : Summable (fun n => ‖b n*z^n‖)) :
    HasSum (fun n => CauchyProduct (fun k => a k*z^k) (fun k => b k*z^k) n)
      ((∑' n, a n*z^n) * (∑' n, b n*z^n)) :=
  (t8_1_full _ _ ha hb).2

theorem c8_2_coeff (a b : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    CauchyProduct (fun k => a k*z^k) (fun k => b k*z^k) n =
    CauchyProduct a b n * z^n := by
  unfold CauchyProduct
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  calc
    a k * z^k * (b (n-k) * z^(n-k)) =
      a k * b (n-k) * (z^k * z^(n-k)) := by ring
    _ = a k * b (n-k) * z^n := by rw [← pow_add, Nat.add_sub_of_le hkn]


-- ANA1-T-7.5 [partial_candidate / supplement]
-- Abel's boundary limit, with the actual ordered series convergence hypothesis.
-- Uniform convergence on the entire closed segment remains to be shown.
theorem t7_5_limit (a : ℕ → ℂ) (S : ℂ)
    (h : Tendsto (PartialSums a) atTop (𝓝 S)) :
    Tendsto (fun t : ℝ => ∑' n, a n * (t : ℂ)^n)
      (𝓝[<] (1 : ℝ)) (𝓝 S) := by
  have hh := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt
    (f := a) (l := S) (by change Tendsto (PartialSums a) atTop (𝓝 S); exact h)
  exact hh.comp tendsto_map


-- ANA1-P-9.5 [full_candidate / supplement]
theorem p9_5_series (z : ℂ) :
    HasSum (fun n : ℕ => (-1)^n*z^(2*n)/((2*n).factorial : ℂ)) (Complex.cos z) ∧
    HasSum (fun n : ℕ => (-1)^n*z^(2*n+1)/((2*n+1).factorial : ℂ)) (Complex.sin z) :=
  ⟨Complex.hasSum_cos z, Complex.hasSum_sin z⟩


-- ANA1-P-9.8 [full_candidate / supplement]
theorem p9_8_imaginary (z : ℂ) :
    Complex.cos (z*Complex.I) = CoshExp z ∧
    Complex.sin (z*Complex.I) = Complex.I*SinhExp z := by
  constructor
  · simpa [CoshExp, Complex.cosh] using Complex.cos_mul_I z
  · simpa [SinhExp, Complex.sinh, mul_comm] using Complex.sin_mul_I z

theorem p9_8_real_derivative (x : ℝ) :
    HasDerivAt Real.cosh (Real.sinh x) x ∧
    HasDerivAt Real.sinh (Real.cosh x) x :=
  ⟨Real.hasDerivAt_cosh x, Real.hasDerivAt_sinh x⟩


-- ANA1-C-14.7 [partial_candidate / supplement]
-- Real-valued case of the approximation theorem; the complex-valued case
-- follows by separately approximating the two components, still to be encoded.
theorem c14_7_real (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x - f x| < ε :=
  exists_polynomial_near_of_continuousOn (-1) 1 f hf ε hε


-- ANA1-T-13.3 [partial_candidate / supplement]
-- Whole-line Riemann–Lebesgue theorem via Mathlib, equivalent to the desired
-- interval result only after the zero-extension and integral-identity bridge.
-- This uses the library's normalized transform, not a new definition of the
-- manuscript's Riemann integral.
open scoped FourierTransform in
theorem t13_3_fourier_transform (f : ℝ → ℂ) :
    Tendsto (𝓕 f) (cocompact ℝ) (𝓝 0) :=
  Real.zero_at_infty_fourier f


-- ANA1-P-6.8 [partial_candidate / supplement]
-- Banach algebra version, applicable to bounded functions once their
-- pointwise product and sup norm are identified with a complete normed ring.
theorem p6_8_banach_ring {A : Type*} [NormedRing A] [CompleteSpace A]
    (f g : ℕ → A) (hf : Summable (fun n => ‖f n‖))
    (hg : Summable (fun n => ‖g n‖)) :
    Summable (fun n => ‖∑ k ∈ Finset.range (n+1), f k*g (n-k)‖) ∧
    HasSum (fun n => ∑ k ∈ Finset.range (n+1), f k*g (n-k))
      ((∑' n, f n) * (∑' n, g n)) :=
  ⟨summable_norm_sum_mul_range_of_summable_norm hf hg,
    hasSum_sum_range_mul_of_summable_norm hf hg⟩


-- ANA1-C-6.3 [partial_candidate / supplement]
-- Exact termwise integration for Bochner integrals with a summable
-- numerical majorant. The lecture permits arbitrary uniform convergence
-- of Riemann integrable terms, so this is a supplemental result only.
theorem c6_3_bochner_majorant (f : ℕ → ℝ → ℂ) (a b : ℝ)
    (M : ℕ → ℝ) (hM : Summable M)
    (hf : ∀ n, IntervalIntegrable (f n) volume a b)
    (hb : ∀ n x, x ∈ uIcc a b → ‖f n x‖ ≤ M n) :
    (∫ x in a..b, ∑' n, f n x) = ∑' n, ∫ x in a..b, f n x := by
  have hm : HasSum (fun n => ∫ x in a..b, f n x) (∫ x in a..b, ∑' n, f n x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => M n)
    · exact fun n => (intervalIntegrable_iff.mp (hf n)).aestronglyMeasurable
    · intro n
      exact Filter.Eventually.of_forall (fun t ht => hb n t (uIoc_subset_uIcc ht))
    · exact Filter.Eventually.of_forall (fun _ _ => hM)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall (fun t ht =>
        (hM.of_norm_bounded (fun n => hb n t (uIoc_subset_uIcc ht))).hasSum)
  exact hm.tsum_eq.symm


-- ANA1-T-10.4 [partial_candidate / supplement]
-- Derivative step under the locally summable derivative majorant.
-- To cover 10.4, derive these bounds from the exact radius and iterate.
set_option maxHeartbeats 32000000 in
theorem t10_4_derivative_step (a : ℕ → ℂ) (r : ℝ) (hr : 0 < r)
    (M : ℕ → ℝ) (hM : Summable M)
    (hbound : ∀ (n : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) r →
      ‖(n : ℂ)*a n*z^(n-1)‖ ≤ M n)
    (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :
    HasDerivAt (fun w : ℂ => ∑' n, a n*w^n)
      (∑' n : ℕ, (n : ℂ)*a n*z^(n-1)) z := by
  have hd (n : ℕ) (w : ℂ) : HasDerivAt (fun u : ℂ => a n*u^n)
      ((n : ℂ)*a n*w^(n-1)) w := by
    convert (hasDerivAt_pow n w).const_mul (a n) using 1 <;> ring
  have hs : Summable (fun n : ℕ => a n * (0 : ℂ)^n) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have h : n ≠ 0 := by simpa using hn
    simp [zero_pow h]
  have hzero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa only [Metric.mem_ball,dist_self] using hr
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (w : ℂ) => a n*w^n)
    (g' := fun (n : ℕ) (w : ℂ) => (n : ℂ)*a n*w^(n-1))
    hM Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (fun n w _ => hd n w) hbound hzero hs hz


-- ANA1-P-14.6 [partial_candidate / supplement]
-- Nonnegative normalized kernel implies the claimed pointwise contraction.
-- The actual Fejér kernel positivity and normalization remain to be proved.
-- This is an auxiliary inequality, not the target with its assumptions changed.
theorem p14_6_integral_bound (f : ℝ → ℂ) (K : ℝ → ℝ)
    (a b M : ℝ) (hab : a ≤ b) (hM : 0 ≤ M)
    (hK : ∀ x ∈ Icc a b, 0 ≤ K x)
    (hf : ∀ x ∈ Icc a b, ‖f x‖ ≤ M)
    (hKi : IntervalIntegrable K volume a b)
    (hfi : IntervalIntegrable (fun x => K x • f x) volume a b) :
    ‖∫ x in a..b, K x • f x‖ ≤ M * ∫ x in a..b, K x := by
  apply (intervalIntegral.norm_integral_le_integral_norm (f := fun x => K x • f x) hab).trans
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab hfi.norm (hKi.const_mul M)
  intro x hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hK x hx)]
  calc
    K x * ‖f x‖ ≤ K x*M := mul_le_mul_of_nonneg_left (hf x hx) (hK x hx)
    _ = M*K x := mul_comm _ _


-- ANA1-C-15.6 [partial_candidate / supplement]
-- Parseval in the L² representation yields the ℓ² membership of the
-- Fourier coefficient sequence. Norm/linearity for the bundled continuous
-- periodic space still need the Riemann/interval bridge.
theorem c15_6_sq_summable {T : ℝ} [Fact (0 < T)]
    (f : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle T inferInstance)) :
    Summable (fun n : ℤ => ‖AddCircle.fourierCoeff f n‖^2) :=
  (AddCircle.hasSum_sq_fourierCoeff f).summable


-- ANA1-T-2.4 [full_candidate / supplement]
theorem t2_4_iff {X : Type*} [NormedAddCommGroup X] :
    CompleteSpace X ↔ ∀ a : ℕ → X, AbsConverges a → SeriesConverges a := by
  constructor
  · intro h
    letI := h
    exact t2_4_forward
  · intro h
    apply NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
    intro u hu
    exact h u hu


-- ANA1-P-2.7 [full_candidate / supplement]
-- Deleting an arbitrary finite set of indices changes a convergent ordered sum
-- by precisely the sum of those terms. This does not assume completeness.
theorem p2_7_remove {X : Type*} [NormedAddCommGroup X]
    (a : ℕ → X) (F : Finset ℕ) (s : X) :
    Tendsto (PartialSums a) atTop (𝓝 s) ↔
    Tendsto (PartialSums (fun n => if n ∈ F then 0 else a n))
      atTop (𝓝 (s - ∑ i ∈ F, a i)) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      PartialSums (fun i => if i ∈ F then 0 else a i) n =
        PartialSums a n - ∑ i ∈ F, a i := by
    refine eventually_atTop.2 ⟨F.sup id + 1, ?_⟩
    intro n hn
    have hsub : F ⊆ Finset.range n := by
      intro i hi
      have hle : i ≤ F.sup id := Finset.le_sup (f := id) hi
      exact Finset.mem_range.mpr (by omega)
    have hadd : (∑ i ∈ Finset.range n, (if i ∈ F then 0 else a i) +
        ∑ i ∈ Finset.range n, (if i ∈ F then a i else 0)) = ∑ i ∈ Finset.range n, a i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i ∈ F <;> simp [h]
    have hF : (∑ i ∈ Finset.range n, if i ∈ F then a i else 0) = ∑ i ∈ F, a i := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [hF] at hadd
    unfold PartialSums
    exact eq_sub_of_add_eq hadd
  constructor
  · intro h
    exact (h.sub tendsto_const_nhds).congr' (Filter.EventuallyEq.symm heq)
  · intro h
    have h' := h.congr' heq
    have h'' := h'.add (tendsto_const_nhds (x := ∑ i ∈ F, a i))
    simpa using h''


-- ANA1-D-7.1 [full_candidate / supplement]
theorem d7_1_radius (a : ℕ → ℂ) :
    PowerRadius a =
      (limsup (fun n : ℕ => ((‖a n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop)⁻¹ := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hn (n : ℕ) : ‖p n‖₊ = ‖a n‖₊ := by
    apply Subtype.ext
    exact FormalMultilinearSeries.ofScalars_norm ℂ a n
  have h := p.radius_inv_eq_limsup
  simp_rw [hn] at h
  change p.radius = _
  rw [← h, inv_inv]


-- ANA1-T-7.2 [full_candidate / supplement]
-- Ordered partial sums are used for divergence, including nonabsolute convergence.
theorem t7_2_abs (a : ℕ → ℂ) (c z : ℂ)
    (h : (‖z-c‖₊ : ℝ≥0∞) < PowerRadius a) :
    Summable (fun n : ℕ => ‖a n*(z-c)^n‖) := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hs := p.summable_norm_mul_pow (r := ‖z-c‖₊) h
  simpa only [p, FormalMultilinearSeries.ofScalars_norm, coe_nnNorm, norm_mul, norm_pow] using hs

theorem power_radius_of_ordered_convergence (a : ℕ → ℂ) (c z : ℂ)
    (h : SeriesConverges (fun n => a n*(z-c)^n)) :
    (‖z-c‖₊ : ℝ≥0∞) ≤ PowerRadius a := by
  obtain ⟨S, hS⟩ := h
  have hnext := hS.comp (tendsto_add_atTop_nat 1)
  have hterms : Tendsto (fun n => a n*(z-c)^n) atTop (𝓝 0) := by
    simpa [Function.comp_def, PartialSums, Finset.sum_range_succ] using hnext.sub hS
  let p := FormalMultilinearSeries.ofScalars ℂ a
  apply p.le_radius_of_tendsto (r := ‖z-c‖₊)
  simpa only [p, FormalMultilinearSeries.ofScalars_norm, coe_nnNorm, norm_mul, norm_pow, norm_zero]
    using hterms.norm

theorem t7_2_diverges (a : ℕ → ℂ) (c z : ℂ)
    (h : PowerRadius a < (‖z-c‖₊ : ℝ≥0∞)) :
    ¬ SeriesConverges (fun n => a n*(z-c)^n) :=
  fun hc => (not_le_of_gt h) (power_radius_of_ordered_convergence a c z hc)

theorem t7_2_uniform (a : ℕ → ℂ) (c : ℂ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < PowerRadius a) :
    TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N, a n*(z-c)^n)
      (PowerSum a c) atTop (Metric.closedBall c r) := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hs : Summable (fun n : ℕ => ‖a n‖*(r : ℝ)^n) := by
    simpa only [p, FormalMultilinearSeries.ofScalars_norm] using p.summable_norm_mul_pow hr
  apply tendstoUniformlyOn_tsum_nat hs
  intro n z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)


-- ANA1-P-7.4 [full_candidate / supplement]
theorem p7_4_ordered (a : ℕ → ℂ) (c z : ℂ) (h : SeriesConverges (fun n => a n*(z-c)^n)) :
    (‖z-c‖₊ : ℝ≥0∞) ≤ PowerRadius a :=
  power_radius_of_ordered_convergence a c z h


-- ANA1-P-7.7 [full_candidate / supplement]
theorem p7_7_radius (a b : ℕ → ℂ) (C : ℝ) (hC : 0 < C)
    (h : ∀ᶠ n in atTop, ‖a n‖ ≤ C * ‖b n‖) :
    PowerRadius b ≤ PowerRadius a := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  let p := FormalMultilinearSeries.ofScalars ℂ a
  let q := FormalMultilinearSeries.ofScalars ℂ b
  have hq : Summable (fun n : ℕ => ‖b n‖ * (r : ℝ)^n) := by
    simpa only [q, FormalMultilinearSeries.ofScalars_norm] using q.summable_norm_mul_pow hr
  have hs : Summable (fun n : ℕ => C * (‖b n‖ * (r : ℝ)^n)) := hq.mul_left C
  have hp : Summable (fun n : ℕ => ‖a n‖ * (r : ℝ)^n) := by
    apply hs.of_norm_bounded_eventually_nat
    filter_upwards [h] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      ‖a n‖ * (r : ℝ)^n ≤ (C * ‖b n‖) * (r : ℝ)^n :=
        mul_le_mul_of_nonneg_right hn (by positivity)
      _ = C * (‖b n‖ * (r : ℝ)^n) := mul_assoc _ _ _
  apply p.le_radius_of_summable_norm
  simpa only [p, FormalMultilinearSeries.ofScalars_norm] using hp

theorem p7_7_equal (a b : ℕ → ℂ) (C D : ℝ) (hC : 0 < C) (hD : 0 < D)
    (h1 : ∀ᶠ n in atTop, ‖a n‖ ≤ C * ‖b n‖)
    (h2 : ∀ᶠ n in atTop, ‖b n‖ ≤ D * ‖a n‖) :
    PowerRadius a = PowerRadius b :=
  le_antisymm (p7_7_radius b a D hD h2) (p7_7_radius a b C hC h1)


-- ANA1-C-8.2 [full_candidate / supplement]
theorem c8_2_radius (a b : ℕ → ℂ) (z : ℂ)
    (ha : (‖z‖₊ : ℝ≥0∞) < PowerRadius a)
    (hb : (‖z‖₊ : ℝ≥0∞) < PowerRadius b) :
    HasSum (fun n => CauchyProduct a b n * z^n)
      ((∑' n, a n*z^n) * (∑' n, b n*z^n)) := by
  have ha' : Summable (fun n => ‖a n*z^n‖) := by simpa using t7_2_abs a 0 z (by simpa using ha)
  have hb' : Summable (fun n => ‖b n*z^n‖) := by simpa using t7_2_abs b 0 z (by simpa using hb)
  simpa only [c8_2_coeff] using c8_2_product a b z ha' hb'


-- ANA1-C-8.4 [partial_candidate / supplement]
-- Scalar-field Taylor coefficient recovery: valid over both ℝ and ℂ.
-- For a complex-valued series restricted to the real line, the remaining
-- scalar-restriction argument must identify real iterated derivatives.
theorem c8_4_scalar {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜)
    (hr : 0 < (FormalMultilinearSeries.ofScalars 𝕜 a).radius) (k : ℕ) :
    a k = iteratedDeriv k (fun x : 𝕜 => ∑' n, a n*x^n) 0 / (k.factorial : 𝕜) := by
  let p := FormalMultilinearSeries.ofScalars 𝕜 a
  have hp : HasFPowerSeriesAt (fun x : 𝕜 => ∑' n, a n*x^n) p 0 := by
    have he : p.sum = (fun x : 𝕜 => ∑' n, a n*x^n) := by
      change FormalMultilinearSeries.ofScalarsSum (E := 𝕜) a = _
      rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum]
      simp only [smul_eq_mul]
    rw [← he]
    exact (p.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt
  have ht := hp.analyticAt.hasFPowerSeriesAt
  have heq := hp.eq_formalMultilinearSeries ht
  have hc := congrArg (fun q : FormalMultilinearSeries 𝕜 𝕜 𝕜 => q.coeff k) heq
  simpa [p, FormalMultilinearSeries.coeff_ofScalars] using hc

theorem c8_4_unique {𝕜 : Type*} [RCLike 𝕜] (a b : ℕ → 𝕜)
    (ha : 0 < (FormalMultilinearSeries.ofScalars 𝕜 a).radius)
    (hb : 0 < (FormalMultilinearSeries.ofScalars 𝕜 b).radius)
    (h : ∀ᶠ x : 𝕜 in 𝓝 0, (∑' n, a n*x^n) = (∑' n, b n*x^n)) : a = b := by
  let p := FormalMultilinearSeries.ofScalars 𝕜 a
  let q := FormalMultilinearSeries.ofScalars 𝕜 b
  have hp : HasFPowerSeriesAt (fun x : 𝕜 => ∑' n, a n*x^n) p 0 := by
    have he : p.sum = (fun x : 𝕜 => ∑' n, a n*x^n) := by
      change FormalMultilinearSeries.ofScalarsSum (E := 𝕜) a = _
      rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum]
      simp only [smul_eq_mul]
    rw [← he]
    exact (p.hasFPowerSeriesOnBall ha).hasFPowerSeriesAt
  have hq : HasFPowerSeriesAt (fun x : 𝕜 => ∑' n, b n*x^n) q 0 := by
    have he : q.sum = (fun x : 𝕜 => ∑' n, b n*x^n) := by
      change FormalMultilinearSeries.ofScalarsSum (E := 𝕜) b = _
      rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum]
      simp only [smul_eq_mul]
    rw [← he]
    exact (q.hasFPowerSeriesOnBall hb).hasFPowerSeriesAt
  exact (FormalMultilinearSeries.ofScalars_series_eq_iff 𝕜 a b).1
    (hp.eq_formalMultilinearSeries_of_eventually hq h)


-- ANA1-T-8.3 [partial_candidate / supplement]
-- Real scalar coefficients: smoothness follows from analyticity on the radius ball.
-- Explicit higher derivative series, equality of radii and restriction of complex
-- coefficients to the real line are separate obligations.
theorem t8_3_smooth_real (a : ℕ → ℝ)
    (hr : 0 < (FormalMultilinearSeries.ofScalars ℝ a).radius)
    (x : ℝ) (hx : (‖x‖₊ : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℝ a).radius) :
    ContDiffAt ℝ ⊤ (fun y : ℝ => ∑' n, a n*y^n) x := by
  let p := FormalMultilinearSeries.ofScalars ℝ a
  have h := (p.hasFPowerSeriesOnBall hr).analyticAt_of_mem (y := x) (by simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, p] using hx)
  have ha : AnalyticAt ℝ (fun y : ℝ => ∑' n, a n*y^n) x := by
    have he : p.sum = (fun y : ℝ => ∑' n, a n*y^n) := by
      change FormalMultilinearSeries.ofScalarsSum (E := ℝ) a = _
      rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum]
      simp only [smul_eq_mul]
    rw [← he]
    exact h
  exact ha.contDiffAt


-- ANA1-T-10.4 [partial_candidate / supplement]
theorem t10_4_analytic (a : ℕ → ℂ) (z : ℂ)
    (hz : (‖z‖₊ : ℝ≥0∞) < PowerRadius a) :
    AnalyticAt ℂ (PowerSum a 0) z := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hpos : 0 < p.radius := lt_of_le_of_lt (show 0 ≤ (‖z‖₊ : ℝ≥0∞) from bot_le) hz
  have h := (p.hasFPowerSeriesOnBall hpos).analyticAt_of_mem (y := z) (by simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, p, PowerRadius] using hz)
  have he : p.sum = PowerSum a 0 := by
    change FormalMultilinearSeries.ofScalarsSum (E := ℂ) a = _
    rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum]
    funext y
    change (∑' n : ℕ, a n • y^n) = ∑' n : ℕ, a n*(y-0)^n
    simp only [sub_zero, smul_eq_mul]
  rw [← he]
  exact h

theorem t10_4_holomorphic (a : ℕ → ℂ) (z : ℂ)
    (hz : (‖z‖₊ : ℝ≥0∞) < PowerRadius a) :
    DifferentiableAt ℂ (PowerSum a 0) z :=
  (t10_4_analytic a z hz).differentiableAt


-- ANA1-T-11.5 [full_candidate / supplement]
-- The inverse is an actual bounded linear endomorphism (the sum in the
-- Banach algebra), with both inverse identities and the quantitative bound.
theorem t11_5_inverse {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (A : X →L[𝕜] X) (h : ‖A‖ < 1) :
    ∃ B : X →L[𝕜] X,
      B = (∑' n : ℕ, A^n) ∧ B * (1-A) = 1 ∧ (1-A)*B = 1 ∧
        ‖B‖ ≤ 1 / (1-‖A‖) := by
  refine ⟨∑' n : ℕ, A^n, rfl, geom_series_mul_neg A h, mul_neg_geom_series A h, ?_⟩
  have hs : Summable (fun n : ℕ => ‖A‖^n) :=
    summable_geometric_of_abs_lt_one (by simpa [abs_of_nonneg (norm_nonneg A)] using h)
  have hb (n : ℕ) : ‖A^n‖ ≤ ‖A‖^n := by
    cases n with
    | zero =>
      rw [pow_zero, pow_zero]
      change ‖ContinuousLinearMap.id 𝕜 X‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    | succ n => exact norm_pow_le' A (Nat.succ_pos n)
  have hsn : Summable (fun n : ℕ => ‖A^n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb hs
  calc
    ‖∑' n : ℕ, A^n‖ ≤ ∑' n : ℕ, ‖A^n‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, ‖A‖^n := hsn.tsum_le_tsum hb hs
    _ = 1 / (1-‖A‖) := by
      rw [tsum_geometric_of_abs_lt_one (by simpa [abs_of_nonneg (norm_nonneg A)] using h), one_div]


-- ANA1-P-12.4 [partial_candidate / supplement]
-- Finite and infinite Bessel inequalities with summability of squared coefficients,
-- for any orthonormal family. This applies to the Haar-circle L² realization.
-- Minimum-error identities and the Riemann/interval identification remain.
theorem p12_4_bessel {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : J → H) (he : Orthonormal ℂ e) (x : H) (s : Finset J) :
    (∑ j ∈ s, ‖inner ℂ (e j) x‖^2) ≤ ‖x‖^2 ∧
    Summable (fun j => ‖inner ℂ (e j) x‖^2) ∧
    (∑' j, ‖inner ℂ (e j) x‖^2) ≤ ‖x‖^2 :=
  ⟨he.sum_inner_products_le x, he.inner_products_summable x, he.tsum_inner_products_le x⟩

theorem p12_4_finite_orthogonality {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : J → H) (he : Orthonormal ℂ e) (x : H) (s : Finset J) {j : J} (hj : j ∈ s) :
    inner ℂ (e j) (x - ∑ k ∈ s, inner ℂ (e k) x • e k) = 0 := by
  rw [inner_sub_right, he.inner_right_sum _ hj, sub_self]


-- ANA1-P-14.2 [partial_candidate / supplement]
-- Nonnegative square representation and localization bound in the square
-- representation. Equality to the Cesàro average of Dirichlet kernels and
-- normalization of the integral have not yet been established.
def FejerSquare (N : ℕ) (t : ℝ) : ℝ :=
  ‖∑ j ∈ Finset.range (N+1), Complex.exp ((j : ℂ)*t*Complex.I)‖^2 / (N+1 : ℝ)

theorem p14_2_square_nonneg (N : ℕ) (t : ℝ) : 0 ≤ FejerSquare N t := by
  unfold FejerSquare
  positivity

theorem p14_2_square_zero (N : ℕ) : FejerSquare N 0 = (N+1 : ℝ) := by
  have hn : (N+1 : ℝ) ≠ 0 := by positivity
  unfold FejerSquare
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  have hnorm : ‖(N : ℂ) + 1‖ = (N : ℝ) + 1 := by
    simpa only [Nat.cast_succ] using (Complex.norm_natCast (N+1))
  rw [hnorm]
  field_simp


-- ANA1-T-5.1: Darboux realization, corresponding to CAL2-D-1.1 and D-1.3.
-- Partitions are strictly increasing up to their last index. For a=b the
-- single-point partition has no intervals, giving integral zero.
structure DPartition (a b : ℝ) where
  n : ℕ
  point : ℕ → ℝ
  mono : Monotone point
  first : point 0 = a
  last : point n = b
  strict_step : ∀ i < n, point i < point (i+1)

def DBounded (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc a b, |f x| ≤ M

def DPartWidth {a b : ℝ} (P : DPartition a b) (i : ℕ) : ℝ :=
  P.point (i+1) - P.point i

theorem dpart_width_nonneg {a b : ℝ} (P : DPartition a b) (i : ℕ) :
    0 ≤ DPartWidth P i := sub_nonneg.mpr (P.mono (by omega))

theorem dpart_nonempty {a b : ℝ} (hab : a ≤ b) : Nonempty (DPartition a b) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst b
    exact ⟨⟨0, fun _ => a, fun _ _ _ => le_rfl, rfl, rfl,
      fun i hi => False.elim (Nat.not_lt_zero i hi)⟩⟩
  · refine ⟨⟨1, fun i => if i=0 then a else b, ?_, by simp, by simp, ?_⟩⟩
    · intro i j hij
      by_cases hi : i=0
      · by_cases hj : j=0 <;> simp [hi, hj, hab]
      · have hj : j ≠ 0 := by omega
        simp [hi, hj]
    · intro i hi
      have hi0 : i=0 := by omega
      simp [hi0, h]

theorem dpart_sum_width {a b : ℝ} (P : DPartition a b) :
    (∑ i ∈ Finset.range P.n, DPartWidth P i) = b-a := by
  have ht (m : ℕ) :
      (∑ i ∈ Finset.range m, DPartWidth P i) = P.point m-P.point 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, DPartWidth]
      ring
  rw [ht, P.first, P.last]

theorem dpart_interval_subset {a b : ℝ} (P : DPartition a b)
    {i : ℕ} (hi : i < P.n) :
    Icc (P.point i) (P.point (i+1)) ⊆ Icc a b := by
  intro x hx
  constructor
  · rw [← P.first]
    exact (P.mono (Nat.zero_le i)).trans hx.1
  · rw [← P.last]
    exact hx.2.trans (P.mono (by omega))

def DLocal (upper : Bool) (f : ℝ → ℝ) (l u : ℝ) : ℝ :=
  if upper then sSup (f '' Icc l u) else sInf (f '' Icc l u)

def DSum {a b : ℝ} (upper : Bool) (f : ℝ → ℝ) (P : DPartition a b) : ℝ :=
  ∑ i ∈ Finset.range P.n, DLocal upper f (P.point i) (P.point (i+1)) * DPartWidth P i

-- Upper integral = infimum of upper sums; lower integral = supremum of lower sums.
def DIntegral (a b : ℝ) (upper : Bool) (f : ℝ → ℝ) : ℝ :=
  if upper then sInf (Set.range (DSum (a := a) (b := b) true f))
  else sSup (Set.range (DSum (a := a) (b := b) false f))

def DIntegrable (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  DBounded a b f ∧ DIntegral a b false f = DIntegral a b true f

theorem dlocal_image_bounded (f : ℝ → ℝ) (l u M : ℝ)
    (h : ∀ x ∈ Icc l u, |f x| ≤ M) :
    BddBelow (f '' Icc l u) ∧ BddAbove (f '' Icc l u) := by
  constructor
  · refine ⟨-M, ?_⟩
    rintro y ⟨x,hx,rfl⟩
    exact (abs_le.mp (h x hx)).1
  · refine ⟨M, ?_⟩
    rintro y ⟨x,hx,rfl⟩
    exact (abs_le.mp (h x hx)).2

theorem dlocal_bound (upper : Bool) (f : ℝ → ℝ) (l u M : ℝ)
    (hlu : l ≤ u) (h : ∀ x ∈ Icc l u, |f x| ≤ M) :
    |DLocal upper f l u| ≤ M := by
  have hn : (f '' Icc l u).Nonempty := ⟨f l, ⟨l, ⟨le_rfl,hlu⟩,rfl⟩⟩
  obtain ⟨hb,ha⟩ := dlocal_image_bounded f l u M h
  have hpoint : f l ∈ f '' Icc l u := ⟨l,⟨le_rfl,hlu⟩,rfl⟩
  have hfl := abs_le.mp (h l ⟨le_rfl,hlu⟩)
  cases upper
  · simp only [DLocal, Bool.false_eq_true, if_false]
    apply abs_le.mpr
    exact ⟨le_csInf hn (by rintro y ⟨x,hx,rfl⟩; exact (abs_le.mp (h x hx)).1),
      (csInf_le hb hpoint).trans hfl.2⟩
  · simp only [DLocal, if_true]
    apply abs_le.mpr
    exact ⟨hfl.1.trans (le_csSup ha hpoint),
      csSup_le hn (by rintro y ⟨x,hx,rfl⟩; exact (abs_le.mp (h x hx)).2)⟩

theorem dlocal_le_add (upper : Bool) (f g : ℝ → ℝ) (l u e M N : ℝ)
    (hlu : l ≤ u)
    (hf : ∀ x ∈ Icc l u, |f x| ≤ M)
    (hg : ∀ x ∈ Icc l u, |g x| ≤ N)
    (h : ∀ x ∈ Icc l u, f x ≤ g x + e) :
    DLocal upper f l u ≤ DLocal upper g l u + e := by
  have hnf : (f '' Icc l u).Nonempty := ⟨f l, ⟨l, ⟨le_rfl,hlu⟩,rfl⟩⟩
  have hng : (g '' Icc l u).Nonempty := ⟨g l, ⟨l, ⟨le_rfl,hlu⟩,rfl⟩⟩
  obtain ⟨hfb,hfa⟩ := dlocal_image_bounded f l u M hf
  obtain ⟨hgb,hga⟩ := dlocal_image_bounded g l u N hg
  cases upper
  · simp only [DLocal, Bool.false_eq_true, if_false]
    have hh : sInf (f '' Icc l u)-e ≤ sInf (g '' Icc l u) := by
      apply le_csInf hng
      rintro y ⟨x,hx,rfl⟩
      have hf' := csInf_le hfb (show f x ∈ f '' Icc l u from ⟨x,hx,rfl⟩)
      linarith [h x hx]
    linarith
  · simp only [DLocal, if_true]
    apply csSup_le hnf
    rintro y ⟨x,hx,rfl⟩
    exact (h x hx).trans (add_le_add_left
      (le_csSup hga (show g x ∈ g '' Icc l u from ⟨x,hx,rfl⟩)) e)

theorem dsum_bound {a b : ℝ} (upper : Bool) (f : ℝ → ℝ) (P : DPartition a b)
    (M : ℝ) (hf : ∀ x ∈ Icc a b, |f x| ≤ M) :
    |DSum upper f P| ≤ M*(b-a) := by
  have hb (i : ℕ) (hi : i ∈ Finset.range P.n) :
      |DLocal upper f (P.point i) (P.point (i+1)) * DPartWidth P i| ≤ M * DPartWidth P i := by
    rw [abs_mul, abs_of_nonneg (dpart_width_nonneg P i)]
    exact mul_le_mul_of_nonneg_right
      (dlocal_bound upper f _ _ M (P.mono (by omega))
        (fun x hx => hf x (dpart_interval_subset P (Finset.mem_range.mp hi) hx)))
      (dpart_width_nonneg P i)
  calc
    |DSum upper f P| ≤ ∑ i ∈ Finset.range P.n,
        |DLocal upper f (P.point i) (P.point (i+1)) * DPartWidth P i| := by
      simpa only [DSum, Real.norm_eq_abs] using
        (norm_sum_le (Finset.range P.n)
          (fun i => DLocal upper f (P.point i) (P.point (i+1)) * DPartWidth P i))
    _ ≤ ∑ i ∈ Finset.range P.n, M * DPartWidth P i := Finset.sum_le_sum hb
    _ = M*(b-a) := by rw [← Finset.mul_sum, dpart_sum_width]

theorem dsum_le_add {a b : ℝ} (upper : Bool) (f g : ℝ → ℝ)
    (P : DPartition a b) (e M N : ℝ)
    (hf : ∀ x ∈ Icc a b, |f x| ≤ M)
    (hg : ∀ x ∈ Icc a b, |g x| ≤ N)
    (h : ∀ x ∈ Icc a b, f x ≤ g x + e) :
    DSum upper f P ≤ DSum upper g P + e*(b-a) := by
  calc
    DSum upper f P ≤ ∑ i ∈ Finset.range P.n,
        (DLocal upper g (P.point i) (P.point (i+1)) + e) * DPartWidth P i := by
      unfold DSum
      apply Finset.sum_le_sum
      intro i hi
      have hs := dpart_interval_subset P (Finset.mem_range.mp hi)
      exact mul_le_mul_of_nonneg_right
        (dlocal_le_add upper f g _ _ e M N (P.mono (by omega))
          (fun x hx => hf x (hs hx)) (fun x hx => hg x (hs hx)) (fun x hx => h x (hs hx)))
        (dpart_width_nonneg P i)
    _ = DSum upper g P + e*(b-a) := by
      simp only [add_mul, Finset.sum_add_distrib, DSum]
      rw [← Finset.mul_sum, dpart_sum_width]

theorem dintegral_range_bounded {a b : ℝ} (upper : Bool) (f : ℝ → ℝ)
    (hf : DBounded a b f) :
    BddBelow (Set.range (DSum (a:=a) (b:=b) upper f)) ∧
    BddAbove (Set.range (DSum (a:=a) (b:=b) upper f)) := by
  obtain ⟨M, hM, h⟩ := hf
  constructor
  · refine ⟨-(M*(b-a)), ?_⟩
    rintro y ⟨P,rfl⟩
    exact (abs_le.mp (dsum_bound upper f P M h)).1
  · refine ⟨M*(b-a), ?_⟩
    rintro y ⟨P,rfl⟩
    exact (abs_le.mp (dsum_bound upper f P M h)).2

theorem dintegral_le_add (a b : ℝ) (hab : a ≤ b)
    (upper : Bool) (f g : ℝ → ℝ) (e : ℝ)
    (hf : DBounded a b f) (hg : DBounded a b g)
    (h : ∀ x ∈ Icc a b, f x ≤ g x + e) :
    DIntegral a b upper f ≤ DIntegral a b upper g + e*(b-a) := by
  haveI : Nonempty (DPartition a b) := dpart_nonempty hab
  obtain ⟨M, hM, hfM⟩ := hf
  obtain ⟨N, hN, hgN⟩ := hg
  have hcmp (P : DPartition a b) :=
    dsum_le_add upper f g P e M N hfM hgN h
  obtain ⟨hfb,hfa⟩ := dintegral_range_bounded upper f ⟨M,hM,hfM⟩
  obtain ⟨hgb,hga⟩ := dintegral_range_bounded upper g ⟨N,hN,hgN⟩
  cases upper
  · simp only [DIntegral, Bool.false_eq_true, if_false]
    apply csSup_le (Set.range_nonempty _)
    rintro y ⟨P,rfl⟩
    exact (hcmp P).trans
      (add_le_add_left (le_csSup hga ⟨P,rfl⟩) _)
  · simp only [DIntegral, if_true]
    have hh : sInf (Set.range (DSum (a:=a) (b:=b) true f)) - e*(b-a) ≤
        sInf (Set.range (DSum (a:=a) (b:=b) true g)) := by
      apply le_csInf (Set.range_nonempty _)
      rintro y ⟨P,rfl⟩
      have hh' := csInf_le hfb (show DSum true f P ∈ Set.range (DSum (a:=a) (b:=b) true f) from ⟨P,rfl⟩)
      linarith [hcmp P]
    linarith

theorem dintegral_uniform_bound (a b : ℝ) (hab : a ≤ b) (upper : Bool)
    (f g : ℝ → ℝ) (e : ℝ) (hf : DBounded a b f) (hg : DBounded a b g)
    (h : ∀ x ∈ Icc a b, |f x - g x| ≤ e) :
    |DIntegral a b upper f - DIntegral a b upper g| ≤ e*(b-a) := by
  have h1 := dintegral_le_add a b hab upper f g e hf hg
    (fun x hx => by have hh := abs_le.mp (h x hx); linarith)
  have h2 := dintegral_le_add a b hab upper g f e hg hf
    (fun x hx => by have hh := abs_le.mp (h x hx); linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- The actual uniform-limit theorem for real Darboux integration.
-- Does not assume measurability or use a Lebesgue integral.
theorem t5_1_darboux (a b : ℝ) (hab : a ≤ b) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ n, DIntegrable a b (f n))
    (hu : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc a b, |f n x-g x| < e) :
    DIntegrable a b g ∧
    Tendsto (fun n => DIntegral a b false (f n)) atTop (𝓝 (DIntegral a b false g)) := by
  obtain ⟨N, hN⟩ := hu 1 zero_lt_one
  obtain ⟨M, hM, hMf⟩ := (hf N).1
  have hg : DBounded a b g := by
    refine ⟨M+1, by linarith, ?_⟩
    intro x hx
    have h1 := abs_le.mp (hN N le_rfl x hx).le
    have h2 := abs_le.mp (hMf x hx)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ht (upper : Bool) :
      Tendsto (fun n => DIntegral a b upper (f n)) atTop (𝓝 (DIntegral a b upper g)) := by
    rw [Metric.tendsto_nhds]
    intro e he
    let d := e/(b-a+1)
    have hp : 0 < b-a+1 := by linarith
    have hd : 0 < d := div_pos he hp
    obtain ⟨K,hK⟩ := hu d hd
    refine eventually_atTop.2 ⟨K, ?_⟩
    intro n hn
    have hbound := dintegral_uniform_bound a b hab upper (f n) g d (hf n).1 hg
      (fun x hx => (hK n hn x hx).le)
    have heq : d*(b-a+1) = e := by
      dsimp [d]
      field_simp
    rw [dist_eq_norm, Real.norm_eq_abs]
    linarith
  have ht' : Tendsto (fun n => DIntegral a b false (f n)) atTop (𝓝 (DIntegral a b true g)) :=
    (ht true).congr (fun n => (hf n).2.symm)
  exact ⟨⟨hg, tendsto_nhds_unique (ht false) ht'⟩, ht false⟩


-- ANA1-P-6.4 [full_candidate / supplement]
section AbelSummation
variable {X : Type*} [NormedAddCommGroup X]

theorem partial_sums_shift (a : ℕ → X) (m k : ℕ) :
    PartialSums a (m+k) = PartialSums a m + PartialSums (fun j => a (m+j)) k := by
  induction k with
  | zero => simp [PartialSums]
  | succ k ih =>
    rw [Nat.add_succ, show PartialSums a (m+k+1) = PartialSums a (m+k) + a (m+k) by
      exact Finset.sum_range_succ _ _]
    rw [show PartialSums (fun j => a (m+j)) (k+1) =
      PartialSums (fun j => a (m+j)) k + a (m+k) by
      exact Finset.sum_range_succ _ _]
    rw [ih, add_assoc]

theorem partial_sums_term_zero {u : X} (a : ℕ → X)
    (h : Tendsto (PartialSums a) atTop (𝓝 u)) :
    Tendsto a atTop (𝓝 0) := by
  have hnext := h.comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def, PartialSums, Finset.sum_range_succ] using hnext.sub h

end AbelSummation

-- A finite summation by parts with N terms. The term involving b N is
-- convenient for telescoping the estimate. No infinite series is involved.
theorem abel_range (a b : ℕ → ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range N, a k * b k) =
      PartialSums a N * b N +
        ∑ k ∈ Finset.range N, PartialSums a (k+1) * (b k - b (k+1)) := by
  induction N with
  | zero => simp [PartialSums]
  | succ n ih =>
    have hA : PartialSums a (n+1) = PartialSums a n + a n :=
      Finset.sum_range_succ _ _
    calc
      (∑ k ∈ Finset.range (n+1), a k*b k) =
        (∑ k ∈ Finset.range n, a k*b k) + a n*b n := Finset.sum_range_succ _ _
      _ = PartialSums a n*b n +
            (∑ k ∈ Finset.range n, PartialSums a (k+1)*(b k-b (k+1))) + a n*b n := by rw [ih]
      _ = PartialSums a (n+1)*b (n+1) +
            ((∑ k ∈ Finset.range n, PartialSums a (k+1)*(b k-b (k+1))) +
              PartialSums a (n+1)*(b n-b (n+1))) := by rw [hA]; ring
      _ = PartialSums a (n+1)*b (n+1) +
            ∑ k ∈ Finset.range (n+1), PartialSums a (k+1)*(b k-b (k+1)) := by
        rw [Finset.sum_range_succ]

-- The printed interval m,...,m+N, represented by its shifted indices.
theorem p6_4_shift (a b : ℕ → ℂ) (m N : ℕ) :
    (∑ k ∈ Finset.range (N+1), a (m+k)*b (m+k)) =
      PartialSums (fun j => a (m+j)) (N+1)*b (m+N) +
      ∑ k ∈ Finset.range N,
        PartialSums (fun j => a (m+j)) (k+1)*(b (m+k)-b (m+(k+1))) := by
  have h := abel_range (fun j => a (m+j)) (fun j => b (m+j)) (N+1)
  rw [Finset.sum_range_succ (f := fun k => PartialSums (fun j => a (m+j)) (k+1) *
    (b (m+k)-b (m+(k+1))))] at h
  rw [h]
  ring

theorem abel_range_norm_bound (a : ℕ → ℂ) (b : ℕ → ℝ) (B : ℝ) (N : ℕ)
    (ha : ∀ k, ‖PartialSums a k‖ ≤ B)
    (hb : ∀ k, 0 ≤ b k) (hm : Antitone b) :
    ‖∑ k ∈ Finset.range N, a k * (b k : ℂ)‖ ≤ B*b 0 := by
  have hc (k : ℕ) : 0 ≤ b k - b (k+1) := sub_nonneg.mpr (hm (by omega))
  have htel (n : ℕ) : (∑ k ∈ Finset.range n, (b k-b (k+1))) = b 0 - b n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [abel_range a (fun k => (b k : ℂ)) N]
  calc
    _ ≤ ‖PartialSums a N * (b N : ℂ)‖ +
          ‖∑ k ∈ Finset.range N, PartialSums a (k+1)*((b k : ℂ)-(b (k+1) : ℂ))‖ :=
      norm_add_le _ _
    _ ≤ B*b N + ∑ k ∈ Finset.range N, B*(b k-b (k+1)) := by
      apply add_le_add
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb N)]
        exact mul_le_mul_of_nonneg_right (ha N) (hb N)
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro k hk
        rw [← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc k)]
        exact mul_le_mul_of_nonneg_right (ha (k+1)) (hc k)
    _ = B*b 0 := by rw [← Finset.mul_sum, htel]; ring


-- ANA1-T-6.5 [full_candidate / supplement]
-- Uniform Dirichlet test, for the actual ordered finite partial sums.
-- No absolute convergence or unordered summability is assumed.
theorem t6_5_uniform {D : Type*} (a : ℕ → D → ℂ) (b : ℕ → D → ℝ) (C : ℝ)
    (ha : ∀ n x, ‖PartialSums (fun j => a j x) n‖ ≤ C)
    (hb : ∀ n x, 0 ≤ b n x)
    (hm : ∀ x, Antitone (fun n => b n x))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x, b n x < ε) :
    ∃ g : D → ℂ, Uniformly
      (fun n x => PartialSums (fun j => a j x * (b j x : ℂ)) n) g := by
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have htail (m n : ℕ) (x : D) (hnm : n ≤ m) :
      ‖PartialSums (fun j => a j x*(b j x : ℂ)) m -
        PartialSums (fun j => a j x*(b j x : ℂ)) n‖ ≤ 2*B*b n x := by
    have hshift (k : ℕ) : ‖PartialSums (fun j => a (n+j) x) k‖ ≤ 2*B := by
      have hEq := partial_sums_shift (fun j => a j x) n k
      have hEq' : PartialSums (fun j => a (n+j) x) k =
          PartialSums (fun j => a j x) (n+k) - PartialSums (fun j => a j x) n := by
        rw [hEq, add_sub_cancel_left]
      rw [hEq']
      calc
        _ ≤ ‖PartialSums (fun j => a j x) (n+k)‖ +
            ‖PartialSums (fun j => a j x) n‖ := norm_sub_le _ _
        _ ≤ 2*B := by
          have h1 := (ha (n+k) x).trans (le_max_left C 0)
          have h2 := (ha n x).trans (le_max_left C 0)
          linarith
    have hEst := abel_range_norm_bound (fun j => a (n+j) x) (fun j => b (n+j) x)
      (2*B) (m-n) hshift (fun k => hb (n+k) x)
      (fun i j hij => hm x (Nat.add_le_add_left hij n))
    have hEq := partial_sums_shift (fun j => a j x*(b j x : ℂ)) n (m-n)
    rw [Nat.add_sub_of_le hnm] at hEq
    rw [hEq, add_sub_cancel_left]
    simpa [PartialSums] using hEst
  apply (t4_2 _).2
  intro ε hε
  let d := ε/(2*B+1)
  have hpos : 0 < 2*B+1 := by linarith
  have hd : 0 < d := div_pos hε hpos
  obtain ⟨N, hN⟩ := hu d hd
  refine ⟨N, ?_⟩
  intro m hmN n hnN x
  have hlt (k : ℕ) (hk : N ≤ k) : 2*B*b k x < ε := by
    have hle : 2*B*b k x ≤ 2*B*d :=
      mul_le_mul_of_nonneg_left (hN k hk x).le (by linarith)
    have heq : d*(2*B+1) = ε := by dsimp [d]; field_simp
    nlinarith
  rcases le_total n m with h | h
  · exact (htail m n x h).trans_lt (hlt n hnN)
  · rw [norm_sub_rev]
    exact (htail n m x h).trans_lt (hlt m hmN)


-- ANA1-T-7.5 [full_candidate / supplement]
-- The series at t=1 may be only conditionally convergent. The limit below
-- is therefore defined by ordered partial sums rather than by an unconditional tsum.
theorem t7_5_uniform_segment (a : ℕ → ℂ) (S : ℂ)
    (ha : Tendsto (PartialSums a) atTop (𝓝 S)) :
    ∃ g : Set.Icc (0 : ℝ) 1 → ℂ,
      Uniformly (fun n (t : Set.Icc (0 : ℝ) 1) => PartialSums (fun j => a j*((t : ℝ) : ℂ)^j) n) g ∧
      g ⟨1, by simp⟩ = S := by
  have hC := ha.cauchySeq
  have hunif : ∃ g : Set.Icc (0 : ℝ) 1 → ℂ,
      Uniformly (fun n (t : Set.Icc (0 : ℝ) 1) => PartialSums (fun j => a j*((t : ℝ) : ℂ)^j) n) g := by
    apply (t4_2 _).2
    intro ε hε
    obtain ⟨N,hN⟩ := (Metric.cauchySeq_iff.mp hC) (ε/2) (by linarith)
    refine ⟨N, ?_⟩
    intro m hm n hn t
    have hTail (u v : ℕ) (hu : N ≤ u) (hv : N ≤ v) (huv : u ≤ v) :
        ‖PartialSums (fun j => a j*((t : ℝ) : ℂ)^j) v -
          PartialSums (fun j => a j*((t : ℝ) : ℂ)^j) u‖ ≤ ε/2 := by
      have hB (k : ℕ) : ‖PartialSums (fun j => a (u+j)) k‖ ≤ ε/2 := by
        have hEq := partial_sums_shift a u k
        have hEq' : PartialSums (fun j => a (u+j)) k =
            PartialSums a (u+k)-PartialSums a u := by rw [hEq, add_sub_cancel_left]
        rw [hEq']
        have hh := hN (u+k) (by omega) u hu
        simpa only [dist_eq_norm] using hh.le
      have ht0 : 0 ≤ (t : ℝ) := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      have hm' : Antitone (fun k : ℕ => (t : ℝ)^(u+k)) := by
        intro i j hij
        exact pow_le_pow_of_le_one ht0 ht1 (Nat.add_le_add_left hij u)
      have hEst := abel_range_norm_bound (fun j => a (u+j))
        (fun k => (t : ℝ)^(u+k)) (ε/2) (v-u) hB
        (fun k => pow_nonneg ht0 _) hm'
      have hEq := partial_sums_shift (fun j => a j*((t : ℝ) : ℂ)^j) u (v-u)
      rw [Nat.add_sub_of_le huv] at hEq
      rw [hEq, add_sub_cancel_left]
      have hEst' : ‖PartialSums (fun j => a (u+j)*((t : ℝ) : ℂ)^(u+j)) (v-u)‖
          ≤ (ε/2)*(t : ℝ)^u := by
        simpa [PartialSums, Complex.ofReal_pow] using hEst
      exact hEst'.trans (mul_le_of_le_one_right (by linarith) (pow_le_one₀ ht0 ht1))
    rcases le_total n m with h | h
    · exact (hTail n m hn hm h).trans_lt (by linarith)
    · rw [norm_sub_rev]
      exact (hTail m n hm hn h).trans_lt (by linarith)
  obtain ⟨g,hg⟩ := hunif
  refine ⟨g,hg, ?_⟩
  have ht : Tendsto (PartialSums a) atTop (𝓝 (g ⟨1, by simp⟩)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N,hN⟩ := hg ε hε
    refine eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    simpa [dist_eq_norm, PartialSums] using hN n hn ⟨1, by simp⟩
  exact tendsto_nhds_unique ht ha


-- ANA1-D-5.2 [full_candidate / supplement]
-- Complex Riemann integral defined componentwise by the Darboux integral.
-- No Lebesgue integrability hypotheses are inserted.
def CDIntegrable (a b : ℝ) (f : ℝ → ℂ) : Prop :=
  DIntegrable a b (fun x => (f x).re) ∧ DIntegrable a b (fun x => (f x).im)

def CDIntegral (a b : ℝ) (f : ℝ → ℂ) : ℂ :=
  (DIntegral a b false (fun x => (f x).re) : ℂ) +
    (DIntegral a b false (fun x => (f x).im) : ℂ)*Complex.I


-- ANA1-P-5.3 [partial_candidate / supplement]
-- Complex uniform-limit component, directly for the componentwise Riemann
-- integral. Integrability of the modulus and the sharp integral bound remain.
theorem p5_3_complex_uniform (a b : ℝ) (hab : a ≤ b) (f : ℕ → ℝ → ℂ) (g : ℝ → ℂ)
    (hf : ∀ n, CDIntegrable a b (f n))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc a b, ‖f n x-g x‖ < ε) :
    CDIntegrable a b g ∧ Tendsto (fun n => CDIntegral a b (f n)) atTop (𝓝 (CDIntegral a b g)) := by
  have hre : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc a b,
      |(f n x).re-(g x).re| < ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hu ε hε
    refine ⟨N, ?_⟩
    intro n hn x hx
    have h := Complex.abs_re_le_norm (f n x-g x)
    rw [Complex.sub_re] at h
    exact h.trans_lt (hN n hn x hx)
  have him : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc a b,
      |(f n x).im-(g x).im| < ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hu ε hε
    refine ⟨N, ?_⟩
    intro n hn x hx
    have h := Complex.abs_im_le_norm (f n x-g x)
    rw [Complex.sub_im] at h
    exact h.trans_lt (hN n hn x hx)
  obtain ⟨hr, hrt⟩ := t5_1_darboux a b hab (fun n x => (f n x).re)
    (fun x => (g x).re) (fun n => (hf n).1) hre
  obtain ⟨hi, hit⟩ := t5_1_darboux a b hab (fun n x => (f n x).im)
    (fun x => (g x).im) (fun n => (hf n).2) him
  refine ⟨⟨hr,hi⟩, ?_⟩
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hrt).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hit).mul tendsto_const_nhds)


-- ANA1-T-5.4 [full_candidate / supplement]
-- Mean-value inequality on a closed interval with derivatives only on its
-- interior. Extend the interior estimate twice using continuity on the closure.
theorem closed_interval_derivative_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b C : ℝ) (hab : a < b) (f f' : ℝ → E)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Ioo a b, ‖f' t‖ ≤ C)
    (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f y-f x‖ ≤ C*‖y-x‖ := by
  have hclosure : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  have h0 (u v : ℝ) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) :
      ‖f v-f u‖ ≤ C*‖v-u‖ :=
    (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt) hb hu hv
  have h1 (u : ℝ) (hu : u ∈ Ioo a b) (v : ℝ) (hv : v ∈ Icc a b) :
      ‖f v-f u‖ ≤ C*‖v-u‖ := by
    apply le_on_closure (s := Ioo a b) (fun t ht => h0 u t hu ht)
    · rw [hclosure]
      exact (hc.sub continuousOn_const).norm
    · exact (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousOn
    · simpa [hclosure] using hv
  apply le_on_closure (s := Ioo a b) (fun t ht => h1 t ht y hy)
  · rw [hclosure]
    exact (continuousOn_const.sub hc).norm
  · exact (continuous_const.mul (continuous_const.sub continuous_id).norm).continuousOn
  · simpa [hclosure] using hx

theorem t5_4_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b c : ℝ) (hab : a ≤ b) (hc : c ∈ Icc a b)
    (f d : ℕ → ℝ → E) (g : ℝ → E) (v : E)
    (hcont : ∀ n, ContinuousOn (f n) (Icc a b))
    (hd : ∀ n x, x ∈ Ioo a b → HasDerivAt (f n) (d n x) x)
    (hu : TendstoUniformlyOn d g atTop (Ioo a b))
    (hv : Tendsto (fun n => f n c) atTop (𝓝 v)) :
    ∃ F : ℝ → E, TendstoUniformlyOn f F atTop (Icc a b) ∧
      ∀ x ∈ Ioo a b, HasDerivAt F (g x) x := by
  classical
  by_cases he : a=b
  · subst b
    have hc' : c=a := le_antisymm hc.2 hc.1
    subst c
    refine ⟨fun _ => v, ?_, ?_⟩
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hv) ε hε] with n hn x hx
      have hx' : x=a := le_antisymm hx.2 hx.1
      simpa [hx', dist_comm] using hn
    · simp
  have hab' : a < b := lt_of_le_of_ne hab he
  have hC : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∀ x : Icc a b, ‖f m x-f n x‖ < ε := by
    intro ε hε
    let η := ε/(4*(b-a+1))
    have hη : 0 < η := div_pos hε (by linarith)
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hu) η hη)
    obtain ⟨M,hM⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hv) (ε/4) (by linarith))
    refine ⟨max N M, ?_⟩
    intro m hm n hn x
    have hdm (t : ℝ) (ht : t ∈ Ioo a b) : ‖d m t-d n t‖ ≤ 2*η := by
      have h1 := hN m ((le_max_left N M).trans hm) t ht
      have h2 := hN n ((le_max_left N M).trans hn) t ht
      have h3 := dist_triangle (d m t) (g t) (d n t)
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h3
      have hm' : ‖d m t-g t‖ < η := by simpa [dist_eq_norm, norm_sub_rev] using h1
      have hn' : ‖g t-d n t‖ < η := by simpa [dist_eq_norm, norm_sub_rev] using h2
      linarith
    have hmv := closed_interval_derivative_bound a b (2*η) hab'
      (fun t => f m t-f n t) (fun t => d m t-d n t)
      ((hcont m).sub (hcont n)) (fun t ht => (hd m t ht).sub (hd n t ht)) hdm c x hc x.property
    have hx : ‖(x : ℝ)-c‖ ≤ b-a := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [x.property.1,hc.2], by linarith [x.property.2,hc.1]⟩
    have hbase : ‖f m c-f n c‖ < ε/2 := by
      have hm' := hM m ((le_max_right N M).trans hm)
      have hn' := hM n ((le_max_right N M).trans hn)
      have htri := dist_triangle (f m c) v (f n c)
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
      rw [dist_eq_norm] at hm' hn'
      rw [norm_sub_rev v (f n c)] at htri
      linarith
    have hηeq : η*(4*(b-a+1))=ε := by dsimp [η]; field_simp
    have hbound := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*η by positivity)
    have htri := norm_add_le (f m x-f n x-(f m c-f n c)) (f m c-f n c)
    rw [sub_add_cancel] at htri
    nlinarith
  obtain ⟨G,hG⟩ := (t4_2 (fun n (x : Icc a b) => f n x)).2 hC
  let F (x : ℝ) : E := if h : x ∈ Icc a b then G ⟨x,h⟩ else 0
  have hF : TendstoUniformlyOn f F atTop (Icc a b) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hG ε hε
    refine eventually_atTop.mpr ⟨N, ?_⟩
    intro n hn x hx
    change dist (F x) (f n x) < ε
    rw [show F x = G ⟨x,hx⟩ from dif_pos hx]
    simpa only [dist_eq_norm,norm_sub_rev] using hN n hn ⟨x,hx⟩
  refine ⟨F,hF, ?_⟩
  intro x hx
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hu
    (Eventually.of_forall hd) (fun t ht => hF.tendsto_at (Ioo_subset_Icc_self ht)) hx


-- ANA1-P-5.6 [full_candidate / supplement]
-- Compact-subset convergence on an open interval. Use one larger closed
-- interval containing both the compact set and the base point.
theorem p5_6_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (I : Set ℝ) (ho : IsOpen I) (hconv : Convex ℝ I) (c : ℝ) (hc : c ∈ I)
    (f d : ℕ → ℝ → E) (g : ℝ → E) (v : E)
    (hd : ∀ n x, x ∈ I → HasDerivAt (f n) (d n x) x)
    (hu : ∀ K : Set ℝ, IsCompact K → K ⊆ I → TendstoUniformlyOn d g atTop K)
    (hv : Tendsto (fun n => f n c) atTop (𝓝 v)) :
    ∃ F : ℝ → E,
      (∀ K : Set ℝ, IsCompact K → K ⊆ I → TendstoUniformlyOn f F atTop K) ∧
      ∀ x ∈ I, HasDerivAt F (g x) x := by
  classical
  have hinterval (K : Set ℝ) (hK : IsCompact K) (hKI : K ⊆ I) :
      ∃ a b : ℝ, a ≤ b ∧ c ∈ Icc a b ∧ K ⊆ Icc a b ∧ Icc a b ⊆ I := by
    let S := insert c K
    have hs : IsCompact S := hK.insert c
    have hsn : S.Nonempty := ⟨c, by simp [S]⟩
    obtain ⟨a, ha, hamin⟩ := hs.exists_isMinOn hsn continuousOn_id
    obtain ⟨b, hb, hbmax⟩ := hs.exists_isMaxOn hsn continuousOn_id
    have hSI : S ⊆ I := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hc
      · exact hKI hx
    have hab : a ≤ b := hamin hb
    refine ⟨a,b,hab,⟨hamin (by simp [S]),hbmax (by simp [S])⟩,?_,?_⟩
    · intro x hx
      have hxs : x ∈ S := by simp [S,hx]
      exact ⟨hamin hxs,hbmax hxs⟩
    · exact hconv.ordConnected.out (hSI ha) (hSI hb)
  have hlocal (K : Set ℝ) (hK : IsCompact K) (hKI : K ⊆ I) :
      ∃ F : ℝ → E, TendstoUniformlyOn f F atTop K := by
    obtain ⟨a,b,hab,hcab,hsub,hi⟩ := hinterval K hK hKI
    obtain ⟨F,hF,_⟩ := t5_4_closed a b c hab hcab f d g v
      (fun n => fun x hx => (hd n x (hi hx)).continuousAt.continuousWithinAt)
      (fun n x hx => hd n x (hi (Ioo_subset_Icc_self hx)))
      ((hu _ isCompact_Icc hi).mono Ioo_subset_Icc_self) hv
    exact ⟨F,hF.mono hsub⟩
  have hp (x : I) : ∃ y : E, Tendsto (fun n => f n x) atTop (𝓝 y) := by
    obtain ⟨F,hF⟩ := hlocal {x.val} isCompact_singleton (by simpa using x.property)
    exact ⟨F x,hF.tendsto_at (by simp)⟩
  choose G hG using hp
  let F (x : ℝ) : E := if h : x ∈ I then G ⟨x,h⟩ else 0
  have hpoint (x : ℝ) (hx : x ∈ I) : Tendsto (fun n => f n x) atTop (𝓝 (F x)) := by
    simpa [F,hx] using hG ⟨x,hx⟩
  have hF (K : Set ℝ) (hK : IsCompact K) (hKI : K ⊆ I) :
      TendstoUniformlyOn f F atTop K := by
    obtain ⟨L,hL⟩ := hlocal K hK hKI
    have heq : Set.EqOn L F K := fun x hx =>
      tendsto_nhds_unique (hL.tendsto_at hx) (hpoint x (hKI hx))
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hL) ε hε] with n hn x hx
    simpa [← heq hx] using hn x hx
  refine ⟨F,hF,?_⟩
  intro x hx
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho x hx
  have hs : Metric.closedBall x (r/2) ⊆ I :=
    fun y hy => hball ((Metric.mem_ball).mpr
      ((Metric.mem_closedBall.mp hy).trans_lt (by linarith)))
  have hder := (hu _ (isCompact_closedBall x (r/2)) hs).mono
    (Metric.ball_subset_closedBall : Metric.ball x (r/2) ⊆ Metric.closedBall x (r/2))
  exact hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hder
    (Eventually.of_forall (fun n y hy => hd n y (hs (Metric.ball_subset_closedBall hy))))
    (fun y hy => hpoint y (hs (Metric.ball_subset_closedBall hy)))
    (Metric.mem_ball_self (by positivity))


-- ANA1-P-8.6 [full_candidate / supplement]
-- Taylor remainder with the same derivative bound, using the Lagrange
-- remainder on the segment joining 0 and x (including negative x).
theorem p8_6_taylor_error (f : ℝ → ℝ) (U : Set ℝ) (r M A x : ℝ)
    (ho : IsOpen U) (hU : Icc (-r) r ⊆ U) (hf : ContDiffOn ℝ ⊤ f U)
    (hM : 0 < M) (hA : 0 < A) (hx : x ∈ Icc (-r) r)
    (hb : ∀ n : ℕ, ∀ y ∈ Icc (-r) r,
      |iteratedDeriv n f y| ≤ M*A^n*(n.factorial : ℝ))
    (N : ℕ) :
    |f x - ∑ n ∈ Finset.range (N+1), iteratedDeriv n f 0 / (n.factorial : ℝ)*x^n|
      ≤ M*(A*|x|)^(N+1) := by
  have hr : 0 ≤ r := by linarith [hx.1,hx.2]
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith,hr⟩
  by_cases hzero : x=0
  · subst x
    rw [Finset.sum_eq_single 0]
    · simp
    · intro n hn hne
      simp [zero_pow hne]
    · intro h
      exact (h (by simp)).elim
  have hseg : uIcc 0 x ⊆ Icc (-r) r := by
    intro y hy
    rw [uIcc] at hy
    exact ⟨(le_min h0.1 hx.1).trans hy.1, hy.2.trans (max_le h0.2 hx.2)⟩
  have hfd : ContDiffOn ℝ (N+1 : ℕ) f (uIcc 0 x) :=
    (hf.of_le (by simp)).mono (hseg.trans hU)
  obtain ⟨y,hy,heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (x₀ := 0) (x := x) (n := N) (Ne.symm hzero) hfd
  have hT : taylorWithinEval f N (uIcc 0 x) 0 x =
      ∑ n ∈ Finset.range (N+1), iteratedDeriv n f 0 / (n.factorial : ℝ)*x^n := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro n hn
    have hdiff : ContDiffAt ℝ n f 0 :=
      (hf.contDiffAt (ho.mem_nhds (hU h0))).of_le (by simp)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hzero))
      hdiff (left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hT, sub_zero] at heq
  rw [heq, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (show 0 ≤ ((N+1).factorial : ℝ) by positivity)]
  have hy' : y ∈ Icc (-r) r := hseg (uIoo_subset_uIcc_self hy)
  have hfac : 0 < ((N+1).factorial : ℝ) := by positivity
  apply (div_le_iff₀ hfac).2
  calc
    |iteratedDeriv (N+1) f y| * |x|^(N+1) ≤
      (M*A^(N+1)*((N+1).factorial : ℝ))*|x|^(N+1) :=
        mul_le_mul_of_nonneg_right (hb (N+1) y hy') (by positivity)
    _ = M*(A*|x|)^(N+1)*((N+1).factorial : ℝ) := by rw [mul_pow]; ring

theorem p8_6_taylor (f : ℝ → ℝ) (U : Set ℝ) (r M A x : ℝ)
    (ho : IsOpen U) (hU : Icc (-r) r ⊆ U) (hf : ContDiffOn ℝ ⊤ f U)
    (hM : 0 < M) (hA : 0 < A) (hx : x ∈ Icc (-r) r)
    (hb : ∀ n : ℕ, ∀ y ∈ Icc (-r) r,
      |iteratedDeriv n f y| ≤ M*A^n*(n.factorial : ℝ))
    (hsmall : A*|x| < 1) :
    HasSum (fun n : ℕ => iteratedDeriv n f 0 / (n.factorial : ℝ)*x^n) (f x) := by
  let a (n : ℕ) := iteratedDeriv n f 0 / (n.factorial : ℝ)*x^n
  have hq : 0 ≤ A*|x| := by positivity
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith [hx.1,hx.2],by linarith [hx.1,hx.2]⟩
  have hterm (n : ℕ) : ‖a n‖ ≤ M*(A*|x|)^n := by
    have hfac : 0 < (n.factorial : ℝ) := by positivity
    have hn : |iteratedDeriv n f 0| / (n.factorial : ℝ) ≤ M*A^n :=
      (div_le_iff₀ hfac).2 (hb n 0 h0)
    simp only [a, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg hfac.le, mul_pow]
    calc
      _ ≤ M*A^n*|x|^n := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by ring
  have hs : Summable (fun n : ℕ => M*(A*|x|)^n) :=
    (summable_geometric_of_lt_one hq hsmall).mul_left M
  have ha : Summable a := hs.of_norm_bounded hterm
  have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N+1), a n) atTop (𝓝 (f x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hsmall).comp (tendsto_add_atTop_nat 1)
    have hsmall' : Tendsto (fun N : ℕ => M*(A*|x|)^(N+1)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_const_nhds (x := M)).mul hp
    filter_upwards [(tendsto_order.mp hsmall').2 ε hε] with N hN
    rw [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm]
    exact (p8_6_taylor_error f U r M A x ho hU hf hM hA hx hb N).trans_lt hN
  have hts := ha.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have heq : (∑' n, a n) = f x := tendsto_nhds_unique hts hlim
  exact heq ▸ ha.hasSum


-- ANA1-P-8.8 [partial_candidate / supplement]
-- Analytic change of center, with the actual radius R-‖w‖.
-- Identification of each scalar coefficient with the printed binomial sum
-- and the Riemann termwise integral remain to be proved.
theorem p8_8_change_center (a : ℕ → ℂ) (w : ℂ)
    (hw : (‖w‖₊ : ℝ≥0∞) < PowerRadius a) :
    HasFPowerSeriesOnBall (PowerSum a 0)
      ((FormalMultilinearSeries.ofScalars ℂ a).changeOrigin w) w
      (PowerRadius a - ‖w‖₊) := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hp : 0 < p.radius := lt_of_le_of_lt (show 0 ≤ (‖w‖₊ : ℝ≥0∞) from bot_le) hw
  have h := (p.hasFPowerSeriesOnBall hp).changeOrigin hw
  have he : p.sum = PowerSum a 0 := by
    change FormalMultilinearSeries.ofScalarsSum (E := ℂ) a = _
    rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum]
    funext y
    change (∑' n : ℕ, a n • y^n) = ∑' n : ℕ, a n*(y-0)^n
    simp only [sub_zero, smul_eq_mul]
  rw [← he]
  simpa only [zero_add, p, PowerRadius] using h


theorem p8_8_change_center_sum (a : ℕ → ℂ) (w h : ℂ)
    (hw : (‖w‖₊ : ℝ≥0∞) < PowerRadius a)
    (hh : (‖h‖₊ : ℝ≥0∞) < PowerRadius a-‖w‖₊) :
    HasSum (fun n : ℕ => ((FormalMultilinearSeries.ofScalars ℂ a).changeOrigin w) n
      (fun _ => h)) (PowerSum a 0 (w+h)) := by
  exact (p8_8_change_center a w hw).hasSum (by simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hh)


-- ANA1-P-9.6 [full_candidate / supplement]
theorem p9_6_cartesian (x y : ℝ) :
    Complex.exp ((x : ℂ)+(y : ℂ)*Complex.I) =
      (Real.exp x : ℂ)*((Real.cos y : ℂ)+(Real.sin y : ℂ)*Complex.I) := by
  rw [Complex.exp_add_mul_I]
  simp only [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]


-- ANA1-P-4.6 [full_candidate / supplement]
theorem p4_6_compact_neighborhood {D X : Type*} [TopologicalSpace D] [NormedAddCommGroup X]
    (f : ℕ → D → X) (g : D → X) (hf : ∀ n, Continuous (f n))
    (h : LocallyUniformOnCompacts f g)
    (hK : ∀ x : D, ∃ K : Set D, IsCompact K ∧ K ∈ 𝓝 x) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨K,hkc,hkn⟩ := hK x
  have hc := (h K hkc).continuousOn (Frequently.of_forall (fun n => (hf n).continuousOn))
  exact hc.continuousAt hkn

theorem p4_6_open_euclidean {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup X] (U : Set E) (ho : IsOpen U)
    (f : ℕ → U → X) (g : U → X)
    (hf : ∀ n, Continuous (f n)) (h : LocallyUniformOnCompacts f g) :
    Continuous g := by
  apply p4_6_compact_neighborhood f g hf h
  intro x
  haveI : LocallyCompactSpace U := ho.locallyCompactSpace
  obtain ⟨K,hK,hKn⟩ := exists_compact_mem_nhds x
  exact ⟨K,hK,hKn⟩


-- ANA1-D-12.1 [full_candidate / supplement]
-- Original Riemann definitions, distinct from the provisional Bochner versions.
def FourierCoeffD (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    CDIntegral (-Real.pi) Real.pi (fun x => f x*Complex.exp (-(k : ℂ)*x*Complex.I))

def FourierSumD (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), FourierCoeffD f k * Complex.exp ((k : ℂ)*x*Complex.I)


-- ANA1-D-12.3 [partial_candidate / supplement]
def IntegralInnerD (f g : ℝ → ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    CDIntegral (-Real.pi) Real.pi (fun x => f x * star (g x))

def MeanSquareNormD (f : ℝ → ℂ) : ℝ :=
  Real.sqrt (IntegralInnerD f f).re
-- Positivity and the norm/seminorm correspondence are still separate obligations.


-- ANA1-D-13.1 [full_candidate / supplement]
def PeriodicConvolutionD (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * CDIntegral (-Real.pi) Real.pi (fun t => f (x-t)*g t)


-- ANA1-D-14.1 [full_candidate / supplement]
def FejerAverageD (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  (1 / (N+1 : ℂ)) * ∑ j ∈ Finset.range (N+1), FourierSumD f j x


-- ANA1-P-12.5 [partial_candidate / supplement]
-- The Riemann integral respects conjugation on functions with integrable
-- real and imaginary parts. First establish the sign reversal law for both
-- lower and upper sums.
theorem dlocal_neg (upper : Bool) (f : ℝ → ℝ) (l u M : ℝ)
    (hlu : l ≤ u) (h : ∀ x ∈ Icc l u, |f x| ≤ M) :
    DLocal upper (fun x => -f x) l u = -DLocal (!upper) f l u := by
  have hneg : ∀ x ∈ Icc l u, |(-f x)| ≤ M := fun x hx => by simpa using h x hx
  obtain ⟨hfb,hfa⟩ := dlocal_image_bounded f l u M h
  obtain ⟨hnb,hna⟩ := dlocal_image_bounded (fun x => -f x) l u M hneg
  have hfn : (f '' Icc l u).Nonempty := ⟨f l,⟨l,⟨le_rfl,hlu⟩,rfl⟩⟩
  have hnn : ((fun x => -f x) '' Icc l u).Nonempty :=
    ⟨-f l,⟨l,⟨le_rfl,hlu⟩,rfl⟩⟩
  cases upper
  · simp only [DLocal, Bool.false_eq_true, Bool.not_false, if_false, if_true]
    apply le_antisymm
    · have hs : sSup (f '' Icc l u) ≤ -sInf ((fun x => -f x) '' Icc l u) := by
        apply csSup_le hfn
        rintro y ⟨x,hx,rfl⟩
        have hh := csInf_le hnb (show -f x ∈ (fun x => -f x) '' Icc l u from ⟨x,hx,rfl⟩)
        linarith
      linarith
    · apply le_csInf hnn
      rintro y ⟨x,hx,rfl⟩
      have hh := le_csSup hfa (show f x ∈ f '' Icc l u from ⟨x,hx,rfl⟩)
      linarith
  · simp only [DLocal, Bool.not_true, Bool.false_eq_true, if_true, if_false]
    apply le_antisymm
    · apply csSup_le hnn
      rintro y ⟨x,hx,rfl⟩
      have hh := csInf_le hfb (show f x ∈ f '' Icc l u from ⟨x,hx,rfl⟩)
      linarith
    · have hs : -sSup ((fun x => -f x) '' Icc l u) ≤ sInf (f '' Icc l u) := by
        apply le_csInf hfn
        rintro y ⟨x,hx,rfl⟩
        have hh := le_csSup hna (show -f x ∈ (fun x => -f x) '' Icc l u from ⟨x,hx,rfl⟩)
        linarith
      linarith

theorem dsum_neg {a b : ℝ} (upper : Bool) (f : ℝ → ℝ) (P : DPartition a b)
    (hf : DBounded a b f) :
    DSum upper (fun x => -f x) P = -DSum (!upper) f P := by
  obtain ⟨M,_,hM⟩ := hf
  unfold DSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dlocal_neg upper f _ _ M (P.mono (by omega))
    (fun x hx => hM x (dpart_interval_subset P (Finset.mem_range.mp hi) hx)), neg_mul]

theorem dintegral_neg (a b : ℝ) (hab : a ≤ b) (upper : Bool) (f : ℝ → ℝ)
    (hf : DBounded a b f) :
    DIntegral a b upper (fun x => -f x) = -DIntegral a b (!upper) f := by
  haveI : Nonempty (DPartition a b) := dpart_nonempty hab
  have hn : DBounded a b (fun x => -f x) := by
    obtain ⟨M,hM,h⟩ := hf
    exact ⟨M,hM,fun x hx => by simpa using h x hx⟩
  obtain ⟨hfb,hfa⟩ := dintegral_range_bounded (!upper) f hf
  obtain ⟨hnb,hna⟩ := dintegral_range_bounded upper (fun x => -f x) hn
  cases upper
  · simp only [DIntegral, Bool.false_eq_true, Bool.not_false, if_false, if_true] at *
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro y ⟨P,rfl⟩
      rw [dsum_neg false f P hf]
      exact neg_le_neg (csInf_le hfb ⟨P,rfl⟩)
    · have hh : -sSup (Set.range (DSum (a:=a) (b:=b) false (fun x => -f x))) ≤
          sInf (Set.range (DSum (a:=a) (b:=b) true f)) := by
        apply le_csInf (Set.range_nonempty _)
        rintro y ⟨P,rfl⟩
        have hp := le_csSup hna
          (show DSum false (fun x => -f x) P ∈ Set.range (DSum (a:=a) (b:=b) false (fun x => -f x)) from ⟨P,rfl⟩)
        rw [dsum_neg false f P hf] at hp
        change -DSum true f P ≤ _ at hp
        linarith
      linarith
  · simp only [DIntegral, Bool.not_true, Bool.false_eq_true, if_false, if_true] at *
    apply le_antisymm
    · have hh : sSup (Set.range (DSum (a:=a) (b:=b) false f)) ≤
          -sInf (Set.range (DSum (a:=a) (b:=b) true (fun x => -f x))) := by
        apply csSup_le (Set.range_nonempty _)
        rintro y ⟨P,rfl⟩
        have hp := csInf_le hnb
          (show DSum true (fun x => -f x) P ∈ Set.range (DSum (a:=a) (b:=b) true (fun x => -f x)) from ⟨P,rfl⟩)
        rw [dsum_neg true f P hf] at hp
        change _ ≤ -DSum false f P at hp
        linarith
      linarith
    · apply le_csInf (Set.range_nonempty _)
      rintro y ⟨P,rfl⟩
      rw [dsum_neg true f P hf]
      exact neg_le_neg (le_csSup hfa ⟨P,rfl⟩)

theorem cdintegral_conj (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ)
    (hf : CDIntegrable a b f) :
    CDIntegral a b (fun x => star (f x)) = star (CDIntegral a b f) := by
  have h := dintegral_neg a b hab false (fun x => (f x).im) hf.2.1
  change DIntegral a b false (fun x => -(f x).im) = -DIntegral a b true (fun x => (f x).im) at h
  rw [← hf.2.2] at h
  unfold CDIntegral
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, h, Bool.not_false,
    map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

-- Actual Riemann coefficient conjugacy. The integrability of f times a
-- trigonometric monomial must be deduced from the printed hypothesis in
-- a separate closure lemma, not silently assumed in the completed target.
theorem p12_5_conj_d (f : ℝ → ℝ) (k : ℤ)
    (hf : CDIntegrable (-Real.pi) Real.pi
      (fun x => (f x : ℂ)*Complex.exp (-(k : ℂ)*x*Complex.I))) :
    FourierCoeffD (fun x => (f x : ℂ)) (-k) =
      star (FourierCoeffD (fun x => (f x : ℂ)) k) := by
  have heq : (fun x : ℝ => (f x : ℂ)*Complex.exp (-((-k : ℤ) : ℂ)*x*Complex.I)) =
      (fun x : ℝ => star ((f x : ℂ)*Complex.exp (-(k : ℂ)*x*Complex.I))) := by
    funext x
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_neg, Complex.conj_I, map_intCast, Int.cast_neg, neg_neg]
    congr 1
    congr 1
    ring
  unfold FourierCoeffD
  rw [heq, cdintegral_conj _ _ (by linarith [Real.pi_pos]) _ hf]
  simp [Complex.star_def]


-- ANA1-P-12.7 [partial_candidate / supplement]
-- L² bound on continuous functions on the normalized circle.
-- This is the Hilbert-space realization of the upper norm inequality.
-- A Riemann identification and a sequence disproving the reverse inequality
-- are still needed for the original statement.
theorem p12_7_circle_bound {T : ℝ} [Fact (0 < T)] (f : C(AddCircle T,ℂ)) :
    (∫ t : AddCircle T, ‖f t‖^2 ∂AddCircle.haarAddCircle) ≤ ‖f‖^2 := by
  have hf : Integrable (fun t : AddCircle T => ‖f t‖^2) AddCircle.haarAddCircle :=
    (f.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ _ : AddCircle T, ‖f‖^2 ∂AddCircle.haarAddCircle := by
      apply integral_mono hf (integrable_const _)
      intro t
      exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f t) _
    _ = ‖f‖^2 := by simp


-- ANA1-T-13.4 [partial_candidate / supplement]
-- Oscillatory-remainder step of the pointwise Fourier convergence proof.
-- A separate proof must identify the Riemann remainder with a Fourier
-- transform of the integrable symmetric difference quotient.
open scoped FourierTransform in
theorem pointwise_fourier_oscillatory_remainder (s : ℕ → ℂ) (L : ℂ) (q : ℝ → ℂ)
    (w : ℕ → ℝ) (hw : Tendsto w atTop (cocompact ℝ))
    (h : ∀ N, s N - L = 𝓕 q (w N)) :
    Tendsto s atTop (𝓝 L) := by
  have ht := (Real.zero_at_infty_fourier q).comp hw
  have ht' : Tendsto (fun N => s N-L) atTop (𝓝 0) := by
    exact ht.congr (fun N => (h N).symm)
  simpa using ht'.add (tendsto_const_nhds (x := L))


-- ANA1-C-13.5 [partial_candidate / supplement]
-- Differentiability supplies the exact O(t) estimate needed in the local
-- Fourier convergence theorem, not a global Lipschitz hypothesis.
theorem differentiable_local_linear_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) (d : E) (hd : HasDerivAt f d x) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → t < δ →
      ‖f (x+t)-f x‖ + ‖f (x-t)-f x‖ ≤ C*t := by
  have hO := hd.isLittleO.bound (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨δ,hδ,hδb⟩ := Metric.eventually_nhds_iff.mp hO
  have hbound (y : ℝ) (hy : dist y x < δ) : ‖f y-f x‖ ≤ (‖d‖+1)*‖y-x‖ := by
    have h := hδb hy
    have ht := norm_add_le (f y-f x-(y-x) • d) ((y-x) • d)
    rw [sub_add_cancel, norm_smul] at ht
    nlinarith
  refine ⟨δ,2*(‖d‖+1),hδ,by positivity,?_⟩
  intro t ht htd
  have hp : dist (x+t) x < δ := by rw [Real.dist_eq]; simpa [abs_of_pos ht] using htd
  have hm : dist (x-t) x < δ := by
    rw [Real.dist_eq, show x-t-x = -t by ring, abs_neg, abs_of_pos ht]
    exact htd
  have h1 := hbound (x+t) hp
  have h2 := hbound (x-t) hm
  rw [show x+t-x=t by ring, Real.norm_eq_abs, abs_of_pos ht] at h1
  rw [show x-t-x=-t by ring, norm_neg, Real.norm_eq_abs, abs_of_pos ht] at h2
  linarith


-- ANA1-C-13.7 [partial_candidate / supplement]
-- Exact local vanishing estimate for the difference, which is the input
-- to 13.4. No regularity is required away from the indicated neighborhood.
theorem localization_difference_bound (f g : ℝ → ℂ) (x δ : ℝ)
    (hδ : 0 < δ) (h : ∀ y, |y-x| < δ → f y = g y) :
    ∀ t : ℝ, 0 < t → t < δ →
      ‖(f (x+t)-g (x+t))‖ + ‖(f (x-t)-g (x-t))‖ ≤ t := by
  intro t ht htd
  have hp : |x+t-x| < δ := by rw [show x+t-x=t by ring, abs_of_pos ht]; exact htd
  have hm : |x-t-x| < δ := by rw [show x-t-x=-t by ring, abs_neg, abs_of_pos ht]; exact htd
  simp [h _ hp,h _ hm,ht.le]
-- The convergence consequence still depends on the completed 13.4 and
-- Riemann-integral linearity.


-- ANA1-T-14.3 [partial_candidate / supplement]
-- Standard dense-subspace convergence principle, proved directly.
-- Applies to Fejér averages once their uniform operator bound and convergence
-- on trigonometric polynomials have been proved.
theorem uniform_approximation_from_dense {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : ℕ → E →L[𝕜] E) (S : Set E) (hS : Dense S) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C) (hconv : ∀ y ∈ S, Tendsto (fun n => T n y) atTop (𝓝 y))
    (x : E) : Tendsto (fun n => T n x) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(2*(C+1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hx : x ∈ closure S := hS x
  obtain ⟨y,hy,hxy⟩ := (Metric.mem_closure_iff.mp hx) δ hδ
  have hnear : ‖x-y‖ < δ := by simpa [dist_eq_norm,norm_sub_rev] using hxy
  filter_upwards [(Metric.tendsto_nhds.mp (hconv y hy)) (ε/2) (by linarith)] with n hn
  rw [dist_eq_norm] at hn ⊢
  have h1 : ‖T n x-T n y‖ ≤ C*‖x-y‖ := by
    rw [← map_sub]
    exact ((T n).le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _))
  have h2 : ‖T n x-x‖ ≤ ‖T n x-T n y‖ + (‖T n y-y‖ + ‖y-x‖) := by
    calc
      _ ≤ ‖T n x-T n y‖ + ‖T n y-x‖ := by
        simpa only [dist_eq_norm] using dist_triangle (T n x) (T n y) x
      _ ≤ _ := add_le_add_right (by simpa only [dist_eq_norm] using dist_triangle (T n y) y x) _
  rw [norm_sub_rev y x] at h2
  have hδeq : δ*(2*(C+1)) = ε := by dsimp [δ]; field_simp
  nlinarith [mul_le_mul_of_nonneg_left hnear.le hC]


-- ANA1-T-15.1 [partial_candidate / supplement]
-- Cofinality of symmetric integer intervals makes the unordered HasSum
-- result into the exact symmetric Fourier partial-sum convergence in L².
theorem symmetric_integer_intervals_tendsto :
    Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
  apply Monotone.tendsto_atTop_finset
  · intro m n hmn
    apply Finset.Icc_subset_Icc
    · exact neg_le_neg (by exact_mod_cast hmn)
    · exact_mod_cast hmn
  · intro k
    refine ⟨k.natAbs, Finset.mem_Icc.mpr ?_⟩
    constructor <;> omega

theorem t15_1_symmetric_circle {T : ℝ} [Fact (0 < T)]
    (f : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle T inferInstance)) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      AddCircle.fourierCoeff f k • AddCircle.fourierLp 2 k)
      atTop (𝓝 f) :=
  (AddCircle.hasSum_fourier_series_L2 f).comp symmetric_integer_intervals_tendsto


-- ANA1-C-15.6 [partial_candidate / supplement]
-- The normalized circle L² Fourier coefficient map is the Hilbert basis
-- representation, hence an actual linear isometry into ℓ².
theorem c15_6_circle_repr {T : ℝ} [Fact (0 < T)]
    (f : MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle T inferInstance)) :
    (∀ k : ℤ, AddCircle.fourierBasis.repr f k = AddCircle.fourierCoeff f k) ∧
    ‖AddCircle.fourierBasis.repr f‖ = ‖f‖ :=
  ⟨AddCircle.fourierBasis_repr f, AddCircle.fourierBasis.repr.norm_map f⟩


-- ANA1-T-1.5 [full_candidate / supplement]
section EquivalentNorms
variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]

-- Two norms on the same vector space are represented by two normed copies
-- and the linear equivalence identifying their underlying vectors.
theorem t1_5_tendsto (e : X ≃ₗ[𝕜] Y) (u : ℕ → X) (x : X) :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun n => e (u n)) atTop (𝓝 (e x)) := by
  let E := e.toContinuousLinearEquiv
  constructor
  · intro h
    exact E.continuous.continuousAt.tendsto.comp h
  · intro h
    have h' := E.symm.continuous.continuousAt.tendsto.comp h
    simpa [E, Function.comp_def] using h'

theorem t1_5_open (e : X ≃ₗ[𝕜] Y) (S : Set X) :
    IsOpen S ↔ IsOpen (e '' S) := by
  let E := e.toContinuousLinearEquiv
  constructor
  · intro h
    exact E.toHomeomorph.isOpenMap S h
  · intro h
    have hp := h.preimage E.continuous
    have heq : E ⁻¹' (e '' S) = S := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨y,hy,he⟩ => (e.injective he) ▸ hy, fun hx => ⟨x,hx,rfl⟩⟩
    rwa [heq] at hp

theorem t1_5_cauchy (e : X ≃ₗ[𝕜] Y) (u : ℕ → X) :
    CauchySeq u ↔ CauchySeq (fun n => e (u n)) := by
  obtain ⟨c,C,hc,hC,h⟩ := t1_5_bounds e
  constructor
  · intro hu
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N,hN⟩ := hu (ε/C) (div_pos hε hC)
    refine ⟨N,fun m hm n hn => ?_⟩
    have hb := (h (u m-u n)).2
    rw [map_sub] at hb
    rw [dist_eq_norm]
    apply hb.trans_lt
    have hmn := hN m hm n hn
    rw [dist_eq_norm] at hmn
    have hlt := (lt_div_iff₀ hC).mp hmn
    nlinarith
  · intro hu
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N,hN⟩ := hu (c*ε) (mul_pos hc hε)
    refine ⟨N,fun m hm n hn => ?_⟩
    have hb := (h (u m-u n)).1
    rw [map_sub] at hb
    have hmn := hN m hm n hn
    rw [dist_eq_norm] at hmn ⊢
    exact (mul_lt_mul_iff_right₀ hc).mp (hb.trans_lt hmn)
end EquivalentNorms


-- ANA1-D-3.4 [full_candidate / supplement]
-- On the discrete natural numbers, vanishing at infinity means tending
-- to zero along atTop, and the inherited norm is the supremum norm.
abbrev CZeroSpace (𝕜 : Type*) [RCLike 𝕜] :=
  ZeroAtInftyContinuousMap ℕ 𝕜

theorem d3_4_czero_tends {𝕜 : Type*} [RCLike 𝕜] (a : CZeroSpace 𝕜) :
    Tendsto (fun n : ℕ => a n) atTop (𝓝 0) := by
  simpa only [cocompact_eq_atTop] using zero_at_infty a

def czeroOfSequence {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜)
    (ha : Tendsto a atTop (𝓝 0)) : CZeroSpace 𝕜 :=
  ⟨⟨a, continuous_of_discreteTopology⟩, by simpa only [cocompact_eq_atTop] using ha⟩

theorem d3_4_czero_coe {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜)
    (ha : Tendsto a atTop (𝓝 0)) (n : ℕ) :
    czeroOfSequence a ha n = a n := rfl

theorem d3_4_inf_membership {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) :
    Memℓp a (⊤ : ℝ≥0∞) ↔ ∃ M : ℝ, ∀ n, ‖a n‖ ≤ M := by
  rw [memℓp_infty_iff]
  constructor
  · rintro ⟨M,hM⟩
    exact ⟨M,fun n => hM ⟨n,rfl⟩⟩
  · rintro ⟨M,hM⟩
    exact ⟨M,by rintro _ ⟨n,rfl⟩; exact hM n⟩

theorem d3_4_one_membership {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) :
    Memℓp a (1 : ℝ≥0∞) ↔ Summable (fun n => ‖a n‖) := by
  simpa using (memℓp_gen_iff (p := (1 : ℝ≥0∞)) (f := a) (by norm_num))

theorem d3_4_inf_norm {𝕜 : Type*} [RCLike 𝕜] (a : EllInf 𝕜) :
    ‖a‖ = ⨆ n, ‖a n‖ := lp.norm_eq_ciSup a

theorem d3_4_one_norm {𝕜 : Type*} [RCLike 𝕜] (a : EllOne 𝕜) :
    ‖a‖ = ∑' n, ‖a n‖ := by
  simpa using lp.norm_rpow_eq_tsum (p := (1 : ℝ≥0∞)) (by norm_num) a

theorem d3_4_czero_norm {𝕜 : Type*} [RCLike 𝕜] (a : CZeroSpace 𝕜) :
    ‖a‖ = ⨆ n, ‖a n‖ := by
  change ‖a.toBCF‖ = _
  rw [BoundedContinuousFunction.norm_eq_iSup_norm]
  rfl


-- ANA1-T-3.5 [full_candidate / supplement]
theorem t3_5_czero (𝕜 : Type*) [RCLike 𝕜] : CompleteSpace (CZeroSpace 𝕜) :=
  inferInstance


-- ANA1-T-3.8 [full_candidate / supplement]
-- The manuscript uses linearity in the first inner-product argument;
-- Mathlib uses linearity in the second, hence the reversal of arguments.
theorem t3_8_inner {𝕜 : Type*} [RCLike 𝕜] (x y : EllTwo 𝕜) :
    inner 𝕜 y x = ∑' n, x n * star (y n) := by
  rw [lp.inner_eq_tsum]
  congr 1



theorem t3_8_dense_finite_support {𝕜 : Type*} [RCLike 𝕜] :
    Dense {a : EllTwo 𝕜 | Set.Finite {n : ℕ | a n ≠ 0}} := by
  classical
  intro a
  have hs : HasSum (fun n : ℕ => lp.single (2 : ℝ≥0∞) n (a n)) a :=
    lp.hasSum_single (by simp) a
  have ht := hs.tendsto_sum_nat
  apply mem_closure_of_tendsto ht
  apply Eventually.of_forall
  intro N
  change Set.Finite {n : ℕ | (∑ i ∈ Finset.range N, lp.single (2 : ℝ≥0∞) i (a i)) n ≠ 0}
  apply (Finset.range N).finite_toSet.subset
  intro n hn
  by_contra h
  apply hn
  rw [lp.coeFn_sum]
  simp only [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hin : i ≠ n := fun heq => h (heq ▸ hi)
  simp [lp.single_apply, Pi.single, hin, Ne.symm hin]


-- ANA1-T-4.10 [full_candidate / supplement]
-- Alternative library proof via compactness in the sup-norm function space.
-- Uniform boundedness provides a single compact closed ball in the scalar field.
theorem t4_10_ascoli {K 𝕜 : Type*} [MetricSpace K] [CompactSpace K] [RCLike 𝕜]
    (f : ℕ → C(K,𝕜)) (M : ℝ)
    (hb : ∀ n x, ‖f n x‖ ≤ M)
    (he : EquicontinuousMetric (fun n x => f n x)) :
    ∃ g : C(K,𝕜), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun n x => f (φ n) x) g atTop := by
  let F : ℕ → BoundedContinuousFunction K 𝕜 := fun n =>
    BoundedContinuousFunction.mkOfCompact (f n)
  have heq : Equicontinuous (fun n x => F n x) := by
    apply UniformEquicontinuous.equicontinuous
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := he ε hε
    exact ⟨δ,hδ,fun x y hxy n => by simpa [F,dist_eq_norm] using h x y hxy n⟩
  let A := Set.range F
  have heA : Equicontinuous (fun a : A => (a.val : K → 𝕜)) := by
    classical
    let idx : A → ℕ := fun a => Classical.choose a.property
    have hidx (a : A) : F (idx a) = a.val := Classical.choose_spec a.property
    have h := heq.comp idx
    convert h using 1
    funext a x
    exact congrArg (fun g : BoundedContinuousFunction K 𝕜 => g x) (hidx a).symm
  have hcompact : IsCompact (closure A) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : 𝕜) M)
      (isCompact_closedBall _ _) A
    · intro a x ha
      obtain ⟨n,rfl⟩ := ha
      simpa [F,Metric.mem_closedBall,dist_zero_right] using hb n x
    · exact heA
  obtain ⟨g,hg,φ,hφ,ht⟩ := hcompact.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨g.toContinuousMap,φ,hφ,?_⟩
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht


-- ANA1-P-10.2 [partial_candidate / supplement]
-- Real-linear differential is complex-linear precisely when it commutes with
-- multiplication by i. Its values are then determined by the image of 1.
theorem real_linear_mul_I_iff (L : ℂ →L[ℝ] ℂ) :
    L Complex.I = Complex.I * L 1 ↔ ∀ w : ℂ, L w = w * L 1 := by
  constructor
  · intro h w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      simpa [Complex.real_smul] using (Complex.re_add_im w).symm
    calc
      L w = L (w.re • (1 : ℂ) + w.im • Complex.I) := congrArg L hw
      _ = w.re • L 1 + w.im • L Complex.I := by rw [map_add,map_smul,map_smul]
      _ = w * L 1 := by
        rw [h]
        change (w.re : ℂ) * L 1 + (w.im : ℂ) * (Complex.I * L 1) = w * L 1
        conv_rhs => rw [← Complex.re_add_im w]
        ring
  · intro h
    exact h Complex.I

theorem p10_2_cr_matrix (L : ℂ →L[ℝ] ℂ) :
    ((L 1).re = (L Complex.I).im ∧ (L Complex.I).re = -(L 1).im) ↔
      ∀ w : ℂ, L w = w * L 1 := by
  rw [← real_linear_mul_I_iff]
  constructor
  · rintro ⟨h₁,h₂⟩
    apply Complex.ext
    · simpa [Complex.mul_re] using h₂
    · simpa [Complex.mul_im] using h₁.symm
  · intro h
    rw [h]
    simp [Complex.mul_re,Complex.mul_im]

theorem p10_2_cr_converse (f : ℂ → ℂ) (z : ℂ) (L : ℂ →L[ℝ] ℂ)
    (hL : HasFDerivAt f L z)
    (hcr : (L 1).re = (L Complex.I).im ∧ (L Complex.I).re = -(L 1).im) :
    HasDerivAt f (L 1) z := by
  apply HasDerivAt.of_isLittleO
  have hl := hL.isLittleO
  have hm := (p10_2_cr_matrix L).mp hcr
  have he : (fun y : ℂ => f y - f z - L (y-z)) =
      (fun y : ℂ => f y - f z - (y-z) • L 1) := by
    funext y
    rw [hm (y-z)]
    rfl
  rw [← he]
  exact hl

theorem p10_2_cr_forward (f : ℂ → ℂ) (z d : ℂ) (h : HasDerivAt f d z) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt f L z ∧
      (L 1).re = (L Complex.I).im ∧ (L Complex.I).re = -(L 1).im ∧ L 1 = d := by
  refine ⟨d • (1 : ℂ →L[ℝ] ℂ), h.complexToReal_fderiv, ?_⟩
  simp [Complex.mul_re,Complex.mul_im]
-- The identification of the four coordinate partial derivatives with these
-- entries, and the C¹-coordinate criterion for real differentiability, remain.


-- ANA1-P-10.7 [full_candidate / supplement]
theorem p10_7_real_similarity (f : ℂ → ℂ) (z d : ℂ)
    (hd : HasDerivAt f d z) (hn : d ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt f L z ∧ Function.Bijective L ∧
      (∀ v : ℂ, ‖L v‖ = ‖d‖*‖v‖) ∧
      (∀ v w : ℂ, (L v).re*(L w).re + (L v).im*(L w).im =
        ‖d‖^2*(v.re*w.re+v.im*w.im)) := by
  let L : ℂ →L[ℝ] ℂ := d • (1 : ℂ →L[ℝ] ℂ)
  have hL (v : ℂ) : L v = d*v := by simp [L,smul_eq_mul]
  refine ⟨L,hd.complexToReal_fderiv,⟨?_,?_⟩,?_,?_⟩
  · intro v w h
    rw [hL,hL] at h
    exact mul_left_cancel₀ hn h
  · intro v
    refine ⟨d⁻¹*v,?_⟩
    rw [hL,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  · intro v
    rw [hL,norm_mul]
  · intro v w
    rw [hL,hL,RCLike.norm_sq_eq_def]
    simp only [Complex.mul_re,Complex.mul_im,RCLike.re_to_complex,RCLike.im_to_complex]
    ring


-- ANA1-P-6.8 [full_candidate / supplement]
-- The bounded function space is the genuine Banach algebra lp ∞ on
-- an arbitrary index type. No continuity assumption on the functions.
theorem p6_8_bounded_product {D : Type*}
    (f g : ℕ → BoundedFunctions D ℂ)
    (hf : Summable (fun n => ‖f n‖)) (hg : Summable (fun n => ‖g n‖)) :
    Summable (fun n => ‖∑ k ∈ Finset.range (n+1), f k*g (n-k)‖) ∧
    TendstoUniformly
      (fun N x => ∑ n ∈ Finset.range N,
        ∑ k ∈ Finset.range (n+1), f k x*g (n-k) x)
      (fun x => (∑' n, f n x)*(∑' n, g n x)) atTop := by
  let h (n : ℕ) : BoundedFunctions D ℂ :=
    ∑ k ∈ Finset.range (n+1), f k*g (n-k)
  obtain ⟨hh,hs⟩ := p6_8_banach_ring f g hf hg
  have hpoint (u : ℕ → BoundedFunctions D ℂ) (hu : Summable (fun n => ‖u n‖)) (x : D) :
      (∑' n, u n) x = ∑' n, u n x := by
    let ev : BoundedFunctions D ℂ →L[ℂ] ℂ :=
      (show BoundedFunctions D ℂ →ₗ[ℂ] ℂ from
        { toFun := fun v => v x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }).mkContinuous 1
        (fun v => by change ‖v x‖ ≤ 1 * ‖v‖; simpa using lp.norm_apply_le_norm (p := (⊤ : ℝ≥0∞)) (by simp) v x)
    exact (ev.hasSum hu.of_norm.hasSum).tsum_eq.symm
  refine ⟨hh,?_⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hs.tendsto_sum_nat) ε hε] with N hN x
  have hb := lp.norm_apply_le_norm (p := (⊤ : ℝ≥0∞)) (by simp)
    ((∑ n ∈ Finset.range N, h n) - (∑' n, f n)*(∑' n, g n)) x
  have hN' : ‖(∑ n ∈ Finset.range N, h n) - (∑' n, f n)*(∑' n, g n)‖ < ε := by
    simpa [h,dist_eq_norm] using hN
  have hb' := hb.trans_lt hN'
  have hsum : ((∑ n ∈ Finset.range N, h n) : BoundedFunctions D ℂ) x =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n+1), f k x*g (n-k) x := by
    simp only [lp.coeFn_sum,Finset.sum_apply,h,lp.infty_coeFn_mul,Pi.mul_apply]
  have hprod : ((∑' n, f n)*(∑' n, g n)) x = (∑' n, f n x)*(∑' n, g n x) := by
    rw [show ((∑' n, f n)*(∑' n, g n)) x = (∑' n, f n) x * (∑' n, g n) x from rfl,
      hpoint f hf x,hpoint g hg x]
  change ‖(∑ n ∈ Finset.range N, h n) x - ((∑' n, f n)*(∑' n, g n)) x‖ < ε at hb'
  rw [hsum,hprod] at hb'
  rw [dist_eq_norm,norm_sub_rev]
  exact hb'


-- ANA1-C-6.3 [partial_candidate / supplement]
-- Termwise differentiation for ordered series, with the original hypotheses:
-- derivative partial sums converge uniformly and the values at one point
-- converge. This uses the closed-interval theorem instead of a stronger
-- absolute-summability assumption.
theorem c6_3_ordered_derivative {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (a b c : ℝ) (hab : a ≤ b) (hc : c ∈ Icc a b)
    (f d : ℕ → ℝ → E) (g : ℝ → E) (v : E)
    (hcont : ∀ n, ContinuousOn (f n) (Icc a b))
    (hd : ∀ n x, x ∈ Ioo a b → HasDerivAt (f n) (d n x) x)
    (hu : TendstoUniformlyOn (FunctionPartialSums d) g atTop (Ioo a b))
    (hv : Tendsto (fun n => FunctionPartialSums f n c) atTop (𝓝 v)) :
    ∃ F : ℝ → E, TendstoUniformlyOn (FunctionPartialSums f) F atTop (Icc a b) ∧
      ∀ x ∈ Ioo a b, HasDerivAt F (g x) x := by
  apply t5_4_closed a b c hab hc (FunctionPartialSums f) (FunctionPartialSums d) g v
  · intro n
    exact continuousOn_finsetSum _ (fun i hi => hcont i)
  · intro n x hx
    exact HasDerivAt.fun_sum (fun i hi => hd i x hx)
  · exact hu
  · exact hv
-- Integral component: convergence and integrability follow for already
-- integrable partial sums. To finish the target, the finite linearity of
-- the Darboux integral must still identify the right-hand side.
theorem c6_3_darboux_partial_sum_limit (a b : ℝ) (hab : a ≤ b)
    (f : ℕ → ℝ → ℂ) (g : ℝ → ℂ)
    (hf : ∀ N, CDIntegrable a b (FunctionPartialSums f N))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc a b,
      ‖FunctionPartialSums f n x-g x‖ < ε) :
    CDIntegrable a b g ∧
      Tendsto (fun n => CDIntegral a b (FunctionPartialSums f n)) atTop (𝓝 (CDIntegral a b g)) :=
  p5_3_complex_uniform a b hab (FunctionPartialSums f) g hf hu


-- ANA1-C-14.7 [full_candidate / supplement]
-- Complex coefficients obtained by approximating the two real coordinates.
-- The polynomial is in ℂ[X] and is evaluated at real points of the interval.
theorem c14_7_complex (f : ℝ → ℂ) (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, ∀ x ∈ Icc (-1 : ℝ) 1, ‖p.eval (x : ℂ)-f x‖ < ε := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1
    (fun x => (f x).re) (Complex.continuous_re.comp_continuousOn hf) (ε/2) (by linarith)
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1
    (fun x => (f x).im) (Complex.continuous_im.comp_continuousOn hf) (ε/2) (by linarith)
  let C : ℝ →+* ℂ := Complex.ofRealHom
  refine ⟨p.map C + Polynomial.C Complex.I*q.map C,?_⟩
  intro x hx
  have hp' : (p.map C).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
    simpa [C] using (Polynomial.eval_map_apply (p := p) C x)
  have hq' : (q.map C).eval (x : ℂ) = ((q.eval x : ℝ) : ℂ) := by
    simpa [C] using (Polynomial.eval_map_apply (p := q) C x)
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,hp',hq']
  have heq : ((p.eval x : ℝ) : ℂ) + Complex.I*((q.eval x : ℝ) : ℂ) - f x =
      ((p.eval x-(f x).re : ℝ) : ℂ) +
        Complex.I*((q.eval x-(f x).im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  rw [heq]
  calc
    _ ≤ ‖((p.eval x-(f x).re : ℝ) : ℂ)‖ +
        ‖Complex.I*((q.eval x-(f x).im : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |p.eval x-(f x).re|+|q.eval x-(f x).im| := by
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    _ < ε := by linarith [hp x hx,hq x hx]



-- Bridge from the manuscript's Darboux definition to the interval integral.
-- This is one-way: a bounded Lebesgue-integrable function need not be
-- Riemann integrable. No converse is assumed here.
def DStep {a b : ℝ} (upper : Bool) (f : ℝ → ℝ) (P : DPartition a b) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range P.n,
    (Ioc (P.point i) (P.point (i+1))).indicator
      (fun _ => DLocal upper f (P.point i) (P.point (i+1))) x

theorem dpart_cell_exists {a b : ℝ} (P : DPartition a b) (x : ℝ)
    (hx : x ∈ Ioc a b) :
    ∃ i : ℕ, i < P.n ∧ x ∈ Ioc (P.point i) (P.point (i+1)) := by
  have h (n : ℕ) : x ∈ Ioc (P.point 0) (P.point n) →
      ∃ i : ℕ, i < n ∧ x ∈ Ioc (P.point i) (P.point (i+1)) := by
    induction n with
    | zero => intro h; exact False.elim (not_lt_of_ge h.2 h.1)
    | succ n ih =>
      intro h
      by_cases hn : x ≤ P.point n
      · obtain ⟨i,hi,hx⟩ := ih ⟨h.1,hn⟩
        exact ⟨i,by omega,hx⟩
      · exact ⟨n,by omega,⟨lt_of_not_ge hn,h.2⟩⟩
  apply h
  simpa only [P.first,P.last] using hx

theorem dpart_cell_unique {a b : ℝ} (P : DPartition a b) (x : ℝ) (i j : ℕ)
    (hi : x ∈ Ioc (P.point i) (P.point (i+1)))
    (hj : x ∈ Ioc (P.point j) (P.point (j+1))) : i=j := by
  rcases lt_trichotomy i j with h | h | h
  · have hh := hi.2.trans (P.mono (show i+1 ≤ j by omega))
    exact False.elim (not_lt_of_ge hh hj.1)
  · exact h
  · have hh := hj.2.trans (P.mono (show j+1 ≤ i by omega))
    exact False.elim (not_lt_of_ge hh hi.1)

theorem dpart_cell_subset_Ioc {a b : ℝ} (P : DPartition a b) (i : ℕ) (hi : i < P.n) :
    Ioc (P.point i) (P.point (i+1)) ⊆ Ioc a b := by
  intro x hx
  constructor
  · rw [← P.first]
    exact (P.mono (Nat.zero_le i)).trans_lt hx.1
  · rw [← P.last]
    exact hx.2.trans (P.mono (by omega))

theorem dstep_on_cell {a b : ℝ} (upper : Bool) (f : ℝ → ℝ) (P : DPartition a b)
    (i : ℕ) (hi : i < P.n) (x : ℝ) (hx : x ∈ Ioc (P.point i) (P.point (i+1))) :
    DStep upper f P x = DLocal upper f (P.point i) (P.point (i+1)) := by
  classical
  unfold DStep
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx _
  · intro j hj hji
    apply Set.indicator_of_notMem
    intro hjx
    exact hji (dpart_cell_unique P x j i hjx hx)
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr hi))

theorem dstep_outside {a b : ℝ} (upper : Bool) (f : ℝ → ℝ) (P : DPartition a b)
    (x : ℝ) (hx : x ∉ Ioc a b) : DStep upper f P x = 0 := by
  unfold DStep
  apply Finset.sum_eq_zero
  intro i hi
  apply Set.indicator_of_notMem
  intro h
  exact hx (dpart_cell_subset_Ioc P i (Finset.mem_range.mp hi) h)

theorem dstep_abs_bound {a b : ℝ} (upper : Bool) (f : ℝ → ℝ) (P : DPartition a b)
    (M : ℝ) (hM : 0 ≤ M) (hf : ∀ x ∈ Icc a b, |f x| ≤ M) (x : ℝ) :
    |DStep upper f P x| ≤ M := by
  by_cases hx : x ∈ Ioc a b
  · obtain ⟨i,hi,hxi⟩ := dpart_cell_exists P x hx
    rw [dstep_on_cell upper f P i hi x hxi]
    exact dlocal_bound upper f _ _ M (P.mono (by omega))
      (fun y hy => hf y (dpart_interval_subset P hi hy))
  · rw [dstep_outside upper f P x hx,abs_zero]
    exact hM

theorem dstep_sandwich {a b : ℝ} (f : ℝ → ℝ) (P Q : DPartition a b)
    (hf : DBounded a b f) (x : ℝ) (hx : x ∈ Ioc a b) :
    DStep false f P x ≤ f x ∧ f x ≤ DStep true f Q x := by
  obtain ⟨M,hM,hfM⟩ := hf
  obtain ⟨i,hi,hxi⟩ := dpart_cell_exists P x hx
  obtain ⟨j,hj,hxj⟩ := dpart_cell_exists Q x hx
  rw [dstep_on_cell false f P i hi x hxi,dstep_on_cell true f Q j hj x hxj]
  have h1 := (dlocal_image_bounded f _ _ M
    (fun y hy => hfM y (dpart_interval_subset P hi hy))).1
  have h2 := (dlocal_image_bounded f _ _ M
    (fun y hy => hfM y (dpart_interval_subset Q hj hy))).2
  change sInf (f '' Icc (P.point i) (P.point (i+1))) ≤ f x ∧
    f x ≤ sSup (f '' Icc (Q.point j) (Q.point (j+1)))
  exact ⟨csInf_le h1 ⟨x,⟨hxi.1.le,hxi.2⟩,rfl⟩,
    le_csSup h2 ⟨x,⟨hxj.1.le,hxj.2⟩,rfl⟩⟩

theorem dstep_measurable {a b : ℝ} (upper : Bool) (f : ℝ → ℝ) (P : DPartition a b) :
    Measurable (DStep upper f P) := by
  unfold DStep
  apply Finset.measurable_sum
  intro i hi
  exact measurable_const.indicator measurableSet_Ioc

theorem dvolume_finite (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioc a b)) := by
  apply isFiniteMeasure_restrict.mpr
  simp [Real.volume_Ioc]

theorem dstep_integral {a b : ℝ} (upper : Bool) (f : ℝ → ℝ) (P : DPartition a b)
    (hf : DBounded a b f) :
    (∫ x, DStep upper f P x ∂(volume.restrict (Ioc a b))) = DSum upper f P := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  letI : IsFiniteMeasure μ := dvolume_finite a b
  let g (i : ℕ) : ℝ → ℝ :=
    (Ioc (P.point i) (P.point (i+1))).indicator
      (fun _ => DLocal upper f (P.point i) (P.point (i+1)))
  have hg (i : ℕ) : Integrable (g i) μ :=
    (integrable_const _).indicator measurableSet_Ioc
  have hterm (i : ℕ) (hi : i ∈ Finset.range P.n) :
      (∫ x, g i x ∂μ) =
        DLocal upper f (P.point i) (P.point (i+1))*DPartWidth P i := by
    change (∫ x, (Ioc (P.point i) (P.point (i+1))).indicator
      (fun _ => DLocal upper f (P.point i) (P.point (i+1))) x ∂μ) = _
    rw [integral_indicator measurableSet_Ioc,integral_const]
    have hsub := dpart_cell_subset_Ioc P i (Finset.mem_range.mp hi)
    have hm : (μ.restrict (Ioc (P.point i) (P.point (i+1)))).real univ =
        P.point (i+1)-P.point i := by
      dsimp [μ]
      rw [Measure.real,Measure.restrict_apply_univ,
        Measure.restrict_apply (measurableSet_Ioc),Set.inter_eq_left.mpr hsub,Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (P.mono (by omega)))]
    rw [hm]
    simp only [DPartWidth,smul_eq_mul]
    ring
  change (∫ x, ∑ i ∈ Finset.range P.n, g i x ∂μ) = _
  rw [integral_finsetSum _ (fun i hi => hg i)]
  unfold DSum
  exact Finset.sum_congr rfl hterm

theorem dstep_integrable {a b : ℝ} (upper : Bool) (f : ℝ → ℝ) (P : DPartition a b)
    (hf : DBounded a b f) : Integrable (DStep upper f P) (volume.restrict (Ioc a b)) := by
  letI : IsFiniteMeasure (volume.restrict (Ioc a b)) := dvolume_finite a b
  obtain ⟨M,hM,hfM⟩ := hf
  exact (integrable_const M).mono' (dstep_measurable upper f P).aestronglyMeasurable
    (Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs]
      exact dstep_abs_bound upper f P M hM hfM x))


-- The upper and lower Darboux sums approximate the integral independently;
-- their partitions need not be the same. Their countable envelopes are
-- measurable and coincide almost everywhere when the two integrals agree.
theorem darboux_interval_bridge (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : DIntegrable a b f) :
    IntervalIntegrable f volume a b ∧
      DIntegral a b false f = ∫ x in a..b, f x := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  letI : IsFiniteMeasure μ := dvolume_finite a b
  haveI : Nonempty (DPartition a b) := dpart_nonempty hab
  let J := DIntegral a b false f
  have hlow (n : ℕ) : ∃ P : DPartition a b,
      J-1/(n+1 : ℝ) < DSum false f P := by
    have h : J-1/(n+1 : ℝ) < J := by
      have hp : 0 < 1/(n+1 : ℝ) := by positivity
      linarith
    change J-1/(n+1 : ℝ) < sSup (Set.range (DSum (a:=a) (b:=b) false f)) at h
    obtain ⟨v,⟨P,rfl⟩,hv⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) h
    exact ⟨P,hv⟩
  have hupp (n : ℕ) : ∃ P : DPartition a b,
      DSum true f P < J+1/(n+1 : ℝ) := by
    have h : DIntegral a b true f < J+1/(n+1 : ℝ) := by
      rw [← hf.2]
      have hp : 0 < 1/(n+1 : ℝ) := by positivity
      change J < J+1/(n+1 : ℝ)
      linarith
    change sInf (Set.range (DSum (a:=a) (b:=b) true f)) < J+1/(n+1 : ℝ) at h
    obtain ⟨v,⟨P,rfl⟩,hv⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) h
    exact ⟨P,hv⟩
  choose P hP using hlow
  choose Q hQ using hupp
  let l (x : ℝ) := ⨆ n : ℕ, DStep false f (P n) x
  let u (x : ℝ) := ⨅ n : ℕ, DStep true f (Q n) x
  obtain ⟨M,hM,hfM⟩ := hf.1
  have hlb (x : ℝ) : BddAbove (Set.range (fun n => DStep false f (P n) x)) :=
    ⟨M,by rintro _ ⟨n,rfl⟩; exact (abs_le.mp (dstep_abs_bound false f (P n) M hM hfM x)).2⟩
  have hub (x : ℝ) : BddBelow (Set.range (fun n => DStep true f (Q n) x)) :=
    ⟨-M,by rintro _ ⟨n,rfl⟩; exact (abs_le.mp (dstep_abs_bound true f (Q n) M hM hfM x)).1⟩
  have hlM (x : ℝ) : |l x| ≤ M := by
    apply abs_le.mpr
    constructor
    · exact (abs_le.mp (dstep_abs_bound false f (P 0) M hM hfM x)).1.trans (le_ciSup (hlb x) 0)
    · exact ciSup_le (fun n => (abs_le.mp (dstep_abs_bound false f (P n) M hM hfM x)).2)
  have huM (x : ℝ) : |u x| ≤ M := by
    apply abs_le.mpr
    constructor
    · exact le_ciInf (fun n => (abs_le.mp (dstep_abs_bound true f (Q n) M hM hfM x)).1)
    · exact (ciInf_le (hub x) 0).trans (abs_le.mp (dstep_abs_bound true f (Q 0) M hM hfM x)).2
  have hls : Measurable l := Measurable.iSup (fun n => dstep_measurable false f (P n))
  have hus : Measurable u := Measurable.iInf (fun n => dstep_measurable true f (Q n))
  have hli : Integrable l μ := (integrable_const M).mono' hls.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hlM x))
  have hui : Integrable u μ := (integrable_const M).mono' hus.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using huM x))
  have hsand (x : ℝ) (hx : x ∈ Ioc a b) : l x ≤ f x ∧ f x ≤ u x := by
    exact ⟨ciSup_le (fun n => (dstep_sandwich f (P n) (Q 0) hf.1 x hx).1),
      le_ciInf (fun n => (dstep_sandwich f (P 0) (Q n) hf.1 x hx).2)⟩
  have hle : l ≤ᵐ[μ] u := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact (hsand x hx).1.trans (hsand x hx).2
  have hlower (n : ℕ) : J-1/(n+1 : ℝ) < ∫ x, l x ∂μ := by
    have hh := integral_mono_ae (dstep_integrable false f (P n) hf.1) hli
      (Eventually.of_forall (fun x => le_ciSup (hlb x) n))
    rw [dstep_integral false f (P n) hf.1] at hh
    exact (hP n).trans_le hh
  have hupper (n : ℕ) : (∫ x, u x ∂μ) < J+1/(n+1 : ℝ) := by
    have hh := integral_mono_ae hui (dstep_integrable true f (Q n) hf.1)
      (Eventually.of_forall (fun x => ciInf_le (hub x) n))
    rw [dstep_integral true f (Q n) hf.1] at hh
    exact hh.trans_lt (hQ n)
  have hz : Tendsto (fun n : ℕ => 1/(n+1 : ℝ)) atTop (𝓝 0) := by
    exact?
  have hJlower : J ≤ ∫ x, l x ∂μ := by
    apply le_of_tendsto (by simpa using (tendsto_const_nhds (x := J)).sub hz)
    exact Eventually.of_forall (fun n => by simpa only [one_div] using (hlower n).le)
  have hJupper : (∫ x, u x ∂μ) ≤ J := by
    apply ge_of_tendsto (by simpa using (tendsto_const_nhds (x := J)).add hz)
    exact Eventually.of_forall (fun n => by simpa only [one_div] using (hupper n).le)
  have hmiddle := integral_mono_ae hli hui hle
  have hEq : (∫ x, l x ∂μ) = ∫ x, u x ∂μ :=
    le_antisymm hmiddle (hJupper.trans hJlower)
  have hae : l =ᵐ[μ] u := (integral_eq_iff_of_ae_le hli hui hle).mp hEq
  have hlf : l =ᵐ[μ] f := by
    filter_upwards [hae,ae_restrict_mem (μ := volume) measurableSet_Ioc] with x he hx
    exact le_antisymm (hsand x hx).1 ((hsand x hx).2.trans_eq he.symm)
  have hfi : Integrable f μ := hli.congr hlf
  refine ⟨?_,?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hfi
  · rw [intervalIntegral.integral_of_le hab,← integral_congr_ae hlf]
    exact le_antisymm hJlower (hmiddle.trans hJupper)

-- Real and imaginary components: the same bridge, not a new definition
-- of Riemann integrability.
theorem complex_darboux_interval_bridge (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ)
    (hf : CDIntegrable a b f) :
    IntervalIntegrable f volume a b ∧ CDIntegral a b f = ∫ x in a..b, f x := by
  obtain ⟨hr,her⟩ := darboux_interval_bridge a b hab (fun x => (f x).re) hf.1
  obtain ⟨hi,hei⟩ := darboux_interval_bridge a b hab (fun x => (f x).im) hf.2
  have hre : IntervalIntegrable (fun x => ((f x).re : ℂ)) volume a b := by
    exact ⟨hr.1.ofReal, hr.2.ofReal⟩
  have him : IntervalIntegrable (fun x => ((f x).im : ℂ)*Complex.I) volume a b := by
    exact (show IntervalIntegrable (fun x => ((f x).im : ℂ)) volume a b from ⟨hi.1.ofReal,hi.2.ofReal⟩).mul_const Complex.I
  have heq : (fun x => ((f x).re : ℂ)+((f x).im : ℂ)*Complex.I) = f := by
    funext x
    exact Complex.re_add_im (f x)
  refine ⟨heq ▸ hre.add him,?_⟩
  unfold CDIntegral
  rw [her,hei]
  calc
    _ = (∫ x in a..b, ((f x).re : ℂ)) +
        ∫ x in a..b, ((f x).im : ℂ)*Complex.I := by
      rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,
        intervalIntegral.integral_ofReal]
    _ = ∫ x in a..b, (((f x).re : ℂ)+((f x).im : ℂ)*Complex.I) :=
      (intervalIntegral.integral_add hre him).symm
    _ = ∫ x in a..b, f x := by
      exact congrArg (fun g : ℝ → ℂ => ∫ x in a..b, g x) heq



-- A common refinement is constructed from the finite union of partition points.
def DNodes {a b : ℝ} (P : DPartition a b) : Finset ℝ :=
  (Finset.range (P.n+1)).image P.point

theorem dnodes_mem {a b : ℝ} (P : DPartition a b) {i : ℕ} (hi : i ≤ P.n) :
    P.point i ∈ DNodes P := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩

theorem dnodes_bounds {a b : ℝ} (P : DPartition a b) {x : ℝ} (hx : x ∈ DNodes P) :
    x ∈ Icc a b := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  constructor
  · have h := P.mono (Nat.zero_le i)
    simpa only [P.first] using h
  · have h := P.mono (show i ≤ P.n by have := Finset.mem_range.mp hi; omega)
    simpa only [P.last] using h


theorem dpartition_of_nodes (a b : ℝ) (S : Finset ℝ)
    (ha : a ∈ S) (hb : b ∈ S) (hS : ∀ x ∈ S, x ∈ Icc a b) :
    ∃ P : DPartition a b, DNodes P = S := by
  classical
  have hcard : 0 < S.card := Finset.card_pos.mpr ⟨a,ha⟩
  let n := S.card-1
  let E := S.orderEmbOfFin (show S.card = n+1 by dsimp [n]; omega)
  let p (i : ℕ) : ℝ := E ⟨min i n,by omega⟩
  have hmono : Monotone p := by
    intro i j hij
    exact E.monotone (show min i n ≤ min j n from min_le_min_right n hij)
  have hstrict (i : ℕ) (hi : i < n) : p i < p (i+1) := by
    apply E.strictMono
    change min i n < min (i+1) n
    omega
  have hmem (i : ℕ) : p i ∈ S := S.orderEmbOfFin_mem _ _
  have hsurj (x : ℝ) (hx : x ∈ S) : ∃ i ≤ n, p i = x := by
    have h : x ∈ Set.range E := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨i,hi⟩ := h
    refine ⟨i.val,by omega,?_⟩
    simpa [p,min_eq_left (show i.val ≤ n by omega)] using hi
  have hfirst : p 0 = a := by
    obtain ⟨i,hi,he⟩ := hsurj a ha
    exact le_antisymm (he ▸ hmono (Nat.zero_le i)) (hS _ (hmem 0)).1
  have hlast : p n = b := by
    obtain ⟨i,hi,he⟩ := hsurj b hb
    exact le_antisymm (hS _ (hmem n)).2 (he ▸ hmono hi)
  let P : DPartition a b := ⟨n,p,hmono,hfirst,hlast,hstrict⟩
  refine ⟨P,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hmem i
  · intro hx
    obtain ⟨i,hi,he⟩ := hsurj x hx
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by change i < n+1; omega),he⟩

theorem dpart_common_refinement {a b : ℝ} (P Q : DPartition a b) :
    ∃ R : DPartition a b, DNodes P ⊆ DNodes R ∧ DNodes Q ⊆ DNodes R := by
  classical
  let S := DNodes P ∪ DNodes Q
  have ha : a ∈ S := by
    rw [← P.first]
    exact Finset.mem_union_left _ (dnodes_mem P (Nat.zero_le _))
  have hb : b ∈ S := by
    rw [← P.last]
    exact Finset.mem_union_left _ (dnodes_mem P le_rfl)
  obtain ⟨R,hR⟩ := dpartition_of_nodes a b S ha hb (by
    intro x hx
    rcases Finset.mem_union.mp hx with hp | hq
    · exact dnodes_bounds P hp
    · exact dnodes_bounds Q hq)
  refine ⟨R,?_,?_⟩
  · rw [hR]; exact Finset.subset_union_left
  · rw [hR]; exact Finset.subset_union_right

-- Every closed cell of the refinement lies in a closed cell of the old
-- partition. The right endpoint belongs to a unique old half-open cell.
theorem dpart_refinement_cell {a b : ℝ} (P R : DPartition a b)
    (href : DNodes P ⊆ DNodes R) (i : ℕ) (hi : i < R.n) :
    ∃ j < P.n, Icc (R.point i) (R.point (i+1)) ⊆ Icc (P.point j) (P.point (j+1)) := by
  have hright : R.point (i+1) ∈ Ioc a b := by
    apply dpart_cell_subset_Ioc R i hi
    exact ⟨R.strict_step i hi,le_rfl⟩
  obtain ⟨j,hj,hxj⟩ := dpart_cell_exists P _ hright
  have hleft : P.point j ≤ R.point i := by
    by_contra hn
    have hlt : R.point i < P.point j := lt_of_not_ge hn
    have hnode := href (dnodes_mem P hj.le)
    obtain ⟨k,hk,hke⟩ := Finset.mem_image.mp hnode
    have hki : i < k := by
      by_contra hn'
      have h := R.mono (le_of_not_gt hn')
      rw [hke] at h
      exact (not_le_of_gt hlt) h
    have hik : k < i+1 := by
      by_contra hn'
      have h := R.mono (le_of_not_gt hn')
      rw [hke] at h
      exact (not_le_of_gt hxj.1) h
    omega
  exact ⟨j,hj,fun x hx => ⟨hleft.trans hx.1,hx.2.trans hxj.2⟩⟩

theorem dlocal_mono_interval (f : ℝ → ℝ) (l u l' u' M : ℝ)
    (hlu : l ≤ u) (hlu' : l' ≤ u')
    (hsub : Icc l' u' ⊆ Icc l u)
    (hf : ∀ x ∈ Icc l u, |f x| ≤ M) :
    DLocal false f l u ≤ DLocal false f l' u' ∧
      DLocal true f l' u' ≤ DLocal true f l u := by
  have h₁ : (f '' Icc l u).Nonempty := ⟨f l,⟨l,⟨le_rfl,hlu⟩,rfl⟩⟩
  have h₂ : (f '' Icc l' u').Nonempty := ⟨f l',⟨l',⟨le_rfl,hlu'⟩,rfl⟩⟩
  obtain ⟨hlo,hup⟩ := dlocal_image_bounded f l u M hf
  change sInf (f '' Icc l u) ≤ sInf (f '' Icc l' u') ∧
    sSup (f '' Icc l' u') ≤ sSup (f '' Icc l u)
  exact ⟨le_csInf h₂ (by rintro y ⟨x,hx,rfl⟩; exact csInf_le hlo ⟨x,hsub hx,rfl⟩),
    csSup_le h₂ (by rintro y ⟨x,hx,rfl⟩; exact le_csSup hup ⟨x,hsub hx,rfl⟩)⟩

theorem dsum_refinement {a b : ℝ} (f : ℝ → ℝ) (hf : DBounded a b f)
    (P R : DPartition a b) (href : DNodes P ⊆ DNodes R) :
    DSum false f P ≤ DSum false f R ∧ DSum true f R ≤ DSum true f P := by
  obtain ⟨M,hM,hfM⟩ := hf
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hpoint (x : ℝ) (hx : x ∈ Ioc a b) :
      DStep false f P x ≤ DStep false f R x ∧ DStep true f R x ≤ DStep true f P x := by
    obtain ⟨i,hi,hxi⟩ := dpart_cell_exists R x hx
    obtain ⟨j,hj,hsub⟩ := dpart_refinement_cell P R href i hi
    have hright : R.point (i+1) ≤ P.point (j+1) :=
      (hsub ⟨R.mono (by omega),le_rfl⟩).2
    have hleft : P.point j ≤ R.point i :=
      (hsub ⟨le_rfl,R.mono (by omega)⟩).1
    have hxj : x ∈ Ioc (P.point j) (P.point (j+1)) :=
      ⟨hleft.trans_lt hxi.1,hxi.2.trans hright⟩
    rw [dstep_on_cell false f P j hj x hxj,dstep_on_cell false f R i hi x hxi,
      dstep_on_cell true f R i hi x hxi,dstep_on_cell true f P j hj x hxj]
    exact dlocal_mono_interval f _ _ _ _ M (P.mono (by omega)) (R.mono (by omega)) hsub
      (fun y hy => hfM y (dpart_interval_subset P hj hy))
  have h1 : DStep false f P ≤ᵐ[μ] DStep false f R := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact (hpoint x hx).1
  have h2 : DStep true f R ≤ᵐ[μ] DStep true f P := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact (hpoint x hx).2
  have h1' := integral_mono_ae (dstep_integrable false f P ⟨M,hM,hfM⟩) (dstep_integrable false f R ⟨M,hM,hfM⟩) h1
  have h2' := integral_mono_ae (dstep_integrable true f R ⟨M,hM,hfM⟩) (dstep_integrable true f P ⟨M,hM,hfM⟩) h2
  rw [dstep_integral false f P ⟨M,hM,hfM⟩,dstep_integral false f R ⟨M,hM,hfM⟩] at h1'
  rw [dstep_integral true f R ⟨M,hM,hfM⟩,dstep_integral true f P ⟨M,hM,hfM⟩] at h2'
  exact ⟨h1',h2'⟩

theorem dsum_lower_le_upper {a b : ℝ} (f : ℝ → ℝ) (hf : DBounded a b f)
    (P Q : DPartition a b) : DSum false f P ≤ DSum true f Q := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have h : DStep false f P ≤ᵐ[μ] DStep true f Q := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact (dstep_sandwich f P Q hf x hx).1.trans (dstep_sandwich f P Q hf x hx).2
  have ht := integral_mono_ae (dstep_integrable false f P hf) (dstep_integrable true f Q hf) h
  rwa [dstep_integral false f P hf,dstep_integral true f Q hf] at ht

theorem dintegral_lower_le_upper (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : DBounded a b f) :
    DIntegral a b false f ≤ DIntegral a b true f := by
  haveI : Nonempty (DPartition a b) := dpart_nonempty hab
  change sSup (Set.range (DSum (a:=a) (b:=b) false f)) ≤
    sInf (Set.range (DSum (a:=a) (b:=b) true f))
  apply csSup_le (Set.range_nonempty _)
  rintro y ⟨P,rfl⟩
  apply le_csInf (Set.range_nonempty _)
  rintro z ⟨Q,rfl⟩
  exact dsum_lower_le_upper f hf P Q

theorem dgap_criterion (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : DBounded a b f) :
    DIntegrable a b f ↔ ∀ ε : ℝ, 0 < ε → ∃ P : DPartition a b,
      DSum true f P-DSum false f P < ε := by
  classical
  haveI : Nonempty (DPartition a b) := dpart_nonempty hab
  constructor
  · intro hi ε hε
    let J := DIntegral a b false f
    have hlo : J-ε/2 < sSup (Set.range (DSum (a:=a) (b:=b) false f)) := by
      change J-ε/2 < J; linarith
    have hup : sInf (Set.range (DSum (a:=a) (b:=b) true f)) < J+ε/2 := by
      change DIntegral a b true f < J+ε/2
      rw [← hi.2]; change J < J+ε/2; linarith
    obtain ⟨_,⟨P,rfl⟩,hP⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlo
    obtain ⟨_,⟨Q,rfl⟩,hQ⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hup
    obtain ⟨R,hRP,hRQ⟩ := dpart_common_refinement P Q
    have hl := (dsum_refinement f hf P R hRP).1
    have hu := (dsum_refinement f hf Q R hRQ).2
    exact ⟨R,by linarith⟩
  · intro h
    refine ⟨hf,le_antisymm (dintegral_lower_le_upper a b hab f hf) ?_⟩
    by_contra! hlt
    obtain ⟨P,hP⟩ := h (DIntegral a b true f-DIntegral a b false f) (by linarith)
    have hlo : DSum false f P ≤ DIntegral a b false f :=
      le_csSup (dintegral_range_bounded false f hf).2 ⟨P,rfl⟩
    have hup : DIntegral a b true f ≤ DSum true f P :=
      csInf_le (dintegral_range_bounded true f hf).1 ⟨P,rfl⟩
    linarith



-- Oscillation estimates on closed cells. These supply the original
-- Riemann integrability hypotheses for operations on integrable functions.
def DOsc (f : ℝ → ℝ) (l u : ℝ) : ℝ :=
  DLocal true f l u - DLocal false f l u

theorem dlocal_diff_le_osc (f : ℝ → ℝ) (l u M : ℝ)
    (hf : ∀ x ∈ Icc l u, |f x| ≤ M)
    (x y : ℝ) (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    |f x-f y| ≤ DOsc f l u := by
  obtain ⟨hlo,hup⟩ := dlocal_image_bounded f l u M hf
  have hxlo := csInf_le hlo (show f x ∈ f '' Icc l u from ⟨x,hx,rfl⟩)
  have hxup := le_csSup hup (show f x ∈ f '' Icc l u from ⟨x,hx,rfl⟩)
  have hylo := csInf_le hlo (show f y ∈ f '' Icc l u from ⟨y,hy,rfl⟩)
  have hyup := le_csSup hup (show f y ∈ f '' Icc l u from ⟨y,hy,rfl⟩)
  change |f x-f y| ≤ sSup (f '' Icc l u)-sInf (f '' Icc l u)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem dosc_le_of_pair_bound (f : ℝ → ℝ) (l u C M : ℝ)
    (hlu : l ≤ u) (hf : ∀ x ∈ Icc l u, |f x| ≤ M)
    (h : ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, |f x-f y| ≤ C) :
    DOsc f l u ≤ C := by
  have hn : (f '' Icc l u).Nonempty := ⟨f l,⟨l,⟨le_rfl,hlu⟩,rfl⟩⟩
  have hh : sSup (f '' Icc l u)-C ≤ sInf (f '' Icc l u) := by
    apply le_csInf hn
    rintro _ ⟨y,hy,rfl⟩
    have hxy : sSup (f '' Icc l u) ≤ f y+C := by
      apply csSup_le hn
      rintro _ ⟨x,hx,rfl⟩
      have hb := (abs_le.mp (h x hx y hy)).2
      linarith
    linarith
  change sSup (f '' Icc l u)-sInf (f '' Icc l u) ≤ C
  linarith

theorem dsum_gap_eq_osc {a b : ℝ} (f : ℝ → ℝ) (P : DPartition a b) :
    DSum true f P-DSum false f P =
      ∑ i ∈ Finset.range P.n, DOsc f (P.point i) (P.point (i+1))*DPartWidth P i := by
  unfold DSum DOsc
  simp only [sub_mul,Finset.sum_sub_distrib]

theorem dintegrable_of_pairwise_bound (a b : ℝ) (hab : a ≤ b)
    (f g h : ℝ → ℝ) (hf : DIntegrable a b f) (hg : DIntegrable a b g)
    (hh : DBounded a b h)
    (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |h x-h y| ≤ |f x-f y|+|g x-g y|) :
    DIntegrable a b h := by
  obtain ⟨M,hM,hMf⟩ := hf.1
  obtain ⟨N,hN,hNg⟩ := hg.1
  obtain ⟨L,hL,hLh⟩ := hh
  apply (dgap_criterion a b hab h ⟨L,hL,hLh⟩).2
  intro ε hε
  obtain ⟨P,hP⟩ := (dgap_criterion a b hab f hf.1).1 hf (ε/2) (by linarith)
  obtain ⟨Q,hQ⟩ := (dgap_criterion a b hab g hg.1).1 hg (ε/2) (by linarith)
  obtain ⟨R,hRP,hRQ⟩ := dpart_common_refinement P Q
  have hfR : DSum true f R-DSum false f R < ε/2 := by
    have h := dsum_refinement f hf.1 P R hRP
    linarith [h.1,h.2]
  have hgR : DSum true g R-DSum false g R < ε/2 := by
    have h := dsum_refinement g hg.1 Q R hRQ
    linarith [h.1,h.2]
  have hR : DSum true h R-DSum false h R ≤
      (DSum true f R-DSum false f R)+(DSum true g R-DSum false g R) := by
    rw [dsum_gap_eq_osc h R,dsum_gap_eq_osc f R,dsum_gap_eq_osc g R,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hsub := dpart_interval_subset R (Finset.mem_range.mp hi)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (dpart_width_nonneg R i)
    apply dosc_le_of_pair_bound h _ _ _ L (R.mono (by omega)) (fun x hx => hLh x (hsub hx))
    intro x hx y hy
    exact (hLip x (hsub hx) y (hsub hy)).trans
      (add_le_add (dlocal_diff_le_osc f _ _ M (fun t ht => hMf t (hsub ht)) x y hx hy)
        (dlocal_diff_le_osc g _ _ N (fun t ht => hNg t (hsub ht)) x y hx hy))
  exact ⟨R,by linarith⟩

theorem dintegrable_const (a b : ℝ) (hab : a ≤ b) (r : ℝ) :
    DIntegrable a b (fun _ => r) := by
  have hb : DBounded a b (fun _ => r) := ⟨|r|,abs_nonneg _,fun _ _ => le_rfl⟩
  apply (dgap_criterion a b hab _ hb).2
  intro ε hε
  obtain ⟨P⟩ := dpart_nonempty hab
  refine ⟨P,?_⟩
  rw [dsum_gap_eq_osc]
  have hzero : (∑ i ∈ Finset.range P.n,
      DOsc (fun _ => r) (P.point i) (P.point (i+1))*DPartWidth P i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    apply mul_nonpos_of_nonpos_of_nonneg _ (dpart_width_nonneg P i)
    apply dosc_le_of_pair_bound _ _ _ 0 |r| (P.mono (by omega))
    · intro x hx; exact le_rfl
    · intro x hx y hy; simp
  exact hzero.trans_lt hε

theorem dintegrable_add (a b : ℝ) (hab : a ≤ b) (f g : ℝ → ℝ)
    (hf : DIntegrable a b f) (hg : DIntegrable a b g) :
    DIntegrable a b (fun x => f x+g x) := by
  obtain ⟨M,hM,hfM⟩ := hf.1
  obtain ⟨N,hN,hgN⟩ := hg.1
  apply dintegrable_of_pairwise_bound a b hab f g (fun x => f x+g x) hf hg
  · exact ⟨M+N,add_nonneg hM hN,fun x hx => (abs_add_le _ _).trans (add_le_add (hfM x hx) (hgN x hx))⟩
  · intro x hx y hy
    have h := abs_add_le (f x-f y) (g x-g y)
    rw [show f x-f y+(g x-g y)=f x+g x-(f y+g y) by ring] at h
    exact h

theorem cdintegrable_add (a b : ℝ) (hab : a ≤ b) (f g : ℝ → ℂ)
    (hf : CDIntegrable a b f) (hg : CDIntegrable a b g) :
    CDIntegrable a b (fun x => f x+g x) := by
  constructor
  · simpa only [Complex.add_re] using dintegrable_add a b hab _ _ hf.1 hg.1
  · simpa only [Complex.add_im] using dintegrable_add a b hab _ _ hf.2 hg.2

theorem cdintegral_add (a b : ℝ) (hab : a ≤ b) (f g : ℝ → ℂ)
    (hf : CDIntegrable a b f) (hg : CDIntegrable a b g) :
    CDIntegral a b (fun x => f x+g x) = CDIntegral a b f+CDIntegral a b g := by
  obtain ⟨hfi,hfe⟩ := complex_darboux_interval_bridge a b hab f hf
  obtain ⟨hgi,hge⟩ := complex_darboux_interval_bridge a b hab g hg
  rw [(complex_darboux_interval_bridge a b hab _ (cdintegrable_add a b hab f g hf hg)).2,
    hfe,hge,intervalIntegral.integral_add hfi hgi]

theorem cdintegrable_zero (a b : ℝ) (hab : a ≤ b) :
    CDIntegrable a b (fun _ => (0 : ℂ)) := by
  constructor <;> simpa using dintegrable_const a b hab 0

theorem cdintegral_zero (a b : ℝ) (hab : a ≤ b) :
    CDIntegral a b (fun _ => (0 : ℂ)) = 0 := by
  rw [(complex_darboux_interval_bridge a b hab _ (cdintegrable_zero a b hab)).2]
  simp

-- P-5.3: modulus is Riemann integrable, not merely Lebesgue integrable.
theorem cdintegrable_norm (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ)
    (hf : CDIntegrable a b f) :
    DIntegrable a b (fun x => ‖f x‖) := by
  obtain ⟨M,hM,hfM⟩ := hf.1.1
  obtain ⟨N,hN,hfN⟩ := hf.2.1
  have norm_bound (z : ℂ) : ‖z‖ ≤ |z.re|+|z.im| := by
    calc
      ‖z‖ = ‖(z.re : ℂ)+(z.im : ℂ)*Complex.I‖ := congrArg norm (Complex.re_add_im z).symm
      _ ≤ ‖(z.re : ℂ)‖+‖(z.im : ℂ)*Complex.I‖ := norm_add_le _ _
      _ = |z.re|+|z.im| := by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  apply dintegrable_of_pairwise_bound a b hab (fun x => (f x).re) (fun x => (f x).im)
    (fun x => ‖f x‖) hf.1 hf.2
  · refine ⟨M+N,add_nonneg hM hN,fun x hx => ?_⟩
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (norm_bound (f x)).trans (add_le_add (hfM x hx) (hfN x hx))
  · intro x hx y hy
    calc
      |‖f x‖-‖f y‖| ≤ ‖f x-f y‖ := abs_norm_sub_norm_le _ _
      _ ≤ |(f x).re-(f y).re|+|(f x).im-(f y).im| := by
        simpa only [Complex.sub_re,Complex.sub_im] using norm_bound (f x-f y)

theorem p5_3_darboux_norm (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ)
    (hf : CDIntegrable a b f) :
    DIntegrable a b (fun x => ‖f x‖) ∧
      ‖CDIntegral a b f‖ ≤ DIntegral a b false (fun x => ‖f x‖) := by
  have hn := cdintegrable_norm a b hab f hf
  refine ⟨hn,?_⟩
  rw [(complex_darboux_interval_bridge a b hab f hf).2,
    (darboux_interval_bridge a b hab _ hn).2]
  exact intervalIntegral.norm_integral_le_integral_norm (f := f) hab

-- C-6.3: ordered partial sums, with finite additivity proved above.
theorem cdintegral_partial_sum (a b : ℝ) (hab : a ≤ b) (f : ℕ → ℝ → ℂ)
    (hf : ∀ n, CDIntegrable a b (f n)) (N : ℕ) :
    CDIntegrable a b (FunctionPartialSums f N) ∧
      CDIntegral a b (FunctionPartialSums f N) = ∑ n ∈ Finset.range N, CDIntegral a b (f n) := by
  induction N with
  | zero =>
    have h : FunctionPartialSums f 0 = fun _ => (0 : ℂ) := by funext x; simp [FunctionPartialSums]
    rw [h,cdintegral_zero a b hab]
    exact ⟨cdintegrable_zero a b hab,by simp⟩
  | succ N ih =>
    have h : FunctionPartialSums f (N+1) = fun x => FunctionPartialSums f N x+f N x := by
      funext x
      simp only [FunctionPartialSums,Finset.sum_range_succ]
    rw [h,cdintegral_add a b hab _ _ ih.1 (hf N),ih.2,Finset.sum_range_succ]
    exact ⟨cdintegrable_add a b hab _ _ ih.1 (hf N),rfl⟩

theorem c6_3_darboux_integral (a b : ℝ) (hab : a ≤ b) (f : ℕ → ℝ → ℂ) (g : ℝ → ℂ)
    (hf : ∀ n, CDIntegrable a b (f n))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc a b,
      ‖FunctionPartialSums f n x-g x‖ < ε) :
    CDIntegrable a b g ∧ Tendsto (fun N => ∑ n ∈ Finset.range N, CDIntegral a b (f n))
      atTop (𝓝 (CDIntegral a b g)) := by
  obtain ⟨hg,ht⟩ := c6_3_darboux_partial_sum_limit a b hab f g
    (fun N => (cdintegral_partial_sum a b hab f hf N).1) hu
  exact ⟨hg,ht.congr (fun N => (cdintegral_partial_sum a b hab f hf N).2)⟩

-- Real-valued statement separately, using the same gap criterion.
theorem dintegral_add (a b : ℝ) (hab : a ≤ b) (f g : ℝ → ℝ)
    (hf : DIntegrable a b f) (hg : DIntegrable a b g) :
    DIntegral a b false (fun x => f x+g x) =
      DIntegral a b false f+DIntegral a b false g := by
  obtain ⟨hfi,hfe⟩ := darboux_interval_bridge a b hab f hf
  obtain ⟨hgi,hge⟩ := darboux_interval_bridge a b hab g hg
  rw [(darboux_interval_bridge a b hab _ (dintegrable_add a b hab f g hf hg)).2,
    hfe,hge,intervalIntegral.integral_add hfi hgi]

theorem dintegral_real_zero (a b : ℝ) (hab : a ≤ b) :
    DIntegral a b false (fun _ => (0 : ℝ)) = 0 := by
  rw [(darboux_interval_bridge a b hab _ (dintegrable_const a b hab 0)).2]
  simp

theorem dintegral_partial_sum (a b : ℝ) (hab : a ≤ b) (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, DIntegrable a b (f n)) (N : ℕ) :
    DIntegrable a b (FunctionPartialSums f N) ∧
      DIntegral a b false (FunctionPartialSums f N) =
        ∑ n ∈ Finset.range N, DIntegral a b false (f n) := by
  induction N with
  | zero =>
    have h : FunctionPartialSums f 0 = fun _ => (0 : ℝ) := by funext x; simp [FunctionPartialSums]
    rw [h,dintegral_real_zero a b hab]
    exact ⟨dintegrable_const a b hab 0,by simp⟩
  | succ N ih =>
    have h : FunctionPartialSums f (N+1) = fun x => FunctionPartialSums f N x+f N x := by
      funext x; simp only [FunctionPartialSums,Finset.sum_range_succ]
    rw [h,dintegral_add a b hab _ _ ih.1 (hf N),ih.2,Finset.sum_range_succ]
    exact ⟨dintegrable_add a b hab _ _ ih.1 (hf N),rfl⟩

theorem c6_3_real_darboux_integral (a b : ℝ) (hab : a ≤ b) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ n, DIntegrable a b (f n))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc a b,
      |FunctionPartialSums f n x-g x| < ε) :
    DIntegrable a b g ∧ Tendsto (fun N => ∑ n ∈ Finset.range N, DIntegral a b false (f n))
      atTop (𝓝 (DIntegral a b false g)) := by
  obtain ⟨hg,ht⟩ := t5_1_darboux a b hab (FunctionPartialSums f) g
    (fun N => (dintegral_partial_sum a b hab f hf N).1) hu
  exact ⟨hg,ht.congr (fun N => (dintegral_partial_sum a b hab f hf N).2)⟩


theorem dintegrable_of_weighted_pairwise_bound (a b : ℝ) (hab : a ≤ b)
    (f g h : ℝ → ℝ) (hf : DIntegrable a b f) (hg : DIntegrable a b g)
    (hh : DBounded a b h) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |h x-h y| ≤ A*|f x-f y|+B*|g x-g y|) :
    DIntegrable a b h := by
  obtain ⟨M,hM,hMf⟩ := hf.1
  obtain ⟨N,hN,hNg⟩ := hg.1
  obtain ⟨L,hL,hLh⟩ := hh
  apply (dgap_criterion a b hab h ⟨L,hL,hLh⟩).2
  intro ε hε
  let d := ε/(2*(A+B+1))
  have hd : 0 < d := div_pos hε (by linarith)
  obtain ⟨P,hP⟩ := (dgap_criterion a b hab f hf.1).1 hf d hd
  obtain ⟨Q,hQ⟩ := (dgap_criterion a b hab g hg.1).1 hg d hd
  obtain ⟨R,hRP,hRQ⟩ := dpart_common_refinement P Q
  have hfR : DSum true f R-DSum false f R < d := by
    have h := dsum_refinement f hf.1 P R hRP
    linarith [h.1,h.2]
  have hgR : DSum true g R-DSum false g R < d := by
    have h := dsum_refinement g hg.1 Q R hRQ
    linarith [h.1,h.2]
  have hR : DSum true h R-DSum false h R ≤
      A*(DSum true f R-DSum false f R)+B*(DSum true g R-DSum false g R) := by
    rw [dsum_gap_eq_osc h R,dsum_gap_eq_osc f R,dsum_gap_eq_osc g R,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hsub := dpart_interval_subset R (Finset.mem_range.mp hi)
    rw [← mul_assoc,← mul_assoc,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (dpart_width_nonneg R i)
    apply dosc_le_of_pair_bound h _ _ _ L (R.mono (by omega)) (fun x hx => hLh x (hsub hx))
    intro x hx y hy
    exact (hLip x (hsub hx) y (hsub hy)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (dlocal_diff_le_osc f _ _ M (fun t ht => hMf t (hsub ht)) x y hx hy) hA)
        (mul_le_mul_of_nonneg_left (dlocal_diff_le_osc g _ _ N (fun t ht => hNg t (hsub ht)) x y hx hy) hB))
  have hmul1 := mul_le_mul_of_nonneg_left hfR.le hA
  have hmul2 := mul_le_mul_of_nonneg_left hgR.le hB
  have hdeq : d*(2*(A+B+1)) = ε := by dsimp [d]; field_simp
  exact ⟨R,by nlinarith⟩


theorem dintegrable_mul (a b : ℝ) (hab : a ≤ b) (f g : ℝ → ℝ)
    (hf : DIntegrable a b f) (hg : DIntegrable a b g) :
    DIntegrable a b (fun x => f x*g x) := by
  obtain ⟨M,hM,hfM⟩ := hf.1
  obtain ⟨N,hN,hgN⟩ := hg.1
  refine dintegrable_of_weighted_pairwise_bound a b hab f g (fun x => f x*g x)
    hf hg ?_ N M hN hM ?_
  · refine ⟨M*N,mul_nonneg hM hN,fun x hx => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hfM x hx) (hgN x hx) (abs_nonneg _) hM
  · intro x hx y hy
    have he : f x*g x-f y*g y = (f x-f y)*g x+f y*(g x-g y) := by ring
    rw [he]
    calc
      _ ≤ |(f x-f y)*g x|+|f y*(g x-g y)| := abs_add_le _ _
      _ ≤ N*|f x-f y|+M*|g x-g y| := by
        rw [abs_mul,abs_mul,mul_comm N]
        exact add_le_add (mul_le_mul_of_nonneg_left (hgN x hx) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hfM y hy) (abs_nonneg _))

theorem dintegrable_neg (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : DIntegrable a b f) : DIntegrable a b (fun x => -f x) := by
  obtain ⟨M,hM,h⟩ := hf.1
  refine ⟨⟨M,hM,fun x hx => by simpa using h x hx⟩,?_⟩
  rw [dintegral_neg a b hab false f hf.1,dintegral_neg a b hab true f hf.1]
  simpa using congrArg Neg.neg hf.2.symm

theorem cdintegrable_mul (a b : ℝ) (hab : a ≤ b) (f g : ℝ → ℂ)
    (hf : CDIntegrable a b f) (hg : CDIntegrable a b g) :
    CDIntegrable a b (fun x => f x*g x) := by
  constructor
  · simpa only [Complex.mul_re,sub_eq_add_neg] using
      dintegrable_add a b hab _ _
        (dintegrable_mul a b hab _ _ hf.1 hg.1)
        (dintegrable_neg a b hab _ (dintegrable_mul a b hab _ _ hf.2 hg.2))
  · simpa only [Complex.mul_im] using
      dintegrable_add a b hab _ _
        (dintegrable_mul a b hab _ _ hf.1 hg.2)
        (dintegrable_mul a b hab _ _ hf.2 hg.1)

theorem cdintegrable_conj (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ)
    (hf : CDIntegrable a b f) :
    CDIntegrable a b (fun x => star (f x)) := by
  constructor
  · simpa only [Complex.star_def,Complex.conj_re] using hf.1
  · simpa only [Complex.star_def,Complex.conj_im] using dintegrable_neg a b hab _ hf.2

theorem dintegrable_continuousOn (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) : DIntegrable a b f := by
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hf.abs
  have hb : DBounded a b f := ⟨max M 0,le_max_right _ _,
    fun x hx => (hM ⟨x,hx,rfl⟩).trans (le_max_left _ _)⟩
  apply (dgap_criterion a b hab f hb).2
  intro ε hε
  by_cases he : a=b
  · subst b
    let P : DPartition a a := ⟨0,fun _ => a,fun _ _ _ => le_rfl,rfl,rfl,
      fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
    exact ⟨P,by simpa [DSum,P] using hε⟩
  have hab' : a < b := lt_of_le_of_ne hab he
  let η := ε/(b-a+1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  obtain ⟨m,hm⟩ := exists_nat_gt ((b-a)/δ)
  let n := m+1
  have hn : 0 < n := by dsimp [n]; omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hstep : (b-a)/(n : ℝ) < δ := by
    apply (div_lt_iff₀ hnR).2
    have hh := (div_lt_iff₀ hδ).1 hm
    have hnM : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by dsimp [n]; omega)
    nlinarith
  let p (i : ℕ) := a+(b-a)*((min i n : ℕ) : ℝ)/(n : ℝ)
  have hmono : Monotone p := by
    intro i j hij
    dsimp [p]
    have h : ((min i n : ℕ) : ℝ) ≤ ((min j n : ℕ) : ℝ) := by exact_mod_cast min_le_min_right n hij
    exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab)) hnR.le) _
  have hfirst : p 0=a := by simp [p]
  have hlast : p n=b := by dsimp [p]; rw [min_self]; field_simp; ring
  have hwidth (i : ℕ) (hi : i<n) : p (i+1)-p i=(b-a)/(n : ℝ) := by
    dsimp [p]
    rw [min_eq_left hi.le,min_eq_left (show i+1 ≤ n by omega),Nat.cast_add,Nat.cast_one]
    ring
  have hstrict (i : ℕ) (hi : i<n) : p i < p (i+1) := by
    have hh := hwidth i hi
    have hp := div_pos (sub_pos.mpr hab') hnR
    linarith
  let P : DPartition a b := ⟨n,p,hmono,hfirst,hlast,hstrict⟩
  refine ⟨P,?_⟩
  obtain ⟨L,hL,hLf⟩ := hb
  rw [dsum_gap_eq_osc]
  have hest : (∑ i ∈ Finset.range P.n,
      DOsc f (P.point i) (P.point (i+1))*DPartWidth P i) ≤ η*(b-a) := by
    rw [← dpart_sum_width P,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i<n := Finset.mem_range.mp hi
    have hs := dpart_interval_subset P hi'
    apply mul_le_mul_of_nonneg_right _ (dpart_width_nonneg P i)
    apply dosc_le_of_pair_bound f _ _ η L (P.mono (by omega)) (fun x hx => hLf x (hs hx))
    intro x hx y hy
    have hdist : dist x y < δ := by
      rw [Real.dist_eq]
      apply lt_of_le_of_lt _ hstep
      have h1 := hwidth i hi'
      exact abs_le.mpr ⟨by dsimp [P] at hx hy; linarith [hx.1,hy.2],
        by dsimp [P] at hx hy; linarith [hx.2,hy.1]⟩
    have hh := huc x (hs hx) y (hs hy) hdist
    simpa only [Real.dist_eq] using hh.le
  have hηeq : η*(b-a+1)=ε := by dsimp [η]; field_simp
  exact hest.trans_lt (by linarith)

theorem cdintegrable_continuousOn (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc a b)) : CDIntegrable a b f :=
  ⟨dintegrable_continuousOn a b hab _ (Complex.continuous_re.comp_continuousOn hf),
    dintegrable_continuousOn a b hab _ (Complex.continuous_im.comp_continuousOn hf)⟩

-- Common bridge for square-integrable Fourier functions, including bounded
-- Riemann integrable functions whose values at isolated points are arbitrary.
theorem cdintegrable_memLp (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ)
    (hf : CDIntegrable a b f) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (Ioc a b)) := by
  letI : IsFiniteMeasure (volume.restrict (Ioc a b)) := dvolume_finite a b
  have hfi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
    (complex_darboux_interval_bridge a b hab f hf).1
  obtain ⟨M,hM,hfM⟩ := hf.1.1
  obtain ⟨N,hN,hfN⟩ := hf.2.1
  apply MemLp.of_bound hfi.aestronglyMeasurable (M+N)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  have h : x ∈ Icc a b := ⟨hx.1.le,hx.2⟩
  calc
    ‖f x‖ = ‖((f x).re : ℂ)+((f x).im : ℂ)*Complex.I‖ :=
      congrArg norm (Complex.re_add_im (f x)).symm
    _ ≤ ‖((f x).re : ℂ)‖+‖((f x).im : ℂ)*Complex.I‖ := norm_add_le _ _
    _ = |(f x).re|+|(f x).im| := by
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    _ ≤ M+N := add_le_add (hfM x h) (hfN x h)

def FourierPeriod : ℝ := 2*Real.pi

theorem fourier_interval_nonempty : -Real.pi < Real.pi := by linarith [Real.pi_pos]

theorem fourier_monomial_D (k : ℤ) :
    CDIntegrable (-Real.pi) Real.pi (fun x => Complex.exp ((k : ℂ)*x*Complex.I)) := by
  apply cdintegrable_continuousOn _ _ fourier_interval_nonempty.le
  fun_prop

theorem fourier_coeff_bridge (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f) (k : ℤ) :
    FourierCoeffD f k = AddCircle.fourierCoeffOn fourier_interval_nonempty f k := by
  have hm : CDIntegrable (-Real.pi) Real.pi (fun x => Complex.exp (-(k : ℂ)*x*Complex.I)) := by
    simpa only [Int.cast_neg] using fourier_monomial_D (-k)
  have hp := cdintegrable_mul (-Real.pi) Real.pi fourier_interval_nonempty.le f _ hf hm
  unfold FourierCoeffD
  rw [(complex_darboux_interval_bridge _ _ fourier_interval_nonempty.le _ hp).2,
    AddCircle.fourierCoeffOn_eq_integral]
  have hperiod : Real.pi-(-Real.pi)=2*Real.pi := by ring
  rw [hperiod]
  simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [AddCircle.fourier_coe_apply]
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Int.cast_neg,smul_eq_mul]
  have hπ : (2*(Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [mul_comm (Complex.exp _) (f x)]
  congr 2
  field_simp


theorem dintegrable_norm_sq (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ)
    (hf : CDIntegrable a b f) : DIntegrable a b (fun x => ‖f x‖^2) := by
  have h := cdintegrable_norm a b hab f hf
  simpa only [pow_two] using dintegrable_mul a b hab _ _ h h

-- Parseval's identity for the actual Riemann coefficients and Riemann integral.
-- The mean-square convergence of symmetric partial sums is recorded separately.
theorem parseval_D_integral (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f) :
    (∑' k : ℤ, ‖FourierCoeffD f k‖^2) =
      (2*Real.pi)⁻¹*DIntegral (-Real.pi) Real.pi false (fun x => ‖f x‖^2) := by
  have hL2 := cdintegrable_memLp (-Real.pi) Real.pi fourier_interval_nonempty.le f hf 2
  have hsq := dintegrable_norm_sq (-Real.pi) Real.pi fourier_interval_nonempty.le f hf
  simp_rw [fourier_coeff_bridge f hf]
  rw [AddCircle.tsum_sq_fourierCoeffOn fourier_interval_nonempty hL2,
    (darboux_interval_bridge _ _ fourier_interval_nonempty.le _ hsq).2,smul_eq_mul]
  congr 1
  ring



-- Riemann--Lebesgue: zero extension to the line is used solely as an
-- alternative proof. The hypothesis and conclusion use the Darboux integral.
def OscIntegralD (a b : ℝ) (g : ℝ → ℂ) (freq : ℝ) : ℂ :=
  CDIntegral a b (fun t => g t*Complex.exp ((freq : ℂ)*t*Complex.I))

theorem oscillatory_integrand_D (a b : ℝ) (hab : a ≤ b) (g : ℝ → ℂ)
    (hg : CDIntegrable a b g) (freq : ℝ) :
    CDIntegrable a b (fun t => g t*Complex.exp ((freq : ℂ)*t*Complex.I)) := by
  apply cdintegrable_mul a b hab _ _ hg
  apply cdintegrable_continuousOn a b hab
  fun_prop

open scoped FourierTransform in
theorem oscIntegralD_eq_fourier (a b : ℝ) (hab : a ≤ b) (g : ℝ → ℂ)
    (hg : CDIntegrable a b g) (freq : ℝ) :
    OscIntegralD a b g freq =
      𝓕 ((Ioc a b).indicator g) (-freq/(2*Real.pi)) := by
  unfold OscIntegralD
  rw [(complex_darboux_interval_bridge a b hab _
      (oscillatory_integrand_D a b hab g hg freq)).2,
    intervalIntegral.integral_of_le hab,Real.fourier_real_eq_integral_exp_smul,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  by_cases ht : t ∈ Ioc a b
  · dsimp only
    rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht,smul_eq_mul,mul_comm (Complex.exp _)]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

  · dsimp only
    rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem ht,smul_zero]

theorem t13_3_darboux_cocompact (a b : ℝ) (hab : a ≤ b) (g : ℝ → ℂ)
    (hg : CDIntegrable a b g) :
    Tendsto (OscIntegralD a b g) (cocompact ℝ) (𝓝 0) := by
  have hscale : Tendsto (fun freq : ℝ => -freq/(2*Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    have ht : Tendsto (fun freq : ℝ => ‖freq‖) (cocompact ℝ) atTop :=
      tendsto_norm_cocompact_atTop
    have hn : Tendsto (fun freq : ℝ => ‖-freq/(2*Real.pi)‖) (cocompact ℝ) atTop := by
      simpa only [norm_div,norm_neg,Real.norm_eq_abs,abs_of_pos (show 0<2*Real.pi by positivity)]
        using ht.atTop_div_const (show 0<2*Real.pi by positivity)
    have hh := tendsto_norm_atTop_iff_cobounded.mp hn
    rwa [Metric.cobounded_eq_cocompact] at hh
  have ht := (Real.zero_at_infty_fourier ((Ioc a b).indicator g)).comp hscale
  exact ht.congr (fun freq => (oscIntegralD_eq_fourier a b hab g hg freq).symm)

theorem t13_3_darboux (a b : ℝ) (hab : a ≤ b) (g : ℝ → ℂ)
    (hg : CDIntegrable a b g) :
    Tendsto (OscIntegralD a b g) atTop (𝓝 0) :=
  (t13_3_darboux_cocompact a b hab g hg).mono_left atTop_le_cocompact

set_option maxHeartbeats 32000000 in
theorem t13_3_fourierCoeffD (f : ℝ → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f) :
    Tendsto (FourierCoeffD f) (cocompact ℤ) (𝓝 0) := by
  have hcast : Tendsto (fun k : ℤ => -(k : ℝ)) (cocompact ℤ) (cocompact ℝ) := by
    have hn : Tendsto (fun k : ℤ => ‖-(k : ℝ)‖) (cocompact ℤ) atTop := by
      simpa only [norm_neg,Int.norm_cast_real] using
        (show Tendsto (fun k : ℤ => ‖k‖) (cocompact ℤ) atTop from tendsto_norm_cocompact_atTop)
    have hh := tendsto_norm_atTop_iff_cobounded.mp hn
    rwa [Metric.cobounded_eq_cocompact] at hh
  have ht : Tendsto (fun k : ℤ => OscIntegralD (-Real.pi) Real.pi f (-(k : ℝ)))
      (cocompact ℤ) (𝓝 0) :=
    (t13_3_darboux_cocompact (-Real.pi) Real.pi fourier_interval_nonempty.le f hf).comp hcast
  have hc : Tendsto (fun _ : ℤ => (1/(2*(Real.pi : ℂ)))) (cocompact ℤ)
      (𝓝 (1/(2*(Real.pi : ℂ)))) := tendsto_const_nhds
  have ht' := hc.mul ht
  rw [mul_zero] at ht'
  refine ht'.congr (fun k => ?_)
  unfold FourierCoeffD OscIntegralD
  rw [Complex.ofReal_neg, Complex.ofReal_intCast]

-- Periodic integral invariance, provided the two intervals are Riemann
-- integrable (the manuscript's integrable periodic-function convention).
theorem p12_2_periodic_D (T x y : ℝ) (hT : 0 < T) (f : ℝ → ℂ)
    (hper : Function.Periodic f T)
    (hx : CDIntegrable x (x+T) f) (hy : CDIntegrable y (y+T) f) :
    CDIntegral x (x+T) f = CDIntegral y (y+T) f := by
  rw [(complex_darboux_interval_bridge x (x+T) (by linarith) f hx).2,
    (complex_darboux_interval_bridge y (y+T) (by linarith) f hy).2]
  exact hper.intervalIntegral_add_eq x y

theorem fourier_monomial_circle (k : ℤ) (x : ℝ) :
    @AddCircle.fourier (2*Real.pi) k (x : AddCircle (2*Real.pi)) =
      Complex.exp ((k : ℂ)*x*Complex.I) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]


local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem fourier_coeff_circle_bridge (F : AddCircle (2*Real.pi) → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi (fun x : ℝ => F (x : AddCircle (2*Real.pi))))
    (k : ℤ) :
    FourierCoeffD (fun x : ℝ => F (x : AddCircle (2*Real.pi))) k =
      AddCircle.fourierCoeff F k := by

  rw [fourier_coeff_bridge _ hf,AddCircle.fourierCoeffOn_eq_integral,
    AddCircle.fourierCoeff_eq_intervalIntegral F k (-Real.pi)]
  have hperiod : Real.pi-(-Real.pi)=2*Real.pi := by ring
  rw [hperiod]
  rw [show -Real.pi+2*Real.pi=Real.pi by ring]

theorem fourier_coeff_monomial_D (j k : ℤ) :
    FourierCoeffD (fun x => Complex.exp ((j : ℂ)*x*Complex.I)) k =
      if k=j then 1 else 0 := by

  have hf : CDIntegrable (-Real.pi) Real.pi
      (fun x : ℝ => @AddCircle.fourier (2*Real.pi) j (x : AddCircle (2*Real.pi))) := by
    simpa only [fourier_monomial_circle] using fourier_monomial_D j
  have hh := fourier_coeff_circle_bridge (@AddCircle.fourier (2*Real.pi) j) hf k
  rw [AddCircle.fourierCoeff_fourier] at hh
  simpa only [fourier_monomial_circle,Pi.single_apply] using hh

theorem p12_2_orthogonal_D (j k : ℤ) :
    (1/(2*(Real.pi : ℂ))) *
      CDIntegral (-Real.pi) Real.pi (fun x =>
        Complex.exp ((j : ℂ)*x*Complex.I)*star (Complex.exp ((k : ℂ)*x*Complex.I))) =
      if j=k then 1 else 0 := by
  have h : (fun x : ℝ => Complex.exp ((j : ℂ)*x*Complex.I)*
        star (Complex.exp ((k : ℂ)*x*Complex.I))) =
      (fun x : ℝ => Complex.exp ((j : ℂ)*x*Complex.I)*
        Complex.exp (-(k : ℂ)*x*Complex.I)) := by
    funext x
    congr 1
    rw [Complex.star_def,← Complex.exp_conj]
    congr 1
    simp only [map_mul,map_intCast,Complex.conj_ofReal,Complex.conj_I]
    ring
  rw [h]
  change FourierCoeffD (fun x => Complex.exp ((j : ℂ)*x*Complex.I)) k = _
  rw [fourier_coeff_monomial_D]
  by_cases h : j=k <;> simp_all [eq_comm]

-- Finite linearity of Fourier coefficients on the Riemann domain.
theorem cdintegrable_const (a b : ℝ) (hab : a ≤ b) (z : ℂ) :
    CDIntegrable a b (fun _ => z) :=
  cdintegrable_continuousOn a b hab _ continuousOn_const

theorem cdintegrable_neg (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ)
    (hf : CDIntegrable a b f) : CDIntegrable a b (fun x => -f x) := by
  exact ⟨by simpa only [Complex.neg_re] using dintegrable_neg a b hab _ hf.1,
    by simpa only [Complex.neg_im] using dintegrable_neg a b hab _ hf.2⟩

theorem cdintegrable_sub (a b : ℝ) (hab : a ≤ b) (f g : ℝ → ℂ)
    (hf : CDIntegrable a b f) (hg : CDIntegrable a b g) :
    CDIntegrable a b (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg] using cdintegrable_add a b hab f _ hf
    (cdintegrable_neg a b hab g hg)

theorem fourier_coeff_add_D (f g : ℝ → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f) (hg : CDIntegrable (-Real.pi) Real.pi g)
    (k : ℤ) :
    FourierCoeffD (fun x => f x+g x) k = FourierCoeffD f k+FourierCoeffD g k := by
  have hm := oscillatory_integrand_D _ _ fourier_interval_nonempty.le f hf (-(k : ℝ))
  have hn := oscillatory_integrand_D _ _ fourier_interval_nonempty.le g hg (-(k : ℝ))
  have hEq : (fun x : ℝ => (f x+g x)*Complex.exp (-(k : ℂ)*x*Complex.I)) =
      (fun x : ℝ => f x*Complex.exp (-(k : ℂ)*x*Complex.I)+
        g x*Complex.exp (-(k : ℂ)*x*Complex.I)) := by
    funext x; ring
  unfold FourierCoeffD
  rw [hEq,cdintegral_add _ _ fourier_interval_nonempty.le _ _
      (by simpa using hm) (by simpa using hn),mul_add]

theorem fourier_coeff_const_mul_D (f : ℝ → ℂ) (z : ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f) (k : ℤ) :
    FourierCoeffD (fun x => z*f x) k = z*FourierCoeffD f k := by
  rw [fourier_coeff_bridge _ (cdintegrable_mul _ _ fourier_interval_nonempty.le _ _
    (cdintegrable_const _ _ fourier_interval_nonempty.le z) hf),
    fourier_coeff_bridge f hf]
  exact AddCircle.fourierCoeffOn_const_mul f z k fourier_interval_nonempty

theorem fourier_coeff_sub_D (f g : ℝ → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f) (hg : CDIntegrable (-Real.pi) Real.pi g)
    (k : ℤ) :
    FourierCoeffD (fun x => f x-g x) k = FourierCoeffD f k-FourierCoeffD g k := by
  simp only [sub_eq_add_neg]
  rw [fourier_coeff_add_D f _ hf (cdintegrable_neg _ _ fourier_interval_nonempty.le g hg)]
  have hh := fourier_coeff_const_mul_D g (-1) hg k
  simpa using hh

def FourierPolyD (S : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ S, c k * Complex.exp ((k : ℂ)*x*Complex.I)

theorem fourier_poly_continuous (S : Finset ℤ) (c : ℤ → ℂ) :
    Continuous (FourierPolyD S c) := by
  unfold FourierPolyD
  fun_prop

theorem fourier_poly_integrable (S : Finset ℤ) (c : ℤ → ℂ) :
    CDIntegrable (-Real.pi) Real.pi (FourierPolyD S c) :=
  cdintegrable_continuousOn _ _ fourier_interval_nonempty.le _
    (fourier_poly_continuous S c).continuousOn

theorem fourier_coeff_poly_D (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    FourierCoeffD (FourierPolyD S c) k = if k ∈ S then c k else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [FourierPolyD,FourierCoeffD,cdintegral_zero _ _ fourier_interval_nonempty.le]
  | insert j S hj ih =>
    have hp : FourierPolyD (insert j S) c = fun (x : ℝ) =>
        c j * Complex.exp ((j : ℂ)*(x : ℂ)*Complex.I)+FourierPolyD S c x := by
      funext x
      simp [FourierPolyD,Finset.sum_insert hj]
    rw [hp,fourier_coeff_add_D _ _
      (cdintegrable_mul _ _ fourier_interval_nonempty.le _ _
        (cdintegrable_const _ _ fourier_interval_nonempty.le (c j)) (fourier_monomial_D j))
      (fourier_poly_integrable S c),fourier_coeff_const_mul_D _ _ (fourier_monomial_D j),
      fourier_coeff_monomial_D,ih]
    by_cases hk : k=j
    · subst k; simp [hj]
    · simp [hk]

def MeanSquareEnergyD (f : ℝ → ℂ) : ℝ :=
  (2*Real.pi)⁻¹*DIntegral (-Real.pi) Real.pi false (fun x => ‖f x‖^2)

theorem fourier_square_summable_D (f : ℝ → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f) :
    Summable (fun k : ℤ => ‖FourierCoeffD f k‖^2) := by
  simp_rw [fourier_coeff_bridge f hf]
  exact (AddCircle.hasSum_sq_fourierCoeffOn fourier_interval_nonempty
    (cdintegrable_memLp _ _ fourier_interval_nonempty.le f hf 2)).summable

-- Best approximation identity via Parseval applied to f-P. This proof
-- uses the stronger library theorem and is not a reproduction of the lecture's
-- elementary finite-dimensional orthogonality argument.
theorem p12_4_energy_D (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f)
    (S : Finset ℤ) (c : ℤ → ℂ) :
    MeanSquareEnergyD (fun x => f x-FourierPolyD S c x) =
      MeanSquareEnergyD f -
        (∑ k ∈ S, ‖FourierCoeffD f k‖^2) +
        ∑ k ∈ S, ‖FourierCoeffD f k-c k‖^2 := by
  classical
  let P := FourierPolyD S c
  let g := fun x => f x-P x
  have hP : CDIntegrable (-Real.pi) Real.pi P := fourier_poly_integrable S c
  have hg := cdintegrable_sub _ _ fourier_interval_nonempty.le f P hf hP
  let A (k : ℤ) := ‖FourierCoeffD g k‖^2
  let B (k : ℤ) := ‖FourierCoeffD f k‖^2
  have hA : Summable A := fourier_square_summable_D g hg
  have hB : Summable B := fourier_square_summable_D f hf
  have hEq (k : ℤ) : FourierCoeffD g k =
      FourierCoeffD f k-(if k ∈ S then c k else 0) := by
    dsimp [g,P]
    rw [fourier_coeff_sub_D f _ hf hP,fourier_coeff_poly_D]
  have hzero : ∀ k ∉ S, A k-B k=0 := by
    intro k hk
    simp [A,B,hEq,hk]
  have hs : (∑' k : ℤ, (A k-B k)) = ∑ k ∈ S, (A k-B k) :=
    tsum_eq_sum (s := S) hzero
  rw [hA.tsum_sub hB,Finset.sum_sub_distrib] at hs
  have hsum : (∑ k ∈ S, A k) = ∑ k ∈ S, ‖FourierCoeffD f k-c k‖^2 := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [A,hEq,hk]
  rw [hsum] at hs
  have hpa := parseval_D_integral g hg
  have hpb := parseval_D_integral f hf
  change (∑' k, A k) = MeanSquareEnergyD g at hpa
  change (∑' k, B k) = MeanSquareEnergyD f at hpb
  rw [hpa,hpb] at hs
  change MeanSquareEnergyD g = _
  linarith

theorem t15_1_energy_convergence_D (f : ℝ → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f) :
    Tendsto (fun N : ℕ => MeanSquareEnergyD (fun x => f x-FourierSumD f N x))
      atTop (𝓝 0) := by
  have hs := (fourier_square_summable_D f hf).hasSum
  have ht := hs.comp symmetric_integer_intervals_tendsto
  have heq := parseval_D_integral f hf
  change (∑' k : ℤ, ‖FourierCoeffD f k‖^2) = MeanSquareEnergyD f at heq
  rw [heq] at ht
  have hE (N : ℕ) : MeanSquareEnergyD (fun x => f x-FourierSumD f N x) =
      MeanSquareEnergyD f -
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖FourierCoeffD f k‖^2 := by
    have h := p12_4_energy_D f hf (Finset.Icc (-(N : ℤ)) (N : ℤ)) (FourierCoeffD f)
    simpa [FourierPolyD,FourierSumD] using h
  have hlim := (tendsto_const_nhds (x := MeanSquareEnergyD f)).sub ht
  simpa only [sub_self] using hlim.congr (fun N => (hE N).symm)

theorem t15_1_root_convergence_D (f : ℝ → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f) :
    Tendsto (fun N : ℕ => Real.sqrt (MeanSquareEnergyD (fun x => f x-FourierSumD f N x)))
      atTop (𝓝 0) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp (t15_1_energy_convergence_D f hf)
  simpa [Function.comp_def] using h



theorem meansquare_energy_nonneg_D (f : ℝ → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f) :
    0 ≤ MeanSquareEnergyD f := by
  unfold MeanSquareEnergyD
  rw [(darboux_interval_bridge _ _ fourier_interval_nonempty.le _
    (dintegrable_norm_sq _ _ fourier_interval_nonempty.le f hf)).2]
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg_of_forall fourier_interval_nonempty.le (fun x => sq_nonneg _)

theorem inner_self_energy_D (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f) :
    IntegralInnerD f f = (MeanSquareEnergyD f : ℂ) := by
  have hproduct := cdintegrable_mul _ _ fourier_interval_nonempty.le f _
    hf (cdintegrable_conj _ _ fourier_interval_nonempty.le f hf)
  have hsq := dintegrable_norm_sq _ _ fourier_interval_nonempty.le f hf
  have hp : (fun x => f x * star (f x)) = fun x => ((‖f x‖^2 : ℝ) : ℂ) := by
    funext x
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  unfold IntegralInnerD MeanSquareEnergyD
  rw [(complex_darboux_interval_bridge _ _ fourier_interval_nonempty.le _ hproduct).2,
    (darboux_interval_bridge _ _ fourier_interval_nonempty.le _ hsq).2,
    hp,intervalIntegral.integral_ofReal]
  push_cast
  ring

theorem meansquare_norm_sq_D (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f) :
    MeanSquareNormD f ^ 2 = MeanSquareEnergyD f := by
  unfold MeanSquareNormD
  rw [inner_self_energy_D f hf,Complex.ofReal_re,Real.sq_sqrt (meansquare_energy_nonneg_D f hf)]

theorem meansquare_norm_eq_sqrt_D (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f) :
    MeanSquareNormD f = Real.sqrt (MeanSquareEnergyD f) := by
  unfold MeanSquareNormD
  rw [inner_self_energy_D f hf,Complex.ofReal_re]

theorem fourier_sum_integrable_D (f : ℝ → ℂ) (N : ℕ) :
    CDIntegrable (-Real.pi) Real.pi (FourierSumD f N) :=
  fourier_poly_integrable _ _

-- The two exact finite identities and uniqueness of the minimizer.
-- The proof uses Parseval rather than the finite projection proof in the text.
theorem p12_4_exact_D (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f)
    (N : ℕ) (c : ℤ → ℂ) :
    let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
    MeanSquareNormD (fun x => f x-FourierPolyD S c x)^2 =
      MeanSquareNormD (fun x => f x-FourierSumD f N x)^2 +
        ∑ k ∈ S, ‖c k-FourierCoeffD f k‖^2 := by
  dsimp only
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hp := fourier_poly_integrable S c
  have hs := fourier_sum_integrable_D f N
  have h1 := p12_4_energy_D f hf S c
  have h2 := p12_4_energy_D f hf S (FourierCoeffD f)
  rw [meansquare_norm_sq_D _ (cdintegrable_sub _ _ fourier_interval_nonempty.le _ _ hf hp),
    meansquare_norm_sq_D _ (cdintegrable_sub _ _ fourier_interval_nonempty.le _ _ hf hs)]
  have h2' : MeanSquareEnergyD (fun x => f x-FourierSumD f N x) =
      MeanSquareEnergyD f-∑ k ∈ S, ‖FourierCoeffD f k‖^2 := by
    simpa [FourierPolyD,FourierSumD,S] using h2
  rw [h2',h1]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [norm_sub_rev]

theorem p12_4_second_D (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f) (N : ℕ) :
    MeanSquareNormD (fun x => f x-FourierSumD f N x)^2 =
      MeanSquareNormD f^2 -
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖FourierCoeffD f k‖^2 := by
  rw [meansquare_norm_sq_D _ (cdintegrable_sub _ _ fourier_interval_nonempty.le _ _ hf
    (fourier_sum_integrable_D f N)),meansquare_norm_sq_D f hf]
  simpa [FourierPolyD,FourierSumD] using
    p12_4_energy_D f hf (Finset.Icc (-(N : ℤ)) (N : ℤ)) (FourierCoeffD f)

theorem p12_4_minimum_D (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f)
    (N : ℕ) (c : ℤ → ℂ) :
    let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
    MeanSquareNormD (fun x => f x-FourierSumD f N x)^2 ≤
      MeanSquareNormD (fun x => f x-FourierPolyD S c x)^2 := by
  dsimp only
  rw [p12_4_exact_D f hf N c]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem p12_4_unique_D (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f)
    (N : ℕ) (c : ℤ → ℂ)
    (h : MeanSquareNormD (fun x => f x-FourierPolyD (Finset.Icc (-(N : ℤ)) (N : ℤ)) c x)^2 =
      MeanSquareNormD (fun x => f x-FourierSumD f N x)^2) :
    FourierPolyD (Finset.Icc (-(N : ℤ)) (N : ℤ)) c = FourierSumD f N := by
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have he := p12_4_exact_D f hf N c
  dsimp only at he
  rw [h] at he
  have hz : (∑ k ∈ S, ‖c k-FourierCoeffD f k‖^2)=0 := by
    dsimp [S]; linarith
  have hcoef : ∀ k ∈ S, c k = FourierCoeffD f k := by
    intro k hk
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖c j-FourierCoeffD f j‖)).mp hz k hk
    have h1 : ‖c k-FourierCoeffD f k‖=0 := by nlinarith [norm_nonneg (c k-FourierCoeffD f k)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h1)
  funext x
  unfold FourierPolyD FourierSumD
  apply Finset.sum_congr rfl
  intro k hk
  rw [hcoef k hk]

theorem p12_4_bessel_D (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f) :
    (∑' k : ℤ, ‖FourierCoeffD f k‖^2) ≤ MeanSquareNormD f^2 := by
  rw [meansquare_norm_sq_D f hf]
  exact (parseval_D_integral f hf).le

theorem t15_1_exact_D (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f) :
    Tendsto (fun N : ℕ => MeanSquareNormD (fun x => f x-FourierSumD f N x))
      atTop (𝓝 0) ∧
    (2*Real.pi)⁻¹*DIntegral (-Real.pi) Real.pi false (fun x => ‖f x‖^2) =
      ∑' k : ℤ, ‖FourierCoeffD f k‖^2 := by
  refine ⟨?_,(parseval_D_integral f hf).symm⟩
  refine (t15_1_root_convergence_D f hf).congr (fun N => ?_)
  exact (meansquare_norm_eq_sqrt_D _ (cdintegrable_sub _ _ fourier_interval_nonempty.le _ _ hf
    (fourier_sum_integrable_D f N))).symm

theorem t15_1_continuous_periodic_D (f : ℝ → ℂ) (hf : Continuous f)
    (_hp : Function.Periodic f (2*Real.pi)) :
    Tendsto (fun N : ℕ => MeanSquareNormD (fun x => f x-FourierSumD f N x))
      atTop (𝓝 0) ∧
    (2*Real.pi)⁻¹*DIntegral (-Real.pi) Real.pi false (fun x => ‖f x‖^2) =
      ∑' k : ℤ, ‖FourierCoeffD f k‖^2 :=
  t15_1_exact_D f (cdintegrable_continuousOn _ _ fourier_interval_nonempty.le f hf.continuousOn)

-- A map into the actual lp space, using the Riemann Fourier coefficients.
def FourierSequenceD (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f) :
    lp (fun _ : ℤ => ℂ) (2 : ℝ≥0∞) :=
  ⟨FourierCoeffD f, (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by norm_num)).mpr
    (by simpa using fourier_square_summable_D f hf)⟩

theorem c15_6_norm_D (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f) :
    ‖FourierSequenceD f hf‖ = MeanSquareNormD f := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (FourierSequenceD f hf)
  have hsq : ‖FourierSequenceD f hf‖^2 = MeanSquareEnergyD f := by
    simpa [FourierSequenceD,MeanSquareEnergyD,parseval_D_integral f hf] using h
  rw [← meansquare_norm_sq_D f hf] at hsq
  have hnon : 0 ≤ MeanSquareNormD f := Real.sqrt_nonneg _
  nlinarith [norm_nonneg (FourierSequenceD f hf)]

theorem c15_6_add_D (f g : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f)
    (hg : CDIntegrable (-Real.pi) Real.pi g) :
    FourierSequenceD (fun x => f x+g x)
      (cdintegrable_add _ _ fourier_interval_nonempty.le f g hf hg) =
      FourierSequenceD f hf+FourierSequenceD g hg := by
  ext k
  exact fourier_coeff_add_D f g hf hg k

theorem c15_6_smul_D (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f) (z : ℂ) :
    FourierSequenceD (fun x => z*f x)
      (cdintegrable_mul _ _ fourier_interval_nonempty.le _ _
        (cdintegrable_const _ _ fourier_interval_nonempty.le z) hf) =
      z • FourierSequenceD f hf := by
  ext k
  exact fourier_coeff_const_mul_D f z hf k



-- Finite kernel algebra. The square identity is proved by recurrence
-- rather than counting all pairs in the double sum.
def ExpMode (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((k : ℂ)*t*Complex.I)

def PositiveModes (n : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range n, ExpMode (j : ℤ) t

theorem expMode_zero (t : ℝ) : ExpMode 0 t = 1 := by
  simp [ExpMode]

theorem expMode_add (j k : ℤ) (t : ℝ) :
    ExpMode (j+k) t = ExpMode j t*ExpMode k t := by
  unfold ExpMode
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

theorem expMode_conj (j : ℤ) (t : ℝ) :
    star (ExpMode j t) = ExpMode (-j) t := by
  unfold ExpMode
  rw [Complex.star_def,← Complex.exp_conj]
  congr 1
  simp only [map_mul,map_intCast,Complex.conj_ofReal,Complex.conj_I,Int.cast_neg]
  ring

theorem expMode_unit (j : ℤ) (t : ℝ) : ‖ExpMode j t‖ = 1 := by
  unfold ExpMode
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem expMode_nat_pow (n : ℕ) (t : ℝ) :
    ExpMode (n : ℤ) t = ExpMode 1 t^n := by
  induction n with
  | zero => simp [expMode_zero]
  | succ n ih =>
    rw [Nat.cast_succ,expMode_add,ih,pow_succ]

theorem positiveModes_succ_shift (n : ℕ) (t : ℝ) :
    PositiveModes (n+1) t = 1+ExpMode 1 t*PositiveModes n t := by
  unfold PositiveModes
  rw [Finset.sum_range_succ']
  have h0 : ExpMode ((0 : ℕ) : ℤ) t = 1 := expMode_zero t
  rw [h0,Finset.mul_sum,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.cast_succ,expMode_add,mul_comm]

theorem dirichlet_zero_index (t : ℝ) : DirichletKernel 0 t = 1 := by
  simp [DirichletKernel]

theorem dirichlet_succ (n : ℕ) (t : ℝ) :
    DirichletKernel (n+1) t = DirichletKernel n t+
      ExpMode ((n : ℤ)+1) t+ExpMode (-(n : ℤ)-1) t := by
  classical
  have hset : Finset.Icc (-((n+1 : ℕ) : ℤ)) ((n+1 : ℕ) : ℤ) =
      insert (-(n : ℤ)-1) (insert ((n : ℤ)+1)
        (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_insert,Nat.cast_succ]
    omega
  unfold DirichletKernel
  rw [hset,Finset.sum_insert (by simp [Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp [Finset.mem_Icc])]
  unfold ExpMode
  ring

theorem dirichlet_positive_modes (n : ℕ) (t : ℝ) :
    DirichletKernel n t = PositiveModes (n+1) t+star (PositiveModes (n+1) t)-1 := by
  induction n with
  | zero =>
    rw [dirichlet_zero_index]
    simp [PositiveModes,expMode_zero]
  | succ n ih =>
    rw [dirichlet_succ,ih]
    have hP : PositiveModes (n+1+1) t =
        PositiveModes (n+1) t+ExpMode ((n : ℤ)+1) t := by
      unfold PositiveModes
      rw [Finset.sum_range_succ,Nat.cast_succ]
    rw [hP, star_add, expMode_conj]
    congr 1 <;> ring

theorem positiveModes_norm_square (n : ℕ) (t : ℝ) :
    (‖PositiveModes (n+1) t‖^2 : ℝ) = (∑ j ∈ Finset.range (n+1),
      DirichletKernel j t).re := by
  have hC (m : ℕ) :
      (∑ j ∈ Finset.range (m+1), DirichletKernel j t) =
        PositiveModes (m+1) t*star (PositiveModes (m+1) t) := by
    induction m with
    | zero => simp [dirichlet_zero_index,PositiveModes,expMode_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ,ih,dirichlet_positive_modes,
        positiveModes_succ_shift (m+1) t]
      let z := ExpMode 1 t
      let Q := PositiveModes (m+1) t
      have hz : z*star z=1 := by
        rw [Complex.star_def,Complex.mul_conj']
        simp [z,expMode_unit]
      change Q*star Q+(1+z*Q+star (1+z*Q)-1) =
        (1+z*Q)*star (1+z*Q)
      simp only [star_add,star_mul,star_one]
      calc
        _ = 1+z*Q+star z*star Q+Q*star Q := by ring
        _ = 1+z*Q+star z*star Q+(z*star z)*(Q*star Q) := by rw [hz,one_mul]
        _ = _ := by ring
  rw [hC,Complex.star_def,Complex.mul_conj']
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  
theorem fejer_square_identity (n : ℕ) (t : ℝ) :
    FejerKernel n t = (FejerSquare n t : ℂ) := by
  have hC (m : ℕ) :
      (∑ j ∈ Finset.range (m+1), DirichletKernel j t) =
        PositiveModes (m+1) t*star (PositiveModes (m+1) t) := by
    induction m with
    | zero => simp [dirichlet_zero_index,PositiveModes,expMode_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ,ih,dirichlet_positive_modes,
        positiveModes_succ_shift (m+1) t]
      let z := ExpMode 1 t
      let Q := PositiveModes (m+1) t
      have hz : z*star z=1 := by
        rw [Complex.star_def,Complex.mul_conj']
        simp [z,expMode_unit]
      change Q*star Q+(1+z*Q+star (1+z*Q)-1) =
        (1+z*Q)*star (1+z*Q)
      simp only [star_add,star_mul,star_one]
      calc
        _ = 1+z*Q+star z*star Q+Q*star Q := by ring
        _ = 1+z*Q+star z*star Q+(z*star z)*(Q*star Q) := by rw [hz,one_mul]
        _ = _ := by ring
  have hp : PositiveModes (n+1) t = ∑ j ∈ Finset.range (n+1), Complex.exp ((j : ℂ)*t*Complex.I) := by
    simp only [PositiveModes,ExpMode,Int.cast_natCast]
  unfold FejerKernel FejerSquare
  rw [hC,Complex.star_def,Complex.mul_conj',hp]
  simp only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  ring

theorem fejer_kernel_nonneg_real (n : ℕ) (t : ℝ) :
    0 ≤ (FejerKernel n t).re ∧ (FejerKernel n t).im=0 := by
  rw [fejer_square_identity,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨p14_2_square_nonneg n t,rfl⟩

theorem fejer_kernel_at_zero (n : ℕ) : FejerKernel n 0=(n+1 : ℂ) := by
  rw [fejer_square_identity,p14_2_square_zero]
  push_cast
  rfl

theorem positiveModes_geom (n : ℕ) (t : ℝ) :
    PositiveModes n t*(1-ExpMode 1 t)=1-ExpMode (n : ℤ) t := by
  simp_rw [PositiveModes,expMode_nat_pow]
  exact geom_sum_mul_neg _ _

theorem expMode_half_sine (t : ℝ) :
    1-ExpMode 1 t =
      -2*Complex.I*Complex.exp ((t/2 : ℝ)*Complex.I)*(Real.sin (t/2) : ℂ) := by
  have h1 : Complex.exp ((t/2 : ℝ)*Complex.I)*
      Complex.exp ((t/2 : ℝ)*Complex.I)=ExpMode 1 t := by
    rw [← Complex.exp_add]
    unfold ExpMode
    push_cast
    congr 1
    ring
  have h2 : Complex.exp ((t/2 : ℝ)*Complex.I)*
      Complex.exp (-(t/2 : ℝ)*Complex.I)=1 := by
    rw [← Complex.exp_add]
    rw [show ((t/2 : ℝ) : ℂ)*Complex.I+(-(t/2 : ℝ) : ℂ)*Complex.I=0 by push_cast; ring,Complex.exp_zero]
  have hs : Complex.exp (-(t/2 : ℝ)*Complex.I)-
      Complex.exp ((t/2 : ℝ)*Complex.I) =
        -2*Complex.I*(Real.sin (t/2) : ℂ) := by
    rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    rw [← Complex.ofReal_sin]
    ring
  calc
    1-ExpMode 1 t =
      Complex.exp ((t/2 : ℝ)*Complex.I)*
        (Complex.exp (-(t/2 : ℝ)*Complex.I)-
          Complex.exp ((t/2 : ℝ)*Complex.I)) := by rw [mul_sub,h1,h2]
    _ = _ := by rw [hs]; ring

theorem expMode_sub_one_norm (t : ℝ) :
    ‖1-ExpMode 1 t‖ = 2*|Real.sin (t/2)| := by
  rw [expMode_half_sine,norm_mul,norm_mul,norm_mul,Complex.norm_I,
    Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs]
  norm_num

theorem fejer_sine_ratio (n : ℕ) (t : ℝ) (ht : Real.sin (t/2) ≠ 0) :
    FejerSquare n t =
      Real.sin (((n+1 : ℕ) : ℝ)*t/2)^2 / ((n+1 : ℝ)*Real.sin (t/2)^2) := by
  have hgeom := congrArg norm (positiveModes_geom (n+1) t)
  rw [norm_mul,expMode_sub_one_norm] at hgeom
  have he : ExpMode ((n+1 : ℕ) : ℤ) t =
      ExpMode 1 (((n+1 : ℕ) : ℝ)*t) := by
    unfold ExpMode
    push_cast
    congr 1
    ring
  rw [he,expMode_sub_one_norm] at hgeom
  have hden : 0 < |Real.sin (t/2)| := abs_pos.mpr ht
  have hQ : ‖PositiveModes (n+1) t‖ =
      |Real.sin (((n+1 : ℕ) : ℝ)*t/2)|/|Real.sin (t/2)| := by
    apply (eq_div_iff hden.ne').2
    linarith
  unfold FejerSquare
  change ‖PositiveModes (n+1) t‖^2/(n+1 : ℝ) = _
  rw [hQ,div_pow,sq_abs,sq_abs]
  field_simp


-- Off the origin, the Fejer mass is bounded by the inverse of N+1.
theorem fejer_localization_bound (n : ℕ) (δ t : ℝ)
    (hδ : 0<δ) (hδπ : δ<Real.pi) (htδ : δ≤|t|) (htπ : |t|≤Real.pi) :
    FejerSquare n t ≤ ((n+1 : ℝ)*Real.sin (δ/2)^2)⁻¹ := by
  have hsδ : 0 < Real.sin (δ/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs : Real.sin (δ/2) ≤ Real.sin (|t|/2) :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos],by linarith⟩
      ⟨by linarith [abs_nonneg t,Real.pi_pos],by linarith⟩ (by linarith)
  have habs : |Real.sin (t/2)| = Real.sin (|t|/2) := by
    by_cases h : 0≤t
    · have hsn : 0 ≤ Real.sin (t/2) := by
        have h' := hs
        rw [abs_of_nonneg h] at h'
        exact le_trans hsδ.le h'
      rw [abs_of_nonneg h,abs_of_nonneg hsn]

    · rw [abs_of_neg (lt_of_not_ge h),show -t/2=-(t/2) by ring,Real.sin_neg]
      have hneg : Real.sin (t/2)≤0 := by
        have hs' := hs
        rw [abs_of_neg (lt_of_not_ge h),show -t/2=-(t/2) by ring,Real.sin_neg] at hs'
        linarith
      exact abs_of_nonpos hneg
  have ht : Real.sin (t/2) ≠ 0 := by
    intro hh
    rw [hh,abs_zero] at habs
    linarith
  rw [fejer_sine_ratio n t ht]
  have hn : 0<(n+1 : ℝ) := by positivity
  have hsq : Real.sin (δ/2)^2 ≤ Real.sin (t/2)^2 := by
    rw [← sq_abs (Real.sin (t/2)),habs]
    nlinarith [mul_nonneg hsδ.le (sub_nonneg.mpr hs),sq_nonneg (Real.sin (|t|/2)-Real.sin (δ/2))]
  have hden : 0<(n+1 : ℝ)*Real.sin (t/2)^2 := by positivity
  have hnum : Real.sin (((n+1 : ℕ) : ℝ)*t/2)^2≤1 := by
    nlinarith [Real.sin_sq_add_cos_sq (((n+1 : ℕ) : ℝ)*t/2)]
  calc
    _ ≤ 1/((n+1 : ℝ)*Real.sin (t/2)^2) :=
      div_le_div_of_nonneg_right hnum hden.le
    _ ≤ ((n+1 : ℝ)*Real.sin (δ/2)^2)⁻¹ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq hn.le)



theorem cdintegral_const_mul (a b : ℝ) (hab : a ≤ b) (z : ℂ) (f : ℝ → ℂ)
    (hf : CDIntegrable a b f) :
    CDIntegral a b (fun x => z*f x) = z*CDIntegral a b f := by
  have hp := cdintegrable_mul a b hab _ _ (cdintegrable_const a b hab z) hf
  rw [(complex_darboux_interval_bridge a b hab _ hp).2,
    (complex_darboux_interval_bridge a b hab _ hf).2,intervalIntegral.integral_const_mul]

theorem cdintegral_finset_D {ι : Type*} (a b : ℝ) (hab : a ≤ b)
    (S : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ k ∈ S, CDIntegrable a b (f k)) :
    CDIntegrable a b (fun x => ∑ k ∈ S, f k x) ∧
      CDIntegral a b (fun x => ∑ k ∈ S, f k x) =
        ∑ k ∈ S, CDIntegral a b (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cdintegrable_zero a b hab,cdintegral_zero a b hab]
  | insert k S hk ih =>
    have hkf := hf k (Finset.mem_insert_self _ _)
    obtain ⟨hi,he⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hk]
    exact ⟨cdintegrable_add a b hab _ _ hkf hi,
      (cdintegral_add a b hab _ _ hkf hi).trans (congrArg (fun w => CDIntegral a b (f k)+w) he)⟩

theorem expMode_sub_arg (k : ℤ) (x y : ℝ) :
    ExpMode k (x-y) = ExpMode k x*ExpMode (-k) y := by
  unfold ExpMode
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

theorem dirichlet_kernel_continuous (N : ℕ) :
    Continuous (DirichletKernel N) := by
  unfold DirichletKernel
  fun_prop

theorem fejer_kernel_continuous (N : ℕ) :
    Continuous (FejerKernel N) := by
  unfold FejerKernel
  exact continuous_const.mul (continuous_finsetSum _ (fun j hj => dirichlet_kernel_continuous j))

theorem dirichlet_integral_shift_D (N : ℕ) (x : ℝ) :
    (1/(2*(Real.pi : ℂ)))*CDIntegral (-Real.pi) Real.pi
      (fun y => DirichletKernel N (x-y))=1 := by
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let g (k : ℤ) (y : ℝ) := ExpMode k x*ExpMode (-k) y
  have hi (k : ℤ) (hk : k ∈ S) : CDIntegrable (-Real.pi) Real.pi (g k) := by
    apply cdintegrable_continuousOn _ _ fourier_interval_nonempty.le
    dsimp [g,ExpMode]
    fun_prop
  have hEq : (fun y => DirichletKernel N (x-y)) = fun y => ∑ k ∈ S, g k y := by
    funext y
    unfold DirichletKernel
    apply Finset.sum_congr rfl
    intro k hk
    exact expMode_sub_arg k x y
  rw [hEq,(cdintegral_finset_D _ _ fourier_interval_nonempty.le S g hi).2,Finset.mul_sum]
  have hm (k : ℤ) (hk : k ∈ S) :
      (1/(2*(Real.pi : ℂ)))*CDIntegral (-Real.pi) Real.pi (g k) =
        if k=0 then 1 else 0 := by
    dsimp [g, ExpMode]
    rw [cdintegral_const_mul _ _ fourier_interval_nonempty.le _ _
      (fourier_monomial_D (-k))]
    have h := fourier_coeff_monomial_D (-k) 0
    simp only [FourierCoeffD,Int.cast_zero,neg_zero,zero_mul,Complex.exp_zero,mul_one] at h
    calc
      _ = ExpMode k x*((1/(2*(Real.pi : ℂ)))*CDIntegral (-Real.pi) Real.pi
          (fun y => ExpMode (-k) y)) := by
        unfold ExpMode
        ring
      _ = _ := by
        rw [show (1/(2*(Real.pi : ℂ)))*CDIntegral (-Real.pi) Real.pi
            (fun y => ExpMode (-k) y) = if (0 : ℤ)= -k then 1 else 0 from h]
        by_cases hk0 : k=0 <;> simp [hk0,expMode_zero]
  rw [Finset.sum_congr rfl hm]
  have hzero : (0 : ℤ) ∈ S := by simp [S]
  simp [hzero]

theorem fejer_integral_shift_D (N : ℕ) (x : ℝ) :
    (1/(2*(Real.pi : ℂ)))*CDIntegral (-Real.pi) Real.pi
      (fun y => FejerKernel N (x-y))=1 := by
  let g (j : ℕ) (y : ℝ) := DirichletKernel j (x-y)
  have hi (j : ℕ) (hj : j ∈ Finset.range (N+1)) :
      CDIntegrable (-Real.pi) Real.pi (g j) :=
    cdintegrable_continuousOn _ _ fourier_interval_nonempty.le _
      ((dirichlet_kernel_continuous j).comp (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨hgi,hg⟩ := cdintegral_finset_D _ _ fourier_interval_nonempty.le
    (Finset.range (N+1)) g hi
  change (1/(2*(Real.pi : ℂ)))*CDIntegral (-Real.pi) Real.pi
    (fun y => (1/(N+1 : ℂ))*∑ j ∈ Finset.range (N+1),g j y)=1
  rw [cdintegral_const_mul _ _ fourier_interval_nonempty.le _ _ hgi,hg]
  rw [mul_left_comm,Finset.mul_sum]
  have he : (∑ j ∈ Finset.range (N+1),
      (1/(2*(Real.pi : ℂ)))*CDIntegral (-Real.pi) Real.pi (g j)) =
        ∑ _j ∈ Finset.range (N+1), (1 : ℂ) :=
    Finset.sum_congr rfl (fun j hj => dirichlet_integral_shift_D j x)
  rw [he]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
  field_simp

theorem fourier_sum_kernel_D (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f)
    (N : ℕ) (x : ℝ) :
    FourierSumD f N x =
      (1/(2*(Real.pi : ℂ)))*CDIntegral (-Real.pi) Real.pi
        (fun y => f y*DirichletKernel N (x-y)) := by
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let g (k : ℤ) (y : ℝ) := ExpMode k x*(f y*ExpMode (-k) y)
  have hi (k : ℤ) (hk : k ∈ S) : CDIntegrable (-Real.pi) Real.pi (g k) :=
    cdintegrable_mul _ _ fourier_interval_nonempty.le _ _
      (cdintegrable_const _ _ fourier_interval_nonempty.le (ExpMode k x))
      (cdintegrable_mul _ _ fourier_interval_nonempty.le _ _ hf (fourier_monomial_D (-k)))
  have he : (fun y => f y*DirichletKernel N (x-y)) = fun y => ∑ k ∈ S, g k y := by
    funext y
    unfold DirichletKernel
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    change f y*ExpMode k (x-y) = _
    rw [expMode_sub_arg]
    dsimp [g]
    ring
  rw [he,(cdintegral_finset_D _ _ fourier_interval_nonempty.le S g hi).2,Finset.mul_sum]
  unfold FourierSumD
  apply Finset.sum_congr rfl
  intro k hk
  dsimp [g, ExpMode]
  rw [cdintegral_const_mul _ _ fourier_interval_nonempty.le _ _
    (cdintegrable_mul _ _ fourier_interval_nonempty.le _ _ hf (fourier_monomial_D (-k)))]
  unfold FourierCoeffD
  push_cast
  ring

theorem fejer_average_kernel_D (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f)
    (N : ℕ) (x : ℝ) :
    FejerAverageD f N x =
      (1/(2*(Real.pi : ℂ)))*CDIntegral (-Real.pi) Real.pi
        (fun y => f y*FejerKernel N (x-y)) := by
  let g (j : ℕ) (y : ℝ) := f y*DirichletKernel j (x-y)
  have hi (j : ℕ) (hj : j ∈ Finset.range (N+1)) :
      CDIntegrable (-Real.pi) Real.pi (g j) :=
    cdintegrable_mul _ _ fourier_interval_nonempty.le _ _ hf
      (cdintegrable_continuousOn _ _ fourier_interval_nonempty.le _
        ((dirichlet_kernel_continuous j).comp (continuous_const.sub continuous_id)).continuousOn)
  obtain ⟨hgi,hg⟩ := cdintegral_finset_D _ _ fourier_interval_nonempty.le
    (Finset.range (N+1)) g hi
  have he : (fun y => f y*FejerKernel N (x-y)) =
      fun y => (1/(N+1 : ℂ))*∑ j ∈ Finset.range (N+1),g j y := by
    funext y
    unfold FejerKernel
    rw [← mul_assoc,mul_comm (f y),mul_assoc,Finset.mul_sum]

  rw [he,cdintegral_const_mul _ _ fourier_interval_nonempty.le _ _ hgi,hg,
    mul_left_comm,Finset.mul_sum]
  unfold FejerAverageD
  congr 1
  exact Finset.sum_congr rfl (fun j hj => fourier_sum_kernel_D f hf j x)

-- Exact normalization of the real nonnegative kernel, including translates.
theorem fejer_square_integral_shift (N : ℕ) (x : ℝ) :
    (∫ y in -Real.pi..Real.pi, FejerSquare N (x-y))=2*Real.pi := by
  have hc : Continuous (fun y => FejerKernel N (x-y)) :=
    (fejer_kernel_continuous N).comp (continuous_const.sub continuous_id)
  have he := fejer_integral_shift_D N x
  rw [(complex_darboux_interval_bridge _ _ fourier_interval_nonempty.le _
    (cdintegrable_continuousOn _ _ fourier_interval_nonempty.le _ hc.continuousOn)).2] at he
  simp_rw [fejer_square_identity] at he
  rw [intervalIntegral.integral_ofReal] at he
  have hne : (2*(Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h' : Complex.ofReal (∫ y in -Real.pi..Real.pi, FejerSquare N (x-y))=2*(Real.pi : ℂ) := by
    field_simp [hne] at he
    exact he
  have hr : Complex.ofReal (∫ y in -Real.pi..Real.pi, FejerSquare N (x-y)) =
      Complex.ofReal (2*Real.pi) := by
    rw [Complex.ofReal_mul,Complex.ofReal_ofNat]
    exact h'
  exact Complex.ofReal_injective hr

-- Contraction in the original supremum norm; no convolution change of
-- variables is needed, since the equivalent integral is in the y-variable.
theorem fejer_average_bound_D (f : ℝ → ℂ) (hf : CDIntegrable (-Real.pi) Real.pi f)
    (N : ℕ) (x M : ℝ) (hM : 0≤M)
    (hb : ∀ y ∈ Icc (-Real.pi) Real.pi, ‖f y‖≤M) :
    ‖FejerAverageD f N x‖≤M := by
  have hc : Continuous (fun y => FejerKernel N (x-y)) :=
    (fejer_kernel_continuous N).comp (continuous_const.sub continuous_id)
  have hi := cdintegrable_mul _ _ fourier_interval_nonempty.le _ _ hf
    (cdintegrable_continuousOn _ _ fourier_interval_nonempty.le _ hc.continuousOn)
  have hK : Continuous (fun y => FejerSquare N (x-y)) := by
    unfold FejerSquare
    fun_prop
  rw [fejer_average_kernel_D f hf N x,
    (complex_darboux_interval_bridge _ _ fourier_interval_nonempty.le _ hi).2]
  simp_rw [fejer_square_identity,mul_comm (f _),← Complex.real_smul]
  rw [norm_mul]
  have h := p14_6_integral_bound f (fun y => FejerSquare N (x-y))
    (-Real.pi) Real.pi M fourier_interval_nonempty.le hM
    (fun y hy => p14_2_square_nonneg N (x-y)) hb
    hK.continuousOn.intervalIntegrable
    (by
      have h' := (complex_darboux_interval_bridge _ _ fourier_interval_nonempty.le _ hi).1
      simpa only [fejer_square_identity,mul_comm (f _),← Complex.real_smul] using h')
  rw [fejer_square_integral_shift] at h
  have hnorm : ‖(1/(2*(Real.pi : ℂ)))‖=(2*Real.pi)⁻¹ := by
    rw [norm_div,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    norm_num

  rw [hnorm]
  calc
    _ ≤ (2*Real.pi)⁻¹*(M*(2*Real.pi)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = M := by field_simp [Real.pi_ne_zero]



-- A continuous periodic function is represented without identifying
-- distinct functions that agree only almost everywhere.
section FejerOnCircle

abbrev ContinuousPeriodic := C(AddCircle (2*Real.pi), ℂ)

def periodicLift (f : ℝ → ℂ) (hf : Continuous f)
    (hp : Function.Periodic f (2*Real.pi)) : ContinuousPeriodic :=
  ⟨hp.lift,continuous_coinduced_dom.mpr hf⟩

theorem periodicLift_apply (f : ℝ → ℂ) (hf : Continuous f)
    (hp : Function.Periodic f (2*Real.pi)) (x : ℝ) :
    periodicLift f hf hp (x : AddCircle (2*Real.pi)) = f x := by
  exact Function.Periodic.lift_coe hp x

def circlePartial (N : ℕ) (F : ContinuousPeriodic) : ContinuousPeriodic :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    AddCircle.fourierCoeff F k • AddCircle.fourier k

def circleFejer (N : ℕ) (F : ContinuousPeriodic) : ContinuousPeriodic :=
  ((N+1 : ℝ)⁻¹) • ∑ j ∈ Finset.range (N+1), circlePartial j F

theorem circle_pullback_integrable (F : ContinuousPeriodic) :
    CDIntegrable (-Real.pi) Real.pi
      (fun x : ℝ => F (x : AddCircle (2*Real.pi))) :=
  cdintegrable_continuousOn _ _ fourier_interval_nonempty.le _
    (F.continuous.comp (AddCircle.continuous_mk' _)).continuousOn

theorem circle_partial_pullback (F : ContinuousPeriodic) (N : ℕ) (x : ℝ) :
    circlePartial N F (x : AddCircle (2*Real.pi)) =
      FourierSumD (fun y : ℝ => F (y : AddCircle (2*Real.pi))) N x := by
  unfold circlePartial FourierSumD
  simp only [ContinuousMap.coe_sum,Finset.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    fourier_coeff_circle_bridge F (circle_pullback_integrable F),fourier_monomial_circle]

theorem circle_fejer_pullback (F : ContinuousPeriodic) (N : ℕ) (x : ℝ) :
    circleFejer N F (x : AddCircle (2*Real.pi)) =
      FejerAverageD (fun y : ℝ => F (y : AddCircle (2*Real.pi))) N x := by
  unfold circleFejer FejerAverageD
  simp only [ContinuousMap.smul_apply,ContinuousMap.coe_sum,Finset.sum_apply,
    circle_partial_pullback,Complex.real_smul,Complex.ofReal_inv,Nat.cast_add,Nat.cast_one,one_div]
  push_cast
  rfl

theorem circle_function_integrable (F : ContinuousPeriodic) :
    Integrable F AddCircle.haarAddCircle :=
  F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem circle_partial_add (N : ℕ) (F G : ContinuousPeriodic) :
    circlePartial N (F+G)=circlePartial N F+circlePartial N G := by
  unfold circlePartial
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  change AddCircle.fourierCoeff ((F : AddCircle (2*Real.pi) → ℂ)+(G : AddCircle (2*Real.pi) → ℂ)) k • _ = _
  rw [AddCircle.fourierCoeff_add (circle_function_integrable F) (circle_function_integrable G),
    Pi.add_apply,add_smul]

theorem circle_partial_smul (N : ℕ) (z : ℂ) (F : ContinuousPeriodic) :
    circlePartial N (z • F)=z • circlePartial N F := by
  unfold circlePartial
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  change AddCircle.fourierCoeff (z • (F : AddCircle (2*Real.pi) → ℂ)) k • _ = _
  rw [AddCircle.fourierCoeff_const_smul,smul_assoc]

theorem circle_fejer_add (N : ℕ) (F G : ContinuousPeriodic) :
    circleFejer N (F+G)=circleFejer N F+circleFejer N G := by
  simp only [circleFejer,circle_partial_add,Finset.sum_add_distrib,smul_add]

theorem circle_fejer_smul (N : ℕ) (z : ℂ) (F : ContinuousPeriodic) :
    circleFejer N (z • F)=z • circleFejer N F := by
  simp only [circleFejer,circle_partial_smul,← Finset.smul_sum]
  exact smul_comm _ _ _

theorem circle_fejer_contraction (N : ℕ) (F : ContinuousPeriodic) :
    ‖circleFejer N F‖≤‖F‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg F)]
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [circle_fejer_pullback]
    exact fejer_average_bound_D _ (circle_pullback_integrable F) N y ‖F‖ (norm_nonneg _)
      (fun t ht => ContinuousMap.norm_coe_le_norm F _)

def circleFejerLinear (N : ℕ) : ContinuousPeriodic →ₗ[ℂ] ContinuousPeriodic where
  toFun := circleFejer N
  map_add' := circle_fejer_add N
  map_smul' := circle_fejer_smul N

def circleFejerOperator (N : ℕ) : ContinuousPeriodic →L[ℂ] ContinuousPeriodic :=
  (circleFejerLinear N).mkContinuous 1
    (fun F => by simpa [circleFejerLinear] using circle_fejer_contraction N F)

theorem circle_fejer_opNorm_le (N : ℕ) : ‖circleFejerOperator N‖≤1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem circle_partial_monomial (N : ℕ) (k : ℤ) :
    circlePartial N (AddCircle.fourier k) =
      if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then AddCircle.fourier k else 0 := by
  classical
  unfold circlePartial
  rw [AddCircle.fourierCoeff_fourier]
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
  · rw [if_pos hk,Finset.sum_eq_single k]
    · simp [Pi.single_apply]
    · intro j hj hjk
      simp [Pi.single_apply,hjk]
    · exact fun h => False.elim (h hk)
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : j≠k := fun h => hk (h ▸ hj)
    simp [Pi.single_apply,hjk]

theorem circle_fejer_zero_monomial (N : ℕ) :
    circleFejerOperator N (AddCircle.fourier 0)=AddCircle.fourier 0 := by
  change circleFejer N (AddCircle.fourier 0)=_
  unfold circleFejer
  simp only [circle_partial_monomial,Finset.mem_Icc,neg_nonpos.mpr (Int.natCast_nonneg _),
    Int.natCast_nonneg,true_and,if_true,Finset.sum_const,Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  have h : (N+1 : ℝ)≠0 := by positivity
  push_cast
  rw [inv_mul_cancel₀ h,one_smul]

-- The operator has norm exactly one, since it fixes the constant mode.
theorem p14_6_opNorm_D (N : ℕ) : ‖circleFejerOperator N‖=1 := by
  apply le_antisymm (circle_fejer_opNorm_le N)
  have h := (circleFejerOperator N).le_opNorm (AddCircle.fourier 0)
  rw [circle_fejer_zero_monomial,AddCircle.fourier_norm,mul_one] at h
  exact h

theorem circle_partial_monomial_limit (k : ℤ) :
    Tendsto (fun N : ℕ => circlePartial N (AddCircle.fourier k)) atTop
      (𝓝 (AddCircle.fourier k)) := by
  apply tendsto_const_nhds.congr'
  refine eventually_atTop.mpr ⟨k.natAbs,?_⟩
  intro N hN
  change AddCircle.fourier k = circlePartial N (AddCircle.fourier k)
  rw [circle_partial_monomial,if_pos]
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

theorem circle_fejer_monomial_limit (k : ℤ) :
    Tendsto (fun N : ℕ => circleFejerOperator N (AddCircle.fourier k)) atTop
      (𝓝 (AddCircle.fourier k)) := by
  have h := (circle_partial_monomial_limit k).cesaro_smul.comp (tendsto_add_atTop_nat 1)
  simpa [circleFejerOperator,circleFejerLinear,circleFejer,Function.comp_def,Nat.cast_add] using h

theorem circle_fejer_span_limit (F : ContinuousPeriodic)
    (hF : F ∈ Submodule.span ℂ (Set.range (@AddCircle.fourier (2*Real.pi)))) :
    Tendsto (fun N : ℕ => circleFejerOperator N F) atTop (𝓝 F) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨k,rfl⟩
    exact circle_fejer_monomial_limit k
  · simpa only [map_zero] using (tendsto_const_nhds (x := (0 : ContinuousPeriodic)))
  · intro F G hF hG hFt hGt
    simpa only [map_add] using hFt.add hGt
  · intro z F hF hFt
    simpa only [map_smul] using hFt.const_smul z

-- Alternative proof of Fejer's theorem using Stone-Weierstrass density and
-- boundedness of the averages, instead of the localization estimate.
theorem circle_fejer_limit (F : ContinuousPeriodic) :
    Tendsto (fun N : ℕ => circleFejerOperator N F) atTop (𝓝 F) := by
  let S := Submodule.span ℂ (Set.range (@AddCircle.fourier (2*Real.pi)))
  have hD : Dense (S : Set ContinuousPeriodic) := by
    intro x
    have hx : x ∈ S.topologicalClosure := by
      rw [show S.topologicalClosure = ⊤ from AddCircle.span_fourier_closure_eq_top]
      trivial
    exact hx
  exact uniform_approximation_from_dense (circleFejerOperator) S hD 1 zero_le_one
    circle_fejer_opNorm_le (fun y hy => circle_fejer_span_limit y hy) F

theorem t14_3_fejer_D (f : ℝ → ℂ) (hf : Continuous f)
    (hp : Function.Periodic f (2*Real.pi)) :
    TendstoUniformly (FejerAverageD f) f atTop := by
  let F := periodicLift f hf hp
  have h := circle_fejer_limit F
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp h) ε hε] with N hN x
  have hb := ContinuousMap.norm_coe_le_norm (circleFejerOperator N F-F)
    (x : AddCircle (2*Real.pi))
  rw [dist_eq_norm] at hN
  have hh := hb.trans_lt hN
  change ‖circleFejer N F (x : AddCircle (2*Real.pi))-F (x : AddCircle (2*Real.pi))‖<ε at hh
  rw [circle_fejer_pullback] at hh
  simpa only [F,periodicLift_apply,dist_eq_norm,norm_sub_rev] using hh

-- Finite trigonometric-polynomial approximation from the actual Fejer
-- averages. The span argument is also available directly via the library.
theorem c14_4_trig_approx_D (f : ℝ → ℂ) (hf : Continuous f)
    (hp : Function.Periodic f (2*Real.pi)) (ε : ℝ) (hε : 0<ε) :
    ∃ S : Finset ℤ, ∃ c : ℤ → ℂ, ∀ x : ℝ, ‖f x-FourierPolyD S c x‖<ε := by
  let F := periodicLift f hf hp
  let S := Submodule.span ℂ (Set.range (@AddCircle.fourier (2*Real.pi)))
  have hF : F ∈ closure (S : Set ContinuousPeriodic) := by
    change F ∈ S.topologicalClosure
    rw [show S.topologicalClosure=⊤ from AddCircle.span_fourier_closure_eq_top]
    trivial
  obtain ⟨G,hG,hnear⟩ := Metric.mem_closure_iff.mp hF ε hε
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hG
  refine ⟨c.support,c,?_⟩
  intro x
  have hval : G (x : AddCircle (2*Real.pi))=FourierPolyD c.support c x := by
    rw [← hc]
    simp only [Finsupp.sum,FunLike.coe_sum,Finset.sum_apply,smul_apply,smul_eq_mul,FourierPolyD]
    apply Finset.sum_congr rfl
    intro k hk
    rw [fourier_monomial_circle]
  have hb := ContinuousMap.norm_coe_le_norm (F-G) (x : AddCircle (2*Real.pi))
  have hnear' : ‖F-G‖<ε := by simpa [dist_eq_norm,norm_sub_rev] using hnear
  have hh := hb.trans_lt hnear'
  change ‖F (x : AddCircle (2*Real.pi))-G (x : AddCircle (2*Real.pi))‖<ε at hh
  simpa only [F,periodicLift_apply,hval] using hh

theorem c14_4_fourier_unique_D (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hpf : Function.Periodic f (2*Real.pi)) (hpg : Function.Periodic g (2*Real.pi))
    (h : ∀ k, FourierCoeffD f k=FourierCoeffD g k) : f=g := by
  have hsum (N : ℕ) (x : ℝ) : FejerAverageD f N x=FejerAverageD g N x := by
    unfold FejerAverageD FourierSumD
    simp only [h]
  funext x
  have h1 := (t14_3_fejer_D f hf hpf).tendsto_at x
  have h2 := (t14_3_fejer_D g hg hpg).tendsto_at x
  exact tendsto_nhds_unique h1 (h2.congr (fun N => (hsum N x).symm))
end FejerOnCircle



-- Dirichlet sine identity, including the undivided identity at zeros.
theorem expMode_pair (k : ℤ) (t : ℝ) :
    ExpMode k t+ExpMode (-k) t = 2*(Real.cos ((k : ℝ)*t) : ℂ) := by
  unfold ExpMode
  have h1 : (k : ℂ)*(t : ℂ) = (((k : ℝ)*t : ℝ) : ℂ) := by push_cast; ring
  rw [Int.cast_neg,neg_mul,h1,Complex.exp_mul_I,Complex.exp_mul_I,
    Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos]
  ring

theorem dirichlet_even (N : ℕ) (t : ℝ) :
    DirichletKernel N (-t)=DirichletKernel N t := by
  induction N with
  | zero => simp [dirichlet_zero_index]
  | succ n ih =>
    rw [dirichlet_succ,dirichlet_succ,ih]
    have h (k : ℤ) : ExpMode k (-t)=ExpMode (-k) t := by
      unfold ExpMode
      push_cast
      congr 1
      ring
    rw [h,h]
    rw [show -((n : ℤ)+1)=-(n : ℤ)-1 by ring,
      show -(-(n : ℤ)-1)=(n : ℤ)+1 by ring]
    ring

theorem dirichlet_sine_mul (N : ℕ) (t : ℝ) :
    DirichletKernel N t*(Real.sin (t/2) : ℂ) =
      (Real.sin (((N : ℝ)+1/2)*t) : ℂ) := by
  induction N with
  | zero => rw [dirichlet_zero_index,one_mul]; norm_num; congr 2; ring
  | succ n ih =>
    rw [dirichlet_succ,show -(n : ℤ)-1 = -((n : ℤ)+1) by ring,
      add_assoc,expMode_pair,add_mul,ih]
    push_cast
    have hs : Real.sin (((n : ℝ)+1+1/2)*t) -
        Real.sin (((n : ℝ)+1/2)*t) =
        2*Real.cos (((n : ℝ)+1)*t)*Real.sin (t/2) := by
      rw [show ((n : ℝ)+1+1/2)*t=((n : ℝ)+1)*t+t/2 by ring,
        show ((n : ℝ)+1/2)*t=((n : ℝ)+1)*t-t/2 by ring,
        Real.sin_add,Real.sin_sub]
      ring
    have hc := congrArg (fun x : ℝ => (x : ℂ)) hs
    push_cast at hc
    linear_combination -hc

theorem dirichlet_sine_ratio (N : ℕ) (t : ℝ) (ht : Real.sin (t/2) ≠ 0) :
    DirichletKernel N t =
      (Real.sin (((N : ℝ)+1/2)*t) : ℂ)/(Real.sin (t/2) : ℂ) :=
  (eq_div_iff (Complex.ofReal_ne_zero.mpr ht)).2 (dirichlet_sine_mul N t)

theorem expMode_periodic (k : ℤ) : Function.Periodic (ExpMode k) (2*Real.pi) := by
  intro t
  unfold ExpMode
  rw [← fourier_monomial_circle,← fourier_monomial_circle,AddCircle.coe_add_period]

theorem dirichlet_periodic (N : ℕ) :
    Function.Periodic (DirichletKernel N) (2*Real.pi) := by
  intro t
  unfold DirichletKernel
  apply Finset.sum_congr rfl
  intro k hk
  exact expMode_periodic k t

theorem fejer_periodic (N : ℕ) :
    Function.Periodic (FejerKernel N) (2*Real.pi) := by
  intro t
  unfold FejerKernel
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact dirichlet_periodic j t

-- A periodic Darboux integrable function is interval integrable everywhere
-- in the library's sense. This is used only inside the alternate proof.
theorem periodic_interval_integrable_D (f : ℝ → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f)
    (hp : Function.Periodic f (2*Real.pi)) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  have hi := (complex_darboux_interval_bridge _ _ fourier_interval_nonempty.le f hf).1
  have hi' : IntervalIntegrable f volume (-Real.pi) (-Real.pi+2*Real.pi) := by
    rwa [show -Real.pi+2*Real.pi=Real.pi by ring]
  exact hp.intervalIntegrable (by positivity : 2*Real.pi≠0) hi' a b

theorem periodic_reflected_integral (f K : ℝ → ℂ) (x : ℝ)
    (hf : Function.Periodic f (2*Real.pi))
    (hK : Function.Periodic K (2*Real.pi)) :
    (∫ y in -Real.pi..Real.pi, f y*K (x-y)) =
      ∫ t in -Real.pi..Real.pi, f (x-t)*K t := by
  let g (t : ℝ) := f (x-t)*K t
  have hg : Function.Periodic g (2*Real.pi) := by
    intro t
    change f (x-(t+2*Real.pi))*K (t+2*Real.pi)=f (x-t)*K t
    rw [hK t,show x-(t+2*Real.pi)=x-t-2*Real.pi by ring]
    have h := hf (x-t-2*Real.pi)
    rw [sub_add_cancel] at h
    rw [← h]
  have hcomp : (fun y => f y*K (x-y)) = fun y => g (x-y) := by
    funext y
    dsimp [g]
    rw [show x-(x-y)=y by ring]
  rw [hcomp,intervalIntegral.integral_comp_sub_left]
  have h := hg.intervalIntegral_add_eq (x-Real.pi) (-Real.pi)
  rw [show x-Real.pi+2*Real.pi=x- -Real.pi by ring,
    show -Real.pi+2*Real.pi=Real.pi by ring] at h
  exact h

theorem fourier_sum_reflected_integral (f : ℝ → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f)
    (hp : Function.Periodic f (2*Real.pi)) (N : ℕ) (x : ℝ) :
    FourierSumD f N x = (1/(2*(Real.pi : ℂ)))*
      (∫ t in -Real.pi..Real.pi, f (x-t)*DirichletKernel N t) := by
  have hK : Continuous (fun y : ℝ => DirichletKernel N (x-y)) :=
    (dirichlet_kernel_continuous N).comp (show Continuous (fun y : ℝ => x-y) by fun_prop)
  have hi := cdintegrable_mul _ _ fourier_interval_nonempty.le _ _ hf
    (cdintegrable_continuousOn _ _ fourier_interval_nonempty.le _ hK.continuousOn)
  rw [fourier_sum_kernel_D f hf N x,
    (complex_darboux_interval_bridge _ _ fourier_interval_nonempty.le _ hi).2,
    periodic_reflected_integral f _ x hp (dirichlet_periodic N)]

theorem dirichlet_integral_normalized (N : ℕ) :
    (1/(2*(Real.pi : ℂ)))*(∫ t in -Real.pi..Real.pi, DirichletKernel N t)=1 := by
  have h := dirichlet_integral_shift_D N 0
  have hi : CDIntegrable (-Real.pi) Real.pi (fun y : ℝ => DirichletKernel N (0-y)) :=
    cdintegrable_continuousOn _ _ fourier_interval_nonempty.le _
      ((dirichlet_kernel_continuous N).comp (show Continuous (fun y : ℝ => 0-y) by fun_prop)).continuousOn
  rw [(complex_darboux_interval_bridge _ _ fourier_interval_nonempty.le _ hi).2] at h
  simpa only [zero_sub,dirichlet_even] using h

-- The oscillatory integral limit also holds on the library's interval
-- integral. Its only use here is a proof of the original Darboux-coefficient
-- theorem; the latter's Riemann integrability assumption is unchanged.
open scoped FourierTransform in
theorem osc_interval_eq_fourier (a b : ℝ) (hab : a ≤ b) (q : ℝ → ℂ) (freq : ℝ) :
    (∫ t in a..b, q t*Complex.exp ((freq : ℂ)*t*Complex.I)) =
      𝓕 ((Ioc a b).indicator q) (-freq/(2*Real.pi)) := by
  rw [intervalIntegral.integral_of_le hab,Real.fourier_real_eq_integral_exp_smul,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  by_cases ht : t ∈ Ioc a b
  · dsimp only
    rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht,smul_eq_mul,mul_comm (Complex.exp _)]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

  · dsimp only
    rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem ht,smul_zero]

theorem osc_interval_limit (a b : ℝ) (hab : a ≤ b) (q : ℝ → ℂ) :
    Tendsto (fun freq : ℝ => ∫ t in a..b, q t*Complex.exp ((freq : ℂ)*t*Complex.I))
      (cocompact ℝ) (𝓝 0) := by
  have hscale : Tendsto (fun freq : ℝ => -freq/(2*Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    have ht : Tendsto (fun freq : ℝ => ‖freq‖) (cocompact ℝ) atTop :=
      tendsto_norm_cocompact_atTop
    have hn : Tendsto (fun freq : ℝ => ‖-freq/(2*Real.pi)‖) (cocompact ℝ) atTop := by
      simpa only [norm_div,norm_neg,Real.norm_eq_abs,abs_of_pos (show 0<2*Real.pi by positivity)]
        using ht.atTop_div_const (show 0<2*Real.pi by positivity)
    have hh := tendsto_norm_atTop_iff_cobounded.mp hn
    rwa [Metric.cobounded_eq_cocompact] at hh
  have ht := (Real.zero_at_infty_fourier ((Ioc a b).indicator q)).comp hscale
  exact ht.congr (fun freq => (osc_interval_eq_fourier a b hab q freq).symm)

theorem sine_osc_interval_limit (a b : ℝ) (hab : a ≤ b) (q : ℝ → ℂ)
    (hq : IntervalIntegrable q volume a b) :
    Tendsto (fun freq : ℝ => ∫ t in a..b, q t*(Real.sin (freq*t) : ℂ))
      atTop (𝓝 0) := by
  let E (freq : ℝ) := ∫ t in a..b, q t*Complex.exp ((freq : ℂ)*t*Complex.I)
  have hpos : Tendsto E atTop (𝓝 0) :=
    (osc_interval_limit a b hab q).mono_left atTop_le_cocompact
  have hneg : Tendsto (fun freq : ℝ => E (-freq)) atTop (𝓝 0) := by
    apply (osc_interval_limit a b hab q).comp
    exact tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact
  have h := (hpos.sub hneg).div_const (2*Complex.I)
  have he (freq : ℝ) :
      (E freq-E (-freq))/(2*Complex.I) =
        ∫ t in a..b, q t*(Real.sin (freq*t) : ℂ) := by
    have hi (l : ℝ) : IntervalIntegrable
        (fun t => q t*Complex.exp ((l : ℂ)*t*Complex.I)) volume a b :=
      hq.mul_continuousOn (by fun_prop)
    dsimp [E]
    rw [← intervalIntegral.integral_sub (hi freq) (hi (-freq)),div_eq_mul_inv,
      ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t ht
    have h1 : (freq : ℂ)*(t : ℂ) = (((freq*t : ℝ)) : ℂ) := by push_cast; ring
    dsimp only
    rw [Complex.ofReal_neg,neg_mul,h1,Complex.exp_mul_I,Complex.exp_mul_I,
      Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_sin]
    field_simp [Complex.I_ne_zero]
    ring
  simpa only [sub_self,zero_div] using h.congr he

-- The symmetric quotient is bounded on (0,pi] under precisely the local
-- one-sided linear estimate and global boundedness of the periodic function.
def PointFourierQuotient (f : ℝ → ℂ) (x : ℝ) (p m : ℂ) (t : ℝ) : ℂ :=
  (f (x+t)-p+ (f (x-t)-m))/(Real.sin (t/2) : ℂ)

theorem pointFourier_quotient_bound (f : ℝ → ℂ) (x : ℝ) (p m : ℂ)
    (M C δ : ℝ) (hM : 0≤M) (hC : 0<C) (hδ : 0<δ)
    (hb : ∀ y, ‖f y‖≤M)
    (hl : ∀ t, 0<t → t<δ → ‖f (x+t)-p‖+‖f (x-t)-m‖≤C*t)
    (t : ℝ) (ht : t ∈ Ioc 0 Real.pi) :
    ‖PointFourierQuotient f x p m t‖ ≤
      max (C*Real.pi) ((2*M+‖p‖+‖m‖)*Real.pi/δ) := by
  have hs : 0<Real.sin (t/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
    (by linarith [ht.2,Real.pi_pos])
  have hsin := Real.mul_le_sin (show 0≤t/2 by linarith [ht.1])
    (show t/2≤Real.pi/2 by linarith [ht.2])
  have hden : t≤Real.pi*Real.sin (t/2) := by
    have h' := mul_le_mul_of_nonneg_left hsin Real.pi_pos.le
    have he : Real.pi*(2/Real.pi*(t/2))=t := by field_simp [Real.pi_ne_zero]
    rw [he] at h'
    exact h'
  unfold PointFourierQuotient
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  apply (div_le_iff₀ hs).2
  by_cases h : t<δ
  · calc
      _ ≤ ‖f (x+t)-p‖+‖f (x-t)-m‖ := norm_add_le _ _
      _ ≤ C*t := hl t ht.1 h
      _ ≤ (C*Real.pi)*Real.sin (t/2) := by nlinarith [mul_le_mul_of_nonneg_left hden hC.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le
  · let L := 2*M+‖p‖+‖m‖
    have hL : 0≤L := by dsimp [L]; positivity
    have hD : δ≤Real.pi*Real.sin (t/2) := (le_of_not_gt h).trans hden
    calc
      _ ≤ ‖f (x+t)-p‖+‖f (x-t)-m‖ := norm_add_le _ _
      _ ≤ L := by
        have h1 := norm_sub_le (f (x+t)) p
        have h2 := norm_sub_le (f (x-t)) m
        dsimp [L]
        linarith [hb (x+t),hb (x-t)]
      _ ≤ (L*Real.pi/δ)*Real.sin (t/2) := by
        -- Multiply the lower bound for the sine by L/δ.
        have hh := mul_le_mul_of_nonneg_left hD (div_nonneg hL hδ.le)
        rw [div_mul_cancel₀ _ hδ.ne'] at hh
        convert hh using 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le



theorem pointFourier_quotient_integrable (f : ℝ → ℂ) (x : ℝ) (p m : ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f)
    (hp : Function.Periodic f (2*Real.pi))
    (M C δ : ℝ) (hM : 0≤M) (hC : 0<C) (hδ : 0<δ)
    (hb : ∀ y, ‖f y‖≤M)
    (hl : ∀ t, 0<t → t<δ → ‖f (x+t)-p‖+‖f (x-t)-m‖≤C*t) :
    IntervalIntegrable (PointFourierQuotient f x p m) volume 0 Real.pi := by
  have hplus : IntervalIntegrable (fun t => f (x+t)) volume 0 Real.pi := by
    simpa only [sub_self,add_sub_cancel_left] using
      (periodic_interval_integrable_D f hf hp x (x+Real.pi)).comp_add_left x
  have hminus : IntervalIntegrable (fun t => f (x-t)) volume 0 Real.pi := by
    simpa only [sub_self,sub_sub_cancel] using
      (periodic_interval_integrable_D f hf hp x (x-Real.pi)).comp_sub_left x
  have hnum := (hplus.sub (intervalIntegrable_const (c := p))).add
    (hminus.sub (intervalIntegrable_const (c := m)))
  let μ : Measure ℝ := volume.restrict (Ioc 0 Real.pi)
  letI : IsFiniteMeasure μ := dvolume_finite 0 Real.pi
  have hm : AEStronglyMeasurable (PointFourierQuotient f x p m) μ := by
    unfold PointFourierQuotient
    simp only [div_eq_mul_inv]
    exact hnum.aestronglyMeasurable.mul ((show Measurable (fun t : ℝ => ((Real.sin (t/2) : ℂ)⁻¹)) by fun_prop).aestronglyMeasurable)

  let B := max (C*Real.pi) ((2*M+‖p‖+‖m‖)*Real.pi/δ)
  have hi : Integrable (PointFourierQuotient f x p m) μ := by
    apply (integrable_const B).mono' hm
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact pointFourier_quotient_bound f x p m M C δ hM hC hδ hb hl t ht
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).2 hi

-- Exact oscillatory remainder for the original Riemann Fourier partial
-- sums. The isolated endpoint t=0 need not satisfy the quotient formula.
theorem pointFourier_remainder_D (f : ℝ → ℂ) (x : ℝ) (p m : ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f)
    (hp : Function.Periodic f (2*Real.pi)) (N : ℕ) :
    FourierSumD f N x-(p+m)/2 =
      (1/(2*(Real.pi : ℂ)))*
        (∫ t in 0..Real.pi,
          PointFourierQuotient f x p m t*(Real.sin (((N : ℝ)+1/2)*t) : ℂ)) := by
  let A := (p+m)/2
  let K := DirichletKernel N
  let h (t : ℝ) := (f (x-t)-A)*K t
  have hK : Continuous K := dirichlet_kernel_continuous N
  have hm : ∀ a b : ℝ, IntervalIntegrable (fun t => f (x-t)) volume a b := by
    intro a b
    have hi := (periodic_interval_integrable_D f hf hp (x-a) (x-b)).comp_sub_left x
    simpa only [sub_sub_cancel] using hi
  have hi (a b : ℝ) : IntervalIntegrable h volume a b :=
    ((hm a b).sub (intervalIntegrable_const (c := A))).mul_continuousOn hK.continuousOn
  have hneg : IntervalIntegrable (fun t => h (-t)) volume 0 Real.pi := by
    have hh := (hi 0 (-Real.pi)).comp_sub_left 0
    simpa only [zero_sub,neg_zero,neg_neg] using hh
  have hp' : IntervalIntegrable (fun t => f (x-t)*K t) volume (-Real.pi) Real.pi :=
    (hm _ _).mul_continuousOn hK.continuousOn
  have hA : IntervalIntegrable (fun t => A*K t) volume (-Real.pi) Real.pi :=
    (continuous_const.mul hK).continuousOn.intervalIntegrable
  have hnorm : (1/(2*(Real.pi : ℂ)))*(∫ t in -Real.pi..Real.pi, K t)=1 :=
    dirichlet_integral_normalized N
  have hfirst : FourierSumD f N x-A =
      (1/(2*(Real.pi : ℂ)))*(∫ t in -Real.pi..Real.pi, h t) := by
    rw [fourier_sum_reflected_integral f hf hp N x]
    have he : h = fun t => f (x-t)*K t-A*K t := by
      funext t
      dsimp [h]
      ring
    rw [he,intervalIntegral.integral_sub hp' hA,intervalIntegral.integral_const_mul]
    calc
      _ = (1/(2*(Real.pi : ℂ)))*(∫ t in -Real.pi..Real.pi, f (x-t)*K t) -
          A*((1/(2*(Real.pi : ℂ)))*(∫ t in -Real.pi..Real.pi, K t)) := by rw [hnorm,mul_one]
      _ = _ := by ring
  have hsplit : (∫ t in -Real.pi..Real.pi, h t) =
      ∫ t in 0..Real.pi, (h (-t)+h t) := by
    rw [intervalIntegral.integral_add hneg (hi _ _),intervalIntegral.integral_comp_neg]
    simp only [neg_zero]
    exact (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm
  have hpoint : Set.EqOn (fun t => h (-t)+h t)
      (fun t => PointFourierQuotient f x p m t*(Real.sin (((N : ℝ)+1/2)*t) : ℂ))
      (Ioo 0 Real.pi) := by
    intro t ht
    have hs : Real.sin (t/2)≠0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2,Real.pi_pos])).ne'
    dsimp [h,K,A,PointFourierQuotient]
    rw [sub_neg_eq_add,dirichlet_even,dirichlet_sine_ratio N t hs]
    ring
  rw [hfirst,hsplit,intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le hpoint]

theorem t13_4_pointwise_D (f : ℝ → ℂ) (x : ℝ) (p m : ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f)
    (hp : Function.Periodic f (2*Real.pi))
    (hb : ∃ M : ℝ, 0≤M ∧ ∀ y, ‖f y‖≤M)
    (hl : ∃ δ C : ℝ, 0<δ ∧ 0<C ∧
      ∀ t, 0<t → t<δ → ‖f (x+t)-p‖+‖f (x-t)-m‖≤C*t) :
    Tendsto (fun N : ℕ => FourierSumD f N x) atTop (𝓝 ((p+m)/2)) := by
  obtain ⟨M,hM,hb⟩ := hb
  obtain ⟨δ,C,hδ,hC,hl⟩ := hl
  have hq := pointFourier_quotient_integrable f x p m hf hp M C δ hM hC hδ hb hl
  have hfreq : Tendsto (fun N : ℕ => (N : ℝ)+1/2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hosc := (sine_osc_interval_limit 0 Real.pi Real.pi_pos.le
    (PointFourierQuotient f x p m) hq).comp hfreq
  have ht : Tendsto (fun N : ℕ => FourierSumD f N x-(p+m)/2) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := (1/(2*(Real.pi : ℂ))))).mul hosc
    rw [mul_zero] at hh
    exact hh.congr (fun N => (pointFourier_remainder_D f x p m hf hp N).symm)
  simpa using ht.add (tendsto_const_nhds (x := (p+m)/2))

-- The one-sided limits are already consequences of the local linear
-- estimate. In the printed theorem they are additionally stated explicitly.
theorem c13_5_differentiable_D (f : ℝ → ℂ) (x : ℝ) (d : ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f)
    (hp : Function.Periodic f (2*Real.pi))
    (hb : ∃ M : ℝ, 0≤M ∧ ∀ y, ‖f y‖≤M)
    (hd : HasDerivAt f d x) :
    Tendsto (fun N : ℕ => FourierSumD f N x) atTop (𝓝 (f x)) := by
  have hlocal := differentiable_local_linear_bound f x d hd
  have ht := t13_4_pointwise_D f x (f x) (f x) hf hp hb hlocal
  convert ht using 1 <;> ring

theorem fourier_sum_sub_D (f g : ℝ → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f)
    (hg : CDIntegrable (-Real.pi) Real.pi g) (N : ℕ) (x : ℝ) :
    FourierSumD (fun y => f y-g y) N x=FourierSumD f N x-FourierSumD g N x := by
  unfold FourierSumD
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [fourier_coeff_sub_D f g hf hg,sub_mul]

theorem c13_7_localization_D (f g : ℝ → ℂ) (x : ℝ)
    (hf : CDIntegrable (-Real.pi) Real.pi f)
    (hg : CDIntegrable (-Real.pi) Real.pi g)
    (hpf : Function.Periodic f (2*Real.pi))
    (hpg : Function.Periodic g (2*Real.pi))
    (hbf : ∃ M : ℝ, 0≤M ∧ ∀ y, ‖f y‖≤M)
    (hbg : ∃ M : ℝ, 0≤M ∧ ∀ y, ‖g y‖≤M)
    (h : ∃ δ : ℝ, 0<δ ∧ ∀ y, |y-x|<δ → f y=g y) :
    Tendsto (fun N : ℕ => FourierSumD f N x-FourierSumD g N x) atTop (𝓝 0) := by
  let u (y : ℝ) := f y-g y
  have hu := cdintegrable_sub _ _ fourier_interval_nonempty.le f g hf hg
  have hpu : Function.Periodic u (2*Real.pi) := fun y => by dsimp [u]; rw [hpf y,hpg y]
  obtain ⟨M,hM,hbf⟩ := hbf
  obtain ⟨L,hL,hbg⟩ := hbg
  have hbu : ∃ B : ℝ, 0≤B ∧ ∀ y, ‖u y‖≤B :=
    ⟨M+L,add_nonneg hM hL,fun y => (norm_sub_le _ _).trans (add_le_add (hbf y) (hbg y))⟩
  obtain ⟨δ,hδ,he⟩ := h
  have hlocal : ∃ δ C : ℝ, 0<δ ∧ 0<C ∧
      ∀ t, 0<t → t<δ → ‖u (x+t)-0‖+‖u (x-t)-0‖≤C*t :=
    ⟨δ,1,hδ,zero_lt_one,by
      intro t ht htd
      simpa only [u,sub_zero,one_mul] using localization_difference_bound f g x δ hδ he t ht htd⟩
  have ht := t13_4_pointwise_D u x 0 0 hu hpu hbu hlocal
  simp only [zero_add,zero_div] at ht
  exact ht.congr (fun N => fourier_sum_sub_D f g hf hg N x)



-- Restriction, translation and joining of Darboux partitions.
-- These lemmas preserve the actual Riemann integrability predicate, not
-- merely its consequence of Bochner interval integrability.
theorem dosc_nonneg (f : ℝ → ℝ) (l u M : ℝ) (hlu : l≤u)
    (hf : ∀ x ∈ Icc l u, |f x|≤M) : 0≤DOsc f l u := by
  have hh := dlocal_diff_le_osc f l u M hf l l ⟨le_rfl,hlu⟩ ⟨le_rfl,hlu⟩
  simpa using hh

theorem dpart_gap_nonneg {a b : ℝ} (f : ℝ → ℝ) (hf : DBounded a b f)
    (P : DPartition a b) (i : ℕ) (hi : i<P.n) :
    0≤DOsc f (P.point i) (P.point (i+1))*DPartWidth P i := by
  obtain ⟨M,hM,h⟩ := hf
  exact mul_nonneg (dosc_nonneg f _ _ M (P.mono (by omega))
    (fun x hx => h x (dpart_interval_subset P hi hx))) (dpart_width_nonneg P i)

theorem dintegrable_restrict_D (a b u v : ℝ) (huv : u≤v)
    (hsub : Icc u v ⊆ Icc a b) (f : ℝ → ℝ) (hf : DIntegrable a b f) :
    DIntegrable u v f := by
  classical
  have ha : u ∈ Icc a b := hsub ⟨le_rfl,huv⟩
  have hb : v ∈ Icc a b := hsub ⟨huv,le_rfl⟩
  have hab : a≤b := ha.1.trans ha.2
  obtain ⟨M,hM,hMf⟩ := hf.1
  have hbnd : DBounded u v f := ⟨M,hM,fun x hx => hMf x (hsub hx)⟩
  apply (dgap_criterion u v huv f hbnd).2
  intro ε hε
  obtain ⟨P,hP⟩ := (dgap_criterion a b hab f hf.1).1 hf ε hε
  let S := insert u (insert v (DNodes P))
  have hSa : a ∈ S := by
    have h := dnodes_mem P (Nat.zero_le P.n)
    rw [P.first] at h
    simp [S,h]
  have hSb : b ∈ S := by
    have h := dnodes_mem P le_rfl
    rw [P.last] at h
    simp [S,h]
  obtain ⟨Q,hQ⟩ := dpartition_of_nodes a b S hSa hSb (by
    intro x hx
    simp only [S,Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact ha
    · exact hb
    · exact dnodes_bounds P hx)
  have href : DNodes P ⊆ DNodes Q := by
    rw [hQ]
    intro x hx
    simp [S,hx]
  have hgap : DSum true f Q-DSum false f Q<ε := by
    have h := dsum_refinement f hf.1 P Q href
    linarith [h.1,h.2]
  have hu : u ∈ DNodes Q := by rw [hQ]; simp [S]
  have hv : v ∈ DNodes Q := by rw [hQ]; simp [S]
  obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp hu
  obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hv
  have hi' : i≤Q.n := by have := Finset.mem_range.mp hi; omega
  have hj' : j≤Q.n := by have := Finset.mem_range.mp hj; omega
  have hij : i≤j := by
    by_contra hn
    have hlt : j < i := by omega
    have hh := (Q.strict_step j (by omega)).trans_le (Q.mono (show j + 1 ≤ i by omega))
    rw [hej,hei] at hh
    exact (not_lt_of_ge huv) hh
  let R : DPartition u v :=
    ⟨j-i,fun k => Q.point (i+k),fun k l hkl => Q.mono (Nat.add_le_add_left hkl i),
      by simpa using hei,by simpa [Nat.add_sub_of_le hij] using hej,
      fun k hk => by
        have hh := Q.strict_step (i+k) (by omega)
        simpa only [Nat.add_assoc] using hh⟩
  refine ⟨R,?_⟩
  rw [dsum_gap_eq_osc f R,dsum_gap_eq_osc f Q] at *
  apply lt_of_le_of_lt _ hgap
  let F (k : ℕ) := DOsc f (Q.point k) (Q.point (k+1))*DPartWidth Q k
  have hshift : (∑ k ∈ Finset.range R.n, DOsc f (R.point k) (R.point (k+1))*DPartWidth R k)
      = ∑ k ∈ Finset.range (j-i), F (i+k) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [R,F,DPartWidth,Nat.add_assoc]
  rw [hshift]
  have h1 : (∑ k ∈ Finset.range j, F k) =
      (∑ k ∈ Finset.range i, F k)+∑ k ∈ Finset.range (j-i), F (i+k) := by
    have h := Finset.sum_range_add F i (j-i)
    simpa [Nat.add_sub_of_le hij,Nat.add_comm] using h
  have hnon : 0≤∑ k ∈ Finset.range i, F k :=
    Finset.sum_nonneg (fun k hk => dpart_gap_nonneg f hf.1 Q k (by have := Finset.mem_range.mp hk; omega))
  have h2 : (∑ k ∈ Finset.range j, F k)≤∑ k ∈ Finset.range Q.n, F k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hj')
    intro k hk _
    exact dpart_gap_nonneg f hf.1 Q k (Finset.mem_range.mp hk)
  linarith

theorem dintegrable_join_D (a b c : ℝ) (hab : a≤b) (hbc : b≤c)
    (f : ℝ → ℝ) (hf : DIntegrable a b f) (hg : DIntegrable b c f) :
    DIntegrable a c f := by
  obtain ⟨M,hM,hMf⟩ := hf.1
  obtain ⟨N,hN,hNg⟩ := hg.1
  have hbnd : DBounded a c f := by
    refine ⟨max M N,hM.trans (le_max_left _ _),?_⟩
    intro x hx
    by_cases h : x≤b
    · exact (hMf x ⟨hx.1,h⟩).trans (le_max_left _ _)
    · exact (hNg x ⟨(le_of_not_ge h),hx.2⟩).trans (le_max_right _ _)
  apply (dgap_criterion a c (hab.trans hbc) f hbnd).2
  intro ε hε
  obtain ⟨P,hP⟩ := (dgap_criterion a b hab f hf.1).1 hf (ε/2) (by linarith)
  obtain ⟨Q,hQ⟩ := (dgap_criterion b c hbc f hg.1).1 hg (ε/2) (by linarith)
  let r (k : ℕ) := if k≤P.n then P.point k else Q.point (k-P.n)
  have hrQ (k : ℕ) : r (P.n+k)=Q.point k := by
    by_cases hk : k=0
    · subst k
      simp [r,P.last,Q.first]
    · rw [show r (P.n+k)=Q.point (P.n+k-P.n) by
        simp [r,show ¬P.n+k≤P.n by omega]]
      simp
  have hrP (k : ℕ) (hk : k≤P.n) : r k=P.point k := if_pos hk
  have hmono : Monotone r := by
    intro i j hij
    by_cases hj : j≤P.n
    · rw [hrP i (hij.trans hj),hrP j hj]
      exact P.mono hij
    · by_cases hi : i≤P.n
      · rw [hrP i hi,show r j=Q.point (j-P.n) by simp [r,hj]]
        calc
          _ ≤ P.point P.n := P.mono hi
          _ = Q.point 0 := P.last.trans Q.first.symm
          _ ≤ _ := Q.mono (Nat.zero_le _)
      · simp only [r,if_neg hi,if_neg hj]
        exact Q.mono (Nat.sub_le_sub_right hij _)
  have hstrict (k : ℕ) (hk : k<P.n+Q.n) : r k<r (k+1) := by
    by_cases h : k<P.n
    · rw [hrP k h.le,hrP (k+1) (by omega)]
      exact P.strict_step k h
    · have he : k=P.n+(k-P.n) := by omega
      have he' : k+1=P.n+(k-P.n+1) := by omega
      rw [he,hrQ,show P.n+(k-P.n)+1=P.n+(k-P.n+1) by omega,hrQ]
      exact Q.strict_step _ (by omega)
  let R : DPartition a c := ⟨P.n+Q.n,r,hmono,by rw [hrP 0 (Nat.zero_le _),P.first],
    by rw [hrQ,Q.last],hstrict⟩
  refine ⟨R,?_⟩
  rw [dsum_gap_eq_osc f R,dsum_gap_eq_osc f P,dsum_gap_eq_osc f Q] at *
  change (∑ k ∈ Finset.range (P.n+Q.n), DOsc f (r k) (r (k+1))*(r (k+1)-r k))<ε
  rw [Finset.sum_range_add]
  have h1 : (∑ k ∈ Finset.range P.n, DOsc f (r k) (r (k+1))*(r (k+1)-r k)) =
      ∑ k ∈ Finset.range P.n, DOsc f (P.point k) (P.point (k+1))*DPartWidth P k := by
    apply Finset.sum_congr rfl
    intro k hk
    have h := Finset.mem_range.mp hk
    rw [hrP k h.le,hrP (k+1) (by omega)]
    rfl
  have h2 : (∑ k ∈ Finset.range Q.n, DOsc f (r (P.n+k)) (r (P.n+k+1))*
      (r (P.n+k+1)-r (P.n+k))) =
      ∑ k ∈ Finset.range Q.n, DOsc f (Q.point k) (Q.point (k+1))*DPartWidth Q k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.add_assoc,hrQ,hrQ]
    rfl
  rw [h1,h2]
  linarith

theorem dintegrable_translate_D (a b : ℝ) (hab : a≤b) (f : ℝ → ℝ)
    (hf : DIntegrable a b f) (d : ℝ) :
    DIntegrable (a-d) (b-d) (fun x => f (x+d)) := by
  obtain ⟨M,hM,hMf⟩ := hf.1
  have hbnd : DBounded (a-d) (b-d) (fun x => f (x+d)) :=
    ⟨M,hM,fun x hx => hMf _ ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩
  apply (dgap_criterion _ _ (by linarith : a-d≤b-d) _ hbnd).2
  intro ε hε
  obtain ⟨P,hP⟩ := (dgap_criterion a b hab f hf.1).1 hf ε hε
  let Q : DPartition (a-d) (b-d) := ⟨P.n,fun k => P.point k-d,
    fun i j hij => sub_le_sub_right (P.mono hij) _,by rw [P.first],by rw [P.last],
    fun i hi => sub_lt_sub_right (P.strict_step i hi) _⟩
  have he (k : ℕ) :
      (fun x => f (x+d)) '' Icc (Q.point k) (Q.point (k+1)) =
        f '' Icc (P.point k) (P.point (k+1)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x+d,⟨by dsimp [Q] at hx; linarith [hx.1],
        by dsimp [Q] at hx; linarith [hx.2]⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x-d,⟨by dsimp [Q]; linarith [hx.1],by dsimp [Q]; linarith [hx.2]⟩,?_⟩
      simp [sub_add_cancel]
  have hsum (upper : Bool) : DSum upper (fun x => f (x+d)) Q=DSum upper f P := by
    unfold DSum
    apply Finset.sum_congr rfl
    intro k hk
    unfold DLocal
    rw [he]
    congr 1
    dsimp [DPartWidth,Q]
    ring
  exact ⟨Q,by rw [hsum true,hsum false]; exact hP⟩

theorem dintegrable_reflect_D (a b : ℝ) (hab : a≤b) (f : ℝ → ℝ)
    (hf : DIntegrable a b f) (d : ℝ) :
    DIntegrable (d-b) (d-a) (fun x => f (d-x)) := by
  obtain ⟨M,hM,hMf⟩ := hf.1
  have hbnd : DBounded (d-b) (d-a) (fun x => f (d-x)) :=
    ⟨M,hM,fun x hx => hMf _ ⟨by linarith [hx.2],by linarith [hx.1]⟩⟩
  apply (dgap_criterion _ _ (by linarith : d-b≤d-a) _ hbnd).2
  intro ε hε
  obtain ⟨P,hP⟩ := (dgap_criterion a b hab f hf.1).1 hf ε hε
  let Q : DPartition (d-b) (d-a) := ⟨P.n,fun k => d-P.point (P.n-k),
    fun i j hij => sub_le_sub_left (P.mono (Nat.sub_le_sub_left hij _)) _,
    by simp [P.last],by simp [P.first],fun i hi => by
      apply sub_lt_sub_left
      have hh := P.strict_step (P.n-(i+1)) (by omega)
      rwa [show P.n-(i+1)+1=P.n-i by omega] at hh⟩
  have he (k : ℕ) (hk : k<P.n) :
      (fun x => f (d-x)) '' Icc (Q.point k) (Q.point (k+1)) =
        f '' Icc (P.point (P.n-1-k)) (P.point (P.n-1-k+1)) := by
    have h1 : P.n-k=P.n-1-k+1 := by omega
    have h2 : P.n-(k+1)=P.n-1-k := by omega
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨d-x,⟨?_,?_⟩,rfl⟩
      · dsimp [Q] at hx; rw [← h2]; linarith [hx.2]
      · dsimp [Q] at hx; rw [← h1]; linarith [hx.1]
    · rintro ⟨x,hx,rfl⟩
      refine ⟨d-x,⟨?_,?_⟩,?_⟩
      · dsimp [Q]; rw [h1]; linarith [hx.2]
      · dsimp [Q]; rw [h2]; linarith [hx.1]
      · simp [sub_sub_cancel]
  have hsum (upper : Bool) : DSum upper (fun x => f (d-x)) Q=DSum upper f P := by
    unfold DSum
    rw [← Finset.sum_range_reflect (fun k => DLocal upper f (P.point k) (P.point (k+1))*DPartWidth P k) P.n]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k<P.n := Finset.mem_range.mp hk
    unfold DLocal
    rw [he k hk']
    congr 1
    dsimp [DPartWidth,Q]
    rw [show P.n-k=P.n-1-k+1 by omega,show P.n-(k+1)=P.n-1-k by omega]
    ring
  exact ⟨Q,by rw [hsum true,hsum false]; exact hP⟩



-- Shift a full period by an arbitrary real amount. Reduce the starting
-- point by an integer period, then join two subintervals of a period.
theorem dintegrable_periodic_D (a T x : ℝ) (hT : 0<T) (f : ℝ → ℝ)
    (hf : DIntegrable a (a+T) f) (hp : Function.Periodic f T) :
    DIntegrable x (x+T) f := by
  let k : ℤ := ⌊(x-a)/T⌋
  let y : ℝ := x-(k : ℝ)*T
  have hk₁ : (k : ℝ) ≤ (x-a)/T := Int.floor_le _
  have hk₂ : (x-a)/T < (k : ℝ)+1 := Int.lt_floor_add_one _
  have hy₁ : a≤y := by
    have h := (le_div_iff₀ hT).mp hk₁
    dsimp [y]
    linarith
  have hy₂ : y≤a+T := by
    have h := (div_lt_iff₀ hT).mp hk₂
    dsimp [y]
    linarith
  have hleft : DIntegrable y (a+T) f :=
    dintegrable_restrict_D a (a+T) y (a+T) hy₂
      (fun z hz => ⟨hy₁.trans hz.1,hz.2⟩) f hf
  have hright : DIntegrable a y f :=
    dintegrable_restrict_D a (a+T) a y hy₁
      (fun z hz => ⟨hz.1,hz.2.trans hy₂⟩) f hf
  have hshift := dintegrable_translate_D a y hy₁ f hright (-T)
  have he : (fun t => f (t+ -T))=f := by
    funext t
    have hh := hp (t-T)
    rw [sub_add_cancel] at hh
    simpa [sub_eq_add_neg] using hh.symm
  rw [he,sub_neg_eq_add,sub_neg_eq_add] at hshift
  have hy := dintegrable_join_D y (a+T) (y+T) hy₂ (by linarith) f hleft hshift
  have hx := dintegrable_translate_D y (y+T) (by linarith) f hy (-(k : ℝ)*T)
  have hperiod : (fun t => f (t+ -(k : ℝ)*T)) = f := by
    funext t
    simpa only [Int.cast_neg] using hp.int_mul (-k) t
  rw [hperiod,show y-(-(k : ℝ)*T)=x by dsimp [y]; ring,
    show y+T-(-(k : ℝ)*T)=x+T by dsimp [y]; ring] at hx
  exact hx

theorem cdintegrable_periodic_D (a T x : ℝ) (hT : 0<T) (f : ℝ → ℂ)
    (hf : CDIntegrable a (a+T) f) (hp : Function.Periodic f T) :
    CDIntegrable x (x+T) f :=
  ⟨dintegrable_periodic_D a T x hT _ hf.1 (fun t => congrArg Complex.re (hp t)),
    dintegrable_periodic_D a T x hT _ hf.2 (fun t => congrArg Complex.im (hp t))⟩

theorem p12_2_periodic_exact_D (a T x : ℝ) (hT : 0<T) (f : ℝ → ℂ)
    (hf : CDIntegrable a (a+T) f) (hp : Function.Periodic f T) :
    CDIntegrable x (x+T) f ∧ CDIntegral a (a+T) f=CDIntegral x (x+T) f := by
  have hx := cdintegrable_periodic_D a T x hT f hf hp
  exact ⟨hx,p12_2_periodic_D T a x hT f hp hf hx⟩

theorem cdintegrable_periodic_reflection_D (f : ℝ → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f)
    (hp : Function.Periodic f (2*Real.pi)) (x : ℝ) :
    CDIntegrable (-Real.pi) Real.pi (fun t => f (x-t)) := by
  have hf' : CDIntegrable (-Real.pi) (-Real.pi+2*Real.pi) f := by
    rwa [show -Real.pi+2*Real.pi=Real.pi by ring]
  have hi := cdintegrable_periodic_D (-Real.pi) (2*Real.pi) (x-Real.pi)
    (by positivity) f hf' hp
  rw [show x-Real.pi+2*Real.pi=x+Real.pi by ring] at hi
  have h₁ := dintegrable_reflect_D (x-Real.pi) (x+Real.pi)
    (by linarith [Real.pi_pos]) _ hi.1 x
  have h₂ := dintegrable_reflect_D (x-Real.pi) (x+Real.pi)
    (by linarith [Real.pi_pos]) _ hi.2 x
  rw [show x-(x+Real.pi) = -Real.pi by ring,
    show x-(x-Real.pi)=Real.pi by ring] at h₁ h₂
  exact ⟨h₁,h₂⟩

-- Now the reflected convolution is Riemann integrable as well, so the
-- interval-integral identity can be transported back to the original definition.
theorem fourier_sum_convolution_D (f : ℝ → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f)
    (hp : Function.Periodic f (2*Real.pi)) (N : ℕ) (x : ℝ) :
    CDIntegrable (-Real.pi) Real.pi (fun t => f (x-t)*DirichletKernel N t) ∧
      FourierSumD f N x=PeriodicConvolutionD f (DirichletKernel N) x := by
  have hi := cdintegrable_mul _ _ fourier_interval_nonempty.le _ _
    (cdintegrable_periodic_reflection_D f hf hp x)
    (cdintegrable_continuousOn _ _ fourier_interval_nonempty.le _
      (dirichlet_kernel_continuous N).continuousOn)
  refine ⟨hi,?_⟩
  unfold PeriodicConvolutionD
  rw [(complex_darboux_interval_bridge _ _ fourier_interval_nonempty.le _ hi).2]
  exact fourier_sum_reflected_integral f hf hp N x

theorem dirichlet_value_zero_D (N : ℕ) : DirichletKernel N 0=(2*(N : ℂ)+1) := by
  induction N with
  | zero => simp [dirichlet_zero_index]
  | succ n ih =>
    rw [dirichlet_succ,ih]
    simp only [ExpMode,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,Nat.cast_succ]
    ring

theorem dirichlet_normalized_D (N : ℕ) :
    (1/(2*(Real.pi : ℂ)))*CDIntegral (-Real.pi) Real.pi (DirichletKernel N)=1 := by
  rw [(complex_darboux_interval_bridge _ _ fourier_interval_nonempty.le _
    (cdintegrable_continuousOn _ _ fourier_interval_nonempty.le _
      (dirichlet_kernel_continuous N).continuousOn)).2]
  exact dirichlet_integral_normalized N

theorem fejer_average_convolution_D (f : ℝ → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f)
    (hp : Function.Periodic f (2*Real.pi)) (N : ℕ) (x : ℝ) :
    CDIntegrable (-Real.pi) Real.pi (fun t => f (x-t)*FejerKernel N t) ∧
      FejerAverageD f N x=PeriodicConvolutionD f (FejerKernel N) x := by
  have hi := cdintegrable_mul _ _ fourier_interval_nonempty.le _ _
    (cdintegrable_periodic_reflection_D f hf hp x)
    (cdintegrable_continuousOn _ _ fourier_interval_nonempty.le _
      (fejer_kernel_continuous N).continuousOn)
  refine ⟨hi,?_⟩
  have hK : Continuous (fun y : ℝ => FejerKernel N (x-y)) :=
    (fejer_kernel_continuous N).comp (show Continuous (fun y : ℝ => x-y) by fun_prop)
  have hj := cdintegrable_mul _ _ fourier_interval_nonempty.le _ _ hf
    (cdintegrable_continuousOn _ _ fourier_interval_nonempty.le _ hK.continuousOn)
  unfold PeriodicConvolutionD
  rw [fejer_average_kernel_D f hf N x,
    (complex_darboux_interval_bridge _ _ fourier_interval_nonempty.le _ hj).2,
    (complex_darboux_interval_bridge _ _ fourier_interval_nonempty.le _ hi).2,
    periodic_reflected_integral f _ x hp (fejer_periodic N)]

theorem fejer_even_D (N : ℕ) (t : ℝ) : FejerKernel N (-t)=FejerKernel N t := by
  unfold FejerKernel
  congr 1
  exact Finset.sum_congr rfl (fun j _ => dirichlet_even j t)

theorem fejer_normalized_D (N : ℕ) :
    (1/(2*(Real.pi : ℂ)))*CDIntegral (-Real.pi) Real.pi (FejerKernel N)=1 := by
  have h := fejer_integral_shift_D N 0
  have he : (fun t => FejerKernel N (0-t))=FejerKernel N := by
    funext t
    rw [zero_sub,fejer_even_D]
  rwa [he] at h



theorem sin_half_ne_of_nonperiod (t : ℝ)
    (ht : ∀ k : ℤ, t ≠ (k : ℝ)*(2*Real.pi)) :
    Real.sin (t/2)≠0 := by
  intro h
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp h
  apply ht k
  linarith

theorem dirichlet_ratio_nonperiod_D (N : ℕ) (t : ℝ)
    (ht : ∀ k : ℤ, t ≠ (k : ℝ)*(2*Real.pi)) :
    DirichletKernel N t =
      (Real.sin (((N : ℝ)+1/2)*t) : ℂ)/(Real.sin (t/2) : ℂ) :=
  dirichlet_sine_ratio N t (sin_half_ne_of_nonperiod t ht)

theorem fejer_ratio_nonperiod_D (N : ℕ) (t : ℝ)
    (ht : ∀ k : ℤ, t ≠ (k : ℝ)*(2*Real.pi)) :
    FejerKernel N t =
      ((Real.sin (((N+1 : ℕ) : ℝ)*t/2)^2 /
        ((N+1 : ℝ)*Real.sin (t/2)^2) : ℝ) : ℂ) := by
  rw [fejer_square_identity,fejer_sine_ratio N t (sin_half_ne_of_nonperiod t ht)]

-- Counting the occurrences of a mode in the average of symmetric sums.
-- A mode k occurs exactly for j in [|k|,N].
theorem symmetric_mode_mem_iff (k : ℤ) (j : ℕ) :
    k ∈ Finset.Icc (-(j : ℤ)) (j : ℤ) ↔ k.natAbs≤j := by
  rw [Finset.mem_Icc]
  omega

theorem dirichlet_extend_sum (j N : ℕ) (hj : j≤N) (t : ℝ) :
    DirichletKernel j t =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        if k.natAbs≤j then ExpMode k t else 0 := by
  classical
  let S := Finset.Icc (-(j : ℤ)) (j : ℤ)
  let U := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsub : S ⊆ U := by
    intro k hk
    exact (symmetric_mode_mem_iff k N).2 (((symmetric_mode_mem_iff k j).1 hk).trans hj)
  calc
    DirichletKernel j t = ∑ k ∈ S, ExpMode k t := rfl
    _ = ∑ k ∈ S, (if k.natAbs≤j then ExpMode k t else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [if_pos ((symmetric_mode_mem_iff k j).1 hk)]
    _ = _ := by
      apply Finset.sum_subset hsub
      intro k hk hks
      rw [if_neg (fun h => hks ((symmetric_mode_mem_iff k j).2 h))]

theorem mode_occurrence_sum (k : ℤ) (N : ℕ) (hk : k.natAbs≤N) (z : ℂ) :
    (∑ j ∈ Finset.range (N+1), if k.natAbs≤j then z else 0) =
      ((N+1-k.natAbs : ℕ) : ℂ)*z := by
  classical
  let T := (Finset.range (N+1)).filter (fun j => k.natAbs≤j)
  have he : T=Finset.Ico k.natAbs (N+1) := by
    ext j
    simp only [T,Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    tauto
  rw [← Finset.sum_filter]
  change (∑ j ∈ T, z)=_
  rw [he,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]

theorem fejer_weighted_sum_D (N : ℕ) (t : ℝ) :
    FejerKernel N t =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1-((k.natAbs : ℕ) : ℂ)/(N+1 : ℂ))*ExpMode k t := by
  classical
  let U := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have he : (∑ j ∈ Finset.range (N+1),DirichletKernel j t) =
      ∑ j ∈ Finset.range (N+1),∑ k ∈ U,
        if k.natAbs≤j then ExpMode k t else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    exact dirichlet_extend_sum j N (by have := Finset.mem_range.mp hj; omega) t
  unfold FejerKernel
  rw [he,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := (symmetric_mode_mem_iff k N).1 hk
  rw [mode_occurrence_sum k N hk' (ExpMode k t),
    Nat.cast_sub (show k.natAbs≤N+1 by omega),Nat.cast_add,Nat.cast_one]
  have hN : (N+1 : ℂ)≠0 := by
    exact_mod_cast (show N+1≠0 by omega)
  field_simp [hN]




-- Real Fourier coefficients in the original integral convention.
def RealFourierA (f : ℝ → ℝ) (k : ℤ) : ℝ :=
  (1/Real.pi)*DIntegral (-Real.pi) Real.pi false (fun x => f x*Real.cos ((k : ℝ)*x))

def RealFourierB (f : ℝ → ℝ) (k : ℤ) : ℝ :=
  (1/Real.pi)*DIntegral (-Real.pi) Real.pi false (fun x => f x*Real.sin ((k : ℝ)*x))

theorem cdintegrable_ofReal_D (a b : ℝ) (hab : a≤b) (f : ℝ → ℝ)
    (hf : DIntegrable a b f) : CDIntegrable a b (fun x => (f x : ℂ)) := by
  constructor
  · simpa only [Complex.ofReal_re] using hf
  · simpa only [Complex.ofReal_im] using dintegrable_const a b hab 0

theorem expMode_euler_D (k : ℤ) (x : ℝ) :
    ExpMode k x = (Real.cos ((k : ℝ)*x) : ℂ)+
      (Real.sin ((k : ℝ)*x) : ℂ)*Complex.I := by
  unfold ExpMode
  have he : (k : ℂ)*(x : ℂ) = (((k : ℝ)*x : ℝ) : ℂ) := by push_cast; rfl
  rw [he,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]





theorem p12_5_coeff_formula_D (f : ℝ → ℝ) (hf : DIntegrable (-Real.pi) Real.pi f) (k : ℤ) :
    FourierCoeffD (fun x => (f x : ℂ)) k =
      ((RealFourierA f k : ℂ)-(RealFourierB f k : ℂ)*Complex.I)/2 := by
  have hcos : DIntegrable (-Real.pi) Real.pi (fun x => f x*Real.cos ((k : ℝ)*x)) :=
    dintegrable_mul _ _ fourier_interval_nonempty.le _ _ hf
      (dintegrable_continuousOn _ _ fourier_interval_nonempty.le _ (by fun_prop))
  have hsin : DIntegrable (-Real.pi) Real.pi (fun x => f x*Real.sin ((k : ℝ)*x)) :=
    dintegrable_mul _ _ fourier_interval_nonempty.le _ _ hf
      (dintegrable_continuousOn _ _ fourier_interval_nonempty.le _ (by fun_prop))
  have he (x : ℝ) :
      (f x : ℂ)*Complex.exp (-(k : ℂ)*x*Complex.I) =
        ((f x*Real.cos ((k : ℝ)*x) : ℝ) : ℂ)-
          ((f x*Real.sin ((k : ℝ)*x) : ℝ) : ℂ)*Complex.I := by
    rw [← Int.cast_neg]
    change (f x : ℂ)*ExpMode (-k) x=_
    rw [expMode_euler_D,Int.cast_neg,neg_mul,Real.cos_neg,Real.sin_neg]
    push_cast
    ring
  have hr : (fun x : ℝ => ((f x : ℂ)*Complex.exp (-(k : ℂ)*x*Complex.I)).re) =
      fun x => f x*Real.cos ((k : ℝ)*x) := by
    funext x
    calc
      _ = (((f x * Real.cos ((k : ℝ)*x) : ℝ) : ℂ) - ((f x * Real.sin ((k : ℝ)*x) : ℝ) : ℂ)*Complex.I).re := congrArg Complex.re (he x)
      _ = _ := by simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero]

  have hi : (fun x : ℝ => ((f x : ℂ)*Complex.exp (-(k : ℂ)*x*Complex.I)).im) =
      fun x => -(f x*Real.sin ((k : ℝ)*x)) := by
    funext x
    calc
      _ = (((f x * Real.cos ((k : ℝ)*x) : ℝ) : ℂ) - ((f x * Real.sin ((k : ℝ)*x) : ℝ) : ℂ)*Complex.I).im := congrArg Complex.im (he x)
      _ = _ := by simp only [Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_mul,add_zero,zero_sub]

  unfold FourierCoeffD CDIntegral RealFourierA RealFourierB
  rw [hr,hi,dintegral_neg _ _ fourier_interval_nonempty.le false _ hsin.1]
  simp only [Bool.not_false]
  rw [← hsin.2]

  push_cast
  ring

theorem p12_5_conj_exact_D (f : ℝ → ℝ) (hf : DIntegrable (-Real.pi) Real.pi f) (k : ℤ) :
    FourierCoeffD (fun x => (f x : ℂ)) (-k) =
      star (FourierCoeffD (fun x => (f x : ℂ)) k) := by
  apply p12_5_conj_d
  have hi := cdintegrable_ofReal_D _ _ fourier_interval_nonempty.le f hf
  exact cdintegrable_mul _ _ fourier_interval_nonempty.le _ _ hi
    (cdintegrable_continuousOn _ _ fourier_interval_nonempty.le _ (by fun_prop))

theorem realFourier_zero_B (f : ℝ → ℝ) : RealFourierB f 0=0 := by
  unfold RealFourierB
  simp [dintegral_real_zero _ _ fourier_interval_nonempty.le]

theorem realFourier_pair_D (f : ℝ → ℝ) (hf : DIntegrable (-Real.pi) Real.pi f)
    (k : ℤ) (x : ℝ) :
    FourierCoeffD (fun y => (f y : ℂ)) k*ExpMode k x+
      FourierCoeffD (fun y => (f y : ℂ)) (-k)*ExpMode (-k) x =
      ((RealFourierA f k*Real.cos ((k : ℝ)*x)+
        RealFourierB f k*Real.sin ((k : ℝ)*x) : ℝ) : ℂ) := by
  rw [p12_5_conj_exact_D f hf k,p12_5_coeff_formula_D f hf k,
    expMode_euler_D k x,expMode_euler_D (-k) x,Int.cast_neg,neg_mul,
    Real.cos_neg,Real.sin_neg]
  apply Complex.ext <;>
    simp [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring

theorem p12_5_real_sum_D (f : ℝ → ℝ) (hf : DIntegrable (-Real.pi) Real.pi f)
    (N : ℕ) (x : ℝ) :
    FourierSumD (fun y => (f y : ℂ)) N x =
      ((RealFourierA f 0/2+
        ∑ j ∈ Finset.range N,
          (RealFourierA f ((j+1 : ℕ) : ℤ)*Real.cos (((j+1 : ℕ) : ℝ)*x)+
           RealFourierB f ((j+1 : ℕ) : ℤ)*Real.sin (((j+1 : ℕ) : ℝ)*x)) : ℝ) : ℂ) := by
  induction N with
  | zero =>
    unfold FourierSumD
    simp [p12_5_coeff_formula_D f hf 0,realFourier_zero_B]
  | succ n ih =>
    let F := fun y : ℝ => (f y : ℂ)
    have hset : Finset.Icc (-((n+1 : ℕ) : ℤ)) ((n+1 : ℕ) : ℤ) =
        insert (-((n+1 : ℕ) : ℤ)) (insert ((n+1 : ℕ) : ℤ)
          (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc,Finset.mem_insert,Nat.cast_succ]
      omega
    have hs : FourierSumD F (n+1) x =
        FourierSumD F n x+
          (FourierCoeffD F ((n+1 : ℕ) : ℤ)*ExpMode ((n+1 : ℕ) : ℤ) x+
          FourierCoeffD F (-((n+1 : ℕ) : ℤ))*ExpMode (-((n+1 : ℕ) : ℤ)) x) := by
      unfold FourierSumD
      rw [hset,Finset.sum_insert (by simp [Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp [Finset.mem_Icc])]
      unfold ExpMode
      ring
    change FourierSumD F (n+1) x=_
    rw [hs,realFourier_pair_D f hf,ih,Finset.sum_range_succ]
    push_cast
    ring



-- Joining partitions does not require either restriction to be integrable.
theorem dpart_join_gap {a b c : ℝ} (f : ℝ → ℝ)
    (P : DPartition a b) (Q : DPartition b c) :
    ∃ R : DPartition a c, DSum true f R-DSum false f R =
      (DSum true f P-DSum false f P)+(DSum true f Q-DSum false f Q) := by
  let r (k : ℕ) := if k≤P.n then P.point k else Q.point (k-P.n)
  have hrQ (k : ℕ) : r (P.n+k)=Q.point k := by
    by_cases hk : k=0
    · subst k
      simp [r,P.last,Q.first]
    · rw [show r (P.n+k)=Q.point (P.n+k-P.n) by
        simp [r,show ¬P.n+k≤P.n by omega]]
      simp
  have hrP (k : ℕ) (hk : k≤P.n) : r k=P.point k := if_pos hk
  have hmono : Monotone r := by
    intro i j hij
    by_cases hj : j≤P.n
    · rw [hrP i (hij.trans hj),hrP j hj]
      exact P.mono hij
    · by_cases hi : i≤P.n
      · rw [hrP i hi,show r j=Q.point (j-P.n) by simp [r,hj]]
        calc
          _ ≤ P.point P.n := P.mono hi
          _ = Q.point 0 := P.last.trans Q.first.symm
          _ ≤ _ := Q.mono (Nat.zero_le _)
      · simp only [r,if_neg hi,if_neg hj]
        exact Q.mono (Nat.sub_le_sub_right hij _)
  have hstrict (k : ℕ) (hk : k<P.n+Q.n) : r k<r (k+1) := by
    by_cases h : k<P.n
    · rw [hrP k h.le,hrP (k+1) (by omega)]
      exact P.strict_step k h
    · have he : k=P.n+(k-P.n) := by omega
      have he' : k+1=P.n+(k-P.n+1) := by omega
      rw [he,hrQ,show P.n+(k-P.n)+1=P.n+(k-P.n+1) by omega,hrQ]
      exact Q.strict_step _ (by omega)
  let R : DPartition a c := ⟨P.n+Q.n,r,hmono,by rw [hrP 0 (Nat.zero_le _),P.first],
    by rw [hrQ,Q.last],hstrict⟩
  refine ⟨R,?_⟩
  rw [dsum_gap_eq_osc f R,dsum_gap_eq_osc f P,dsum_gap_eq_osc f Q]
  change (∑ k ∈ Finset.range (P.n+Q.n), DOsc f (r k) (r (k+1))*(r (k+1)-r k)) =
    (∑ k ∈ Finset.range P.n, DOsc f (P.point k) (P.point (k+1))*DPartWidth P k) +
    (∑ k ∈ Finset.range Q.n, DOsc f (Q.point k) (Q.point (k+1))*DPartWidth Q k)
  rw [Finset.sum_range_add]
  have h1 : (∑ k ∈ Finset.range P.n, DOsc f (r k) (r (k+1))*(r (k+1)-r k)) =
      ∑ k ∈ Finset.range P.n, DOsc f (P.point k) (P.point (k+1))*DPartWidth P k := by
    apply Finset.sum_congr rfl
    intro k hk
    have h := Finset.mem_range.mp hk
    rw [hrP k h.le,hrP (k+1) (by omega)]
    rfl
  have h2 : (∑ k ∈ Finset.range Q.n, DOsc f (r (P.n+k)) (r (P.n+k+1))*
      (r (P.n+k+1)-r (P.n+k))) =
      ∑ k ∈ Finset.range Q.n, DOsc f (Q.point k) (Q.point (k+1))*DPartWidth Q k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.add_assoc,hrQ,hrQ]
    rfl
  rw [h1,h2]

theorem dpart_gap_bound {a b : ℝ} (f : ℝ → ℝ) (P : DPartition a b)
    (M : ℝ) (hf : ∀ x ∈ Icc a b, |f x|≤M) :
    DSum true f P-DSum false f P≤2*M*(b-a) := by
  rw [dsum_gap_eq_osc,← dpart_sum_width P,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := fun x hx => hf x (dpart_interval_subset P (Finset.mem_range.mp hi) hx)
  have h1 := abs_le.mp (dlocal_bound true f _ _ M (P.mono (by omega)) h)
  have h2 := abs_le.mp (dlocal_bound false f _ _ M (P.mono (by omega)) h)
  apply mul_le_mul_of_nonneg_right _ (dpart_width_nonneg P i)
  unfold DOsc
  linarith [h1.2,h2.1]

-- Bounded functions continuous on the open interval need not have
-- one-sided limits at its endpoints. The two short end strips suffice.
theorem dintegrable_continuous_interior_D (a b : ℝ) (hab : a≤b)
    (f : ℝ → ℝ) (hb : DBounded a b f)
    (hc : ∀ x ∈ Ioo a b, ContinuousAt f x) :
    DIntegrable a b f := by
  obtain ⟨M,hM,hMf⟩ := hb
  apply (dgap_criterion a b hab f ⟨M,hM,hMf⟩).2
  intro ε hε
  by_cases he : a=b
  · subst b
    obtain ⟨P⟩ := dpart_nonempty hab
    exact ⟨P,(dpart_gap_bound f P M hMf).trans_lt (by simp [hε])⟩
  have hab' : a<b := lt_of_le_of_ne hab he
  let d := min ((b-a)/4) (ε/(16*(M+1)))
  have hd : 0<d := lt_min (by linarith) (div_pos hε (by positivity))
  have hd₁ : d≤(b-a)/4 := min_le_left _ _
  have hd₂ : d≤ε/(16*(M+1)) := min_le_right _ _
  have hm : a+d≤b-d := by linarith
  have hcm : ContinuousOn f (Icc (a+d) (b-d)) := by
    intro x hx
    exact (hc x ⟨by linarith [hx.1],by linarith [hx.2]⟩).continuousWithinAt
  have hmid := dintegrable_continuousOn _ _ hm f hcm
  obtain ⟨Q,hQ⟩ := (dgap_criterion _ _ hm f hmid.1).1 hmid (ε/2) (by linarith)
  obtain ⟨P⟩ := dpart_nonempty (show a≤a+d by linarith)
  obtain ⟨R⟩ := dpart_nonempty (show b-d≤b by linarith)
  have hP := dpart_gap_bound f P M (fun x hx => hMf x ⟨hx.1,by linarith [hx.2]⟩)
  have hR := dpart_gap_bound f R M (fun x hx => hMf x ⟨by linarith [hx.1],hx.2⟩)
  obtain ⟨L,hL⟩ := dpart_join_gap f P Q
  obtain ⟨U,hU⟩ := dpart_join_gap f L R
  have heps : d*(16*(M+1))≤ε := (le_div_iff₀ (by positivity)).mp hd₂
  have hsmall : 4*M*d<ε/2 := by
    nlinarith [mul_nonneg hM hd.le]
  refine ⟨U,?_⟩
  rw [hU,hL]
  nlinarith

-- Induction on a finite exceptional set. If a point lies in the open
-- interval, split there; endpoints are handled by the preceding lemma.
theorem dintegrable_finite_discontinuities_D (f : ℝ → ℝ) (S : Finset ℝ)
    (a b : ℝ) (hab : a≤b) (hb : DBounded a b f)
    (hc : ∀ x ∈ Ioo a b, x∉S → ContinuousAt f x) :
    DIntegrable a b f := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    exact dintegrable_continuous_interior_D a b hab f hb (fun x hx => hc x hx (by simp))
  | insert z S hz ih =>
    by_cases h : z∈Ioo a b
    · obtain ⟨M,hM,hMf⟩ := hb
      have hL : DIntegrable a z f := ih a z h.1.le
        ⟨M,hM,fun x hx => hMf x ⟨hx.1,hx.2.trans h.2.le⟩⟩
        (by
          intro x hx hxS
          apply hc x ⟨hx.1,hx.2.trans h.2⟩
          simp [hxS,ne_of_lt hx.2])
      have hR : DIntegrable z b f := ih z b h.2.le
        ⟨M,hM,fun x hx => hMf x ⟨h.1.le.trans hx.1,hx.2⟩⟩
        (by
          intro x hx hxS
          apply hc x ⟨h.1.trans hx.1,hx.2⟩
          simp [hxS,ne_of_gt hx.1])
      exact dintegrable_join_D a z b h.1.le h.2.le f hL hR
    · apply ih a b hab hb
      intro x hx hxS
      apply hc x hx
      have hne : x≠z := fun he => h (he ▸ hx)
      simp [hxS,hne]

theorem p15_2_piecewise_D (f : ℝ → ℂ)
    (hp : Function.Periodic f (2*Real.pi))
    (hb : ∃ M : ℝ, 0≤M ∧ ∀ x, ‖f x‖≤M)
    (hc : ∃ S : Finset ℝ, ∀ x ∈ Ioo (-Real.pi) Real.pi, x∉S → ContinuousAt f x) :
    CDIntegrable (-Real.pi) Real.pi f ∧
    Tendsto (fun N : ℕ => MeanSquareNormD (fun x => f x-FourierSumD f N x)) atTop (𝓝 0) ∧
    (2*Real.pi)⁻¹*DIntegral (-Real.pi) Real.pi false (fun x => ‖f x‖^2) =
      ∑' k : ℤ, ‖FourierCoeffD f k‖^2 := by
  obtain ⟨M,hM,hMf⟩ := hb
  obtain ⟨S,hS⟩ := hc
  have hr : DIntegrable (-Real.pi) Real.pi (fun x => (f x).re) :=
    dintegrable_finite_discontinuities_D _ S _ _ fourier_interval_nonempty.le
      ⟨M,hM,fun x _ => (Complex.abs_re_le_norm (f x)).trans (hMf x)⟩
      (fun x hx hxs => Complex.continuous_re.continuousAt.comp (hS x hx hxs))
  have hi : DIntegrable (-Real.pi) Real.pi (fun x => (f x).im) :=
    dintegrable_finite_discontinuities_D _ S _ _ fourier_interval_nonempty.le
      ⟨M,hM,fun x _ => (Complex.abs_im_le_norm (f x)).trans (hMf x)⟩
      (fun x hx hxs => Complex.continuous_im.continuousAt.comp (hS x hx hxs))
  have h : CDIntegrable (-Real.pi) Real.pi f := ⟨hr,hi⟩
  exact ⟨h,t15_1_exact_D f h⟩



-- Differentiating a periodic identity preserves the period.
theorem periodic_derivative_D (f : ℝ → ℂ) (T : ℝ)
    (hp : Function.Periodic f T) (hd : Differentiable ℝ f) :
    Function.Periodic (deriv f) T := by
  intro x
  have h := ((hd (x+T)).hasDerivAt).comp_add_const x T
  have he : (fun y => f (y+T))=f := funext hp
  rw [he] at h
  exact h.deriv.symm

theorem expMode_derivative_D (k : ℤ) (x : ℝ) :
    HasDerivAt (ExpMode k) (((k : ℂ)*Complex.I)*ExpMode k x) x := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hd := ((h.const_mul (k : ℂ)).mul_const Complex.I).cexp
  unfold ExpMode
  convert hd using 1 <;> simp only [mul_one] <;> ring


theorem fourier_coeff_continuous_integral_D (f : ℝ → ℂ) (hc : Continuous f) (k : ℤ) :
    FourierCoeffD f k=(1/(2*(Real.pi : ℂ)))*
      (∫ x in -Real.pi..Real.pi, f x*ExpMode (-k) x) := by
  have hi : CDIntegrable (-Real.pi) Real.pi
      (fun x => f x*Complex.exp (-(k : ℂ)*x*Complex.I)) :=
    cdintegrable_continuousOn _ _ fourier_interval_nonempty.le _ (by fun_prop)
  unfold FourierCoeffD
  rw [(complex_darboux_interval_bridge _ _ fourier_interval_nonempty.le _ hi).2]
  simp only [ExpMode,Int.cast_neg]

-- Integration by parts: the periodic boundary term vanishes.
theorem fourier_derivative_coeff_D (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2*Real.pi)) (k : ℤ) :
    FourierCoeffD (deriv f) k=((k : ℂ)*Complex.I)*FourierCoeffD f k := by
  let K := ExpMode (-k)
  let d := (-(k : ℂ))*Complex.I
  have hK : Continuous K := by
    change Continuous (fun t : ℝ => Complex.exp (((-k : ℤ) : ℂ)*t*Complex.I))
    fun_prop
  have hdK : ∀ x, HasDerivAt K (d*K x) x := by
    intro x
    simpa only [K,d,Int.cast_neg] using expMode_derivative_D (-k) x
  have hd : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
    ((hf.differentiable (by norm_num)) x).hasDerivAt
  have hdf : Continuous (deriv f) := hf.continuous_deriv_one
  have hleft : f Real.pi=f (-Real.pi) := by
    have h := hp (-Real.pi)
    rw [show -Real.pi+2*Real.pi=Real.pi by ring] at h
    exact h
  have hright : K Real.pi=K (-Real.pi) := by
    have h := expMode_periodic (-k) (-Real.pi)
    rwa [show -Real.pi+2*Real.pi=Real.pi by ring] at h
  have h := intervalIntegral.integral_deriv_mul_eq_sub (a := -Real.pi) (b := Real.pi)
    (fun x _ => hd x) (fun x _ => hdK x)
    hdf.continuousOn.intervalIntegrable
    (continuous_const.mul hK).continuousOn.intervalIntegrable
  rw [hleft,hright,sub_self] at h
  have hi₁ : IntervalIntegrable (fun x => deriv f x*K x) volume (-Real.pi) Real.pi :=
    (hdf.mul hK).continuousOn.intervalIntegrable
  have hi₂ : IntervalIntegrable (fun x => f x*(d*K x)) volume (-Real.pi) Real.pi :=
    (hf.continuous.mul (continuous_const.mul hK)).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_add hi₁ hi₂] at h
  have he : (fun x => f x*(d*K x))=fun x => d*(f x*K x) := by
    funext x; ring
  rw [he,intervalIntegral.integral_const_mul] at h
  rw [fourier_coeff_continuous_integral_D _ hdf,fourier_coeff_continuous_integral_D _ hf.continuous]
  change (1/(2*(Real.pi : ℂ)))*(∫ x in -Real.pi..Real.pi, deriv f x*K x)=
    ((k : ℂ)*Complex.I)*((1/(2*(Real.pi : ℂ)))*(∫ x in -Real.pi..Real.pi, f x*K x))
  have h' : (∫ x in -Real.pi..Real.pi, deriv f x*K x)=
      ((k : ℂ)*Complex.I)*(∫ x in -Real.pi..Real.pi, f x*K x) := by
    dsimp [d] at h
    linear_combination h
  rw [h']
  ring

theorem fourier_coeff_bound_continuous_D (f : ℝ → ℂ) (hf : Continuous f) (k : ℤ)
    (M : ℝ) (hM : 0≤M) (hb : ∀ x ∈ Icc (-Real.pi) Real.pi, ‖f x‖≤M) :
    ‖FourierCoeffD f k‖≤M := by
  rw [fourier_coeff_continuous_integral_D f hf k,norm_mul]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -Real.pi) (b := Real.pi) (C := M)
    (f := fun x => f x*ExpMode (-k) x) (by
      intro x hx
      rw [norm_mul,expMode_unit,mul_one]
      rw [uIoc_of_le fourier_interval_nonempty.le] at hx
      exact hb x ⟨hx.1.le,hx.2⟩)
  rw [show Real.pi- -Real.pi=2*Real.pi by ring,abs_of_pos (by positivity : 0<2*Real.pi)] at hI
  have hnorm : ‖(1/(2*(Real.pi : ℂ)))‖=(2*Real.pi)⁻¹ := by
    rw [norm_div,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    norm_num

  rw [hnorm]
  calc
    _ ≤ (2*Real.pi)⁻¹*(M*(2*Real.pi)) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = M := by field_simp [Real.pi_ne_zero]

theorem fourier_C2_decay_D (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hp : Function.Periodic f (2*Real.pi)) :
    ∃ M : ℝ, 0≤M ∧ ∀ k : ℤ, k≠0 → ‖FourierCoeffD f k‖≤M/(k : ℝ)^2 := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (deriv f) := by
    apply ContDiff.deriv'
    exact hf.of_le (by norm_num)
  have hper := periodic_derivative_D f _ hp (h1.differentiable (by norm_num))
  have hcont : Continuous (deriv (deriv f)) := h2.continuous_deriv_one
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hcont.norm.continuousOn
  let M := max B 0
  have hM : 0≤M := le_max_right _ _
  have hb : ∀ x ∈ Icc (-Real.pi) Real.pi, ‖deriv (deriv f) x‖≤M :=
    fun x hx => (hB ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  refine ⟨M,hM,?_⟩
  intro k hk
  have h := fourier_derivative_coeff_D (deriv f) h2 hper k
  rw [fourier_derivative_coeff_D f h1 hp k] at h
  have hnorm := congrArg norm h
  simp only [norm_mul,Complex.norm_I,mul_one] at hnorm
  have hnormk : ‖(k : ℂ)‖=|(k : ℝ)| := by
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  rw [hnormk] at hnorm
  have hh := fourier_coeff_bound_continuous_D _ hcont k M hM hb
  rw [hnorm] at hh
  have hkR : (k : ℝ)≠0 := by exact_mod_cast hk
  have hsq : 0<(k : ℝ)^2 := sq_pos_of_ne_zero hkR
  apply (le_div_iff₀ hsq).2
  calc
    ‖FourierCoeffD f k‖*(k : ℝ)^2 =
         |(k : ℝ)| * (|(k : ℝ)| * ‖FourierCoeffD f k‖) := by
      rw [← sq_abs (k : ℝ)]
      ring
    _ ≤ M := hh

theorem fourier_C2_abs_summable_D (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hp : Function.Periodic f (2*Real.pi)) :
    Summable (fun k : ℤ => ‖FourierCoeffD f k‖) := by
  obtain ⟨M,hM,hdecay⟩ := fourier_C2_decay_D f hf hp
  let e (k : ℤ) : ℝ := if k=0 then ‖FourierCoeffD f 0‖ else 0
  have he : Summable e := summable_of_ne_finset_zero (s := {0}) (by
    intro k hk
    simp [e,show k≠0 by simpa using hk])
  have hs : Summable (fun k : ℤ => M*(1/(k : ℝ)^2)) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1<(2 : ℕ))).mul_left M
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg _) _ (he.add hs)
  intro k
  by_cases hk : k=0
  · subst k
    simp [e]
  · simpa [e,hk,div_eq_mul_inv] using hdecay k hk

-- The final conclusion uses the library's uniqueness/convergence theorem
-- on the circle, with the exact Riemann Fourier coefficient bridge.
theorem t15_3_C2_exact_D (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hp : Function.Periodic f (2*Real.pi)) :
    Summable (fun k : ℤ => ‖FourierCoeffD f k‖) ∧
      (∀ x : ℝ, HasSum (fun k : ℤ => FourierCoeffD f k*ExpMode k x) (f x)) ∧
      TendstoUniformly (FourierSumD f) f atTop := by
  have hs := fourier_C2_abs_summable_D f hf hp
  letI : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  let F := periodicLift f hf.continuous hp
  have hcoeff (k : ℤ) : FourierCoeffD f k=AddCircle.fourierCoeff F k := by
    have h := fourier_coeff_circle_bridge F (circle_pullback_integrable F) k
    have he : (fun x : ℝ => F (x : AddCircle (2*Real.pi)))=f :=
      funext (periodicLift_apply f hf.continuous hp)
    rwa [he] at h
  have hsum : Summable (AddCircle.fourierCoeff F) := by
    apply Summable.of_norm
    simpa only [← hcoeff] using hs
  have hpoint (x : ℝ) : HasSum (fun k : ℤ => FourierCoeffD f k*ExpMode k x) (f x) := by
    have h := AddCircle.hasSum_fourier_series_apply_of_summable hsum
      (x : AddCircle (2*Real.pi))
    simpa only [← hcoeff,smul_eq_mul,fourier_monomial_circle,ExpMode,F,periodicLift_apply] using h
  refine ⟨hs,hpoint,?_⟩
  have hu := tendstoUniformly_tsum (f := fun k x => FourierCoeffD f k*ExpMode k x) hs
    (fun k x => by rw [norm_mul,expMode_unit,mul_one])
  have he : (fun x => ∑' k : ℤ, FourierCoeffD f k*ExpMode k x)=f :=
    funext (fun x => (hpoint x).tsum_eq)
  rw [he] at hu
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have h := symmetric_integer_intervals_tendsto.eventually
    ((Metric.tendstoUniformly_iff.mp hu) ε hε)
  filter_upwards [h] with N hN x
  simpa only [FourierSumD,ExpMode] using hN x



-- Pointwise nonzero functions can have zero mean-square norm.
-- The periodic spike is supported on a single point of the circle.
def PeriodicSpikeD (x : ℝ) : ℂ :=
  if ExpMode 1 x=1 then 1 else 0

theorem periodicSpike_periodic_D : Function.Periodic PeriodicSpikeD (2*Real.pi) := by
  intro x
  unfold PeriodicSpikeD
  rw [expMode_periodic 1 x]

theorem periodicSpike_zero_D : PeriodicSpikeD 0=1 := by
  simp [PeriodicSpikeD,ExpMode]

theorem periodicSpike_bound_D (x : ℝ) : ‖PeriodicSpikeD x‖≤1 := by
  unfold PeriodicSpikeD
  split <;> simp

theorem periodicSpike_off_zero_D (x : ℝ) (hx : x∈Icc (-Real.pi) Real.pi)
    (h₀ : x≠0) : PeriodicSpikeD x=0 := by
  have hs : Real.sin (x/2)≠0 := by
    intro h
    have h' := (Real.sin_eq_zero_iff_of_lt_of_lt
      (show -Real.pi<x/2 by linarith [hx.1,Real.pi_pos])
      (show x/2<Real.pi by linarith [hx.2,Real.pi_pos])).1 h
    apply h₀
    linarith
  have he : ExpMode 1 x≠1 := by
    intro h
    have hh := expMode_sub_one_norm x
    rw [h,sub_self,norm_zero] at hh
    have hh' : |Real.sin (x/2)|=0 := by linarith
    exact hs (abs_eq_zero.mp hh')
  simp [PeriodicSpikeD,he]

theorem periodicSpike_integrable_D : CDIntegrable (-Real.pi) Real.pi PeriodicSpikeD := by
  have hc : ∀ x ∈ Ioo (-Real.pi) Real.pi, x∉({0} : Finset ℝ) →
      ContinuousAt PeriodicSpikeD x := by
    intro x hx hxs
    have h₀ : x≠0 := by simpa using hxs
    have ho : IsOpen (Ioo (-Real.pi) Real.pi \ ({0} : Set ℝ)) :=
      isOpen_Ioo.sdiff isClosed_singleton
    have hm : Ioo (-Real.pi) Real.pi \ ({0} : Set ℝ) ∈ 𝓝 x :=
      ho.mem_nhds ⟨hx,by simpa using h₀⟩
    apply ContinuousAt.congr (continuousAt_const (y := (0 : ℂ)))
    filter_upwards [hm] with y hy
    exact (periodicSpike_off_zero_D y ⟨hy.1.1.le,hy.1.2.le⟩ (by simpa using hy.2)).symm
  exact (p15_2_piecewise_D PeriodicSpikeD periodicSpike_periodic_D
    ⟨1,zero_le_one,periodicSpike_bound_D⟩ ⟨{0},hc⟩).1

theorem d12_3_not_positive_definite_D :
    ∃ f : ℝ → ℂ, Function.Periodic f (2*Real.pi) ∧
      CDIntegrable (-Real.pi) Real.pi f ∧ f≠0 ∧ MeanSquareNormD f=0 := by
  refine ⟨PeriodicSpikeD,periodicSpike_periodic_D,periodicSpike_integrable_D,?_,?_⟩
  · intro h
    have hh := congrFun h 0
    rw [periodicSpike_zero_D] at hh
    exact one_ne_zero hh
  have hi := dintegrable_norm_sq _ _ fourier_interval_nonempty.le _
    periodicSpike_integrable_D
  have he : (∫ x in -Real.pi..Real.pi, ‖PeriodicSpikeD x‖^2)=0 := by
    rw [intervalIntegral.integral_of_le fourier_interval_nonempty.le]
    let μ : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
    have h₀ : ∀ᵐ x ∂μ, x≠0 := by
      rw [ae_iff]
      have hset : {x : ℝ | ¬ x≠0} = {0} := by ext x; simp
      rw [hset]
      dsimp [μ]
      rw [Measure.restrict_apply (measurableSet_singleton (0 : ℝ))]
      exact measure_mono_null Set.inter_subset_left (measure_singleton 0)
    have hEq : (fun x => ‖PeriodicSpikeD x‖^2) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [h₀,ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx hmem
      rw [periodicSpike_off_zero_D x ⟨hmem.1.le,hmem.2⟩ hx]
      simp
    change (∫ x, ‖PeriodicSpikeD x‖^2 ∂μ)=0
    rw [integral_congr_ae hEq]
    simp
  rw [meansquare_norm_eq_sqrt_D _ periodicSpike_integrable_D]
  unfold MeanSquareEnergyD
  rw [(darboux_interval_bridge _ _ fourier_interval_nonempty.le _ hi).2,he,mul_zero,Real.sqrt_zero]



-- The differentiated series, with its index shifted to start at zero.
def PowerDerivativeCoeffs (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (n+1 : ℂ)*a (n+1)

theorem powerDerivative_radius_D (a : ℕ → ℂ) :
    PowerRadius (PowerDerivativeCoeffs a)=PowerRadius a := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  let q := FormalMultilinearSeries.ofScalars ℂ (PowerDerivativeCoeffs a)
  change q.radius=p.radius
  apply le_antisymm
  · apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    have hs := q.summable_norm_mul_pow hr
    have htail : Summable (fun n : ℕ => ‖a (n+1)‖*(r : ℝ)^(n+1)) := by
      apply Summable.of_nonneg_of_le (fun n => by positivity) _ (hs.mul_left (r : ℝ))
      intro n
      rw [FormalMultilinearSeries.ofScalars_norm,PowerDerivativeCoeffs,norm_mul,pow_succ]
      have hn : 1≤‖(n+1 : ℂ)‖ := by
        rw [← Nat.cast_succ,Complex.norm_natCast]
        exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
      nlinarith [mul_le_mul_of_nonneg_right hn (show 0≤‖a (n+1)‖*(r : ℝ)^n*(r : ℝ) by positivity)]
    apply p.le_radius_of_summable_norm
    simp only [p,FormalMultilinearSeries.ofScalars_norm]
    exact (summable_nat_add_iff 1).mp htail
  · apply le_trans p.radius_le_radius_derivSeries
    apply FormalMultilinearSeries.radius_le_of_le
    intro n
    have hc := p.derivSeries_coeff_one n
    have hnorm : ‖p.derivSeries.coeff n 1‖=‖PowerDerivativeCoeffs a n‖ := by
      rw [hc,FormalMultilinearSeries.coeff_ofScalars]
      simp [PowerDerivativeCoeffs,nsmul_eq_mul]
    rw [FormalMultilinearSeries.ofScalars_norm,← hnorm]
    calc
      ‖p.derivSeries.coeff n 1‖ ≤ ‖p.derivSeries.coeff n‖ :=
        by simpa using (p.derivSeries.coeff n).le_opNorm (1 : ℂ)
      _ ≤ ‖p.derivSeries n‖ := by
         change ‖(p.derivSeries n) (fun _ => (1 : ℂ))‖ ≤ ‖p.derivSeries n‖
         simpa only [norm_one,Finset.prod_const,one_pow,mul_one] using
           ContinuousMultilinearMap.le_opNorm (p.derivSeries n) (fun _ => (1 : ℂ))

theorem powerSum_complex_derivative_D (a : ℕ → ℂ) (z : ℂ)
    (hz : (‖z‖₊ : ℝ≥0∞)<PowerRadius a) :
    HasDerivAt (PowerSum a 0) (PowerSum (PowerDerivativeCoeffs a) 0 z) z := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hd := p.hasDerivAt_sum (x := z) (by simpa [p,PowerRadius,eNorm_eq_nnNorm] using hz)
  have he : p.sum=PowerSum a 0 := by
    funext w
    simp only [p,FormalMultilinearSeries.sum,FormalMultilinearSeries.ofScalars_apply_eq,PowerSum,sub_zero,smul_eq_mul,mul_comm]
  rw [he] at hd
  convert hd using 1
  unfold PowerSum
  simp only [sub_zero,FormalMultilinearSeries.coeff_ofScalars,p,PowerDerivativeCoeffs,nsmul_eq_mul,smul_eq_mul]
  apply tsum_congr
  intro n
  push_cast
  ring

def RealPowerSumD (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  PowerSum a 0 (x : ℂ)

def HigherPowerCoeffsD (a : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => a
  | k+1 => PowerDerivativeCoeffs (HigherPowerCoeffsD a k)

theorem higherPower_radius_D (a : ℕ → ℂ) (k : ℕ) :
    PowerRadius (HigherPowerCoeffsD a k)=PowerRadius a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [HigherPowerCoeffsD,powerDerivative_radius_D,ih]

-- Rising consecutive product equals the falling product in the text,
-- with the original index n replaced by n+k.
theorem higherPower_coeff_D (a : ℕ → ℂ) (k n : ℕ) :
    HigherPowerCoeffsD a k n =
      (∏ j ∈ Finset.range k, ((n+j+1 : ℕ) : ℂ))*a (n+k) := by
  induction k generalizing n with
  | zero => simp [HigherPowerCoeffsD]
  | succ k ih =>
    rw [HigherPowerCoeffsD,PowerDerivativeCoeffs,ih,Finset.prod_range_succ']
    push_cast
    simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    ring

theorem realPower_derivative_D (a : ℕ → ℂ) (x : ℝ)
    (hx : (‖(x : ℂ)‖₊ : ℝ≥0∞)<PowerRadius a) :
    HasDerivAt (RealPowerSumD a)
      (RealPowerSumD (PowerDerivativeCoeffs a) x) x :=
  (powerSum_complex_derivative_D a (x : ℂ) hx).comp_ofReal

theorem t8_3_iterated_D (a : ℕ → ℂ) (k : ℕ) (x : ℝ)
    (hx : (‖(x : ℂ)‖₊ : ℝ≥0∞)<PowerRadius a) :
    iteratedDeriv k (RealPowerSumD a) x =
      RealPowerSumD (HigherPowerCoeffsD a k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {y : ℝ | (‖(y : ℂ)‖₊ : ℝ≥0∞)<PowerRadius a} := by
      exact isOpen_lt (by fun_prop) continuous_const
    have he : iteratedDeriv k (RealPowerSumD a) =ᶠ[𝓝 x]
        RealPowerSumD (HigherPowerCoeffsD a k) :=
      (show ∀ᶠ y : ℝ in 𝓝 x, (‖(y : ℂ)‖₊ : ℝ≥0∞) < PowerRadius a from hopen.mem_nhds hx).mono (fun y hy => ih y hy)
    have hd := realPower_derivative_D (HigherPowerCoeffsD a k) x
      (by rwa [higherPower_radius_D])
    exact (hd.congr_of_eventuallyEq he).deriv

theorem t8_3_formula_D (a : ℕ → ℂ) (k : ℕ) (x : ℝ)
    (hx : (‖(x : ℂ)‖₊ : ℝ≥0∞)<PowerRadius a) :
    iteratedDeriv k (RealPowerSumD a) x =
      ∑' n : ℕ, (∏ j ∈ Finset.range k, ((n+j+1 : ℕ) : ℂ))*
        a (n+k)*(x : ℂ)^n := by
  rw [t8_3_iterated_D a k x hx]
  simp only [RealPowerSumD,PowerSum,sub_zero,higherPower_coeff_D]

theorem t8_3_differentiable_all_D (a : ℕ → ℂ) (k : ℕ) (x : ℝ)
    (hx : (‖(x : ℂ)‖₊ : ℝ≥0∞)<PowerRadius a) :
    DifferentiableAt ℝ (iteratedDeriv k (RealPowerSumD a)) x := by
  have hopen : IsOpen {y : ℝ | (‖(y : ℂ)‖₊ : ℝ≥0∞)<PowerRadius a} := by
    exact isOpen_lt (by fun_prop) continuous_const
  have he : iteratedDeriv k (RealPowerSumD a) =ᶠ[𝓝 x]
      RealPowerSumD (HigherPowerCoeffsD a k) :=
    (show ∀ᶠ y : ℝ in 𝓝 x, (‖(y : ℂ)‖₊ : ℝ≥0∞) < PowerRadius a from hopen.mem_nhds hx).mono (fun y hy => t8_3_iterated_D a k y hy)
  exact ((realPower_derivative_D (HigherPowerCoeffsD a k) x
    (by rwa [higherPower_radius_D])).congr_of_eventuallyEq he).differentiableAt

theorem powerSum_zero_D (a : ℕ → ℂ) : PowerSum a 0 0=a 0 := by
  unfold PowerSum
  simp only [sub_self]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

theorem c8_4_real_complex_coeff_D (a : ℕ → ℂ)
    (hr : 0<PowerRadius a) (k : ℕ) :
    a k=iteratedDeriv k (RealPowerSumD a) 0/(k.factorial : ℂ) := by
  have hx : (‖((0 : ℝ) : ℂ)‖₊ : ℝ≥0∞)<PowerRadius a := by simpa using hr
  rw [t8_3_iterated_D a k 0 hx,RealPowerSumD,Complex.ofReal_zero,powerSum_zero_D,
    higherPower_coeff_D]
  have hf : (∏ j ∈ Finset.range k, ((0+j+1 : ℕ) : ℂ))=(k.factorial : ℂ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ,ih,Nat.factorial_succ]
      push_cast
      simp
      ring
  rw [hf]
  simp only [Nat.zero_add]
  field_simp

theorem c8_4_real_complex_unique_D (a b : ℕ → ℂ)
    (ha : 0<PowerRadius a) (hb : 0<PowerRadius b)
    (he : RealPowerSumD a =ᶠ[𝓝 (0 : ℝ)] RealPowerSumD b) : a=b := by
  have hder (k : ℕ) : iteratedDeriv k (RealPowerSumD a) =ᶠ[𝓝 (0 : ℝ)]
      iteratedDeriv k (RealPowerSumD b) := by
    induction k with
    | zero => exact he
    | succ k ih =>
      rw [iteratedDeriv_succ,iteratedDeriv_succ]
      exact ih.deriv
  funext k
  rw [c8_4_real_complex_coeff_D a ha k,c8_4_real_complex_coeff_D b hb k,
    (hder k).eq_of_nhds]

theorem t10_4_exact_D (a : ℕ → ℂ) (z : ℂ)
    (hz : (‖z‖₊ : ℝ≥0∞)<PowerRadius a) :
    HasDerivAt (PowerSum a 0)
      (∑' n : ℕ, (n+1 : ℂ)*a (n+1)*z^n) z := by
  simpa only [PowerSum,PowerDerivativeCoeffs,sub_zero] using
    powerSum_complex_derivative_D a z hz

theorem t10_4_iterated_D (a : ℕ → ℂ) (k : ℕ) (z : ℂ)
    (hz : (‖z‖₊ : ℝ≥0∞)<PowerRadius a) :
    iteratedDeriv k (PowerSum a 0) z =
      PowerSum (HigherPowerCoeffsD a k) 0 z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {w : ℂ | (‖w‖₊ : ℝ≥0∞)<PowerRadius a} :=
      isOpen_lt (by fun_prop) continuous_const
    have he : iteratedDeriv k (PowerSum a 0) =ᶠ[𝓝 z]
        PowerSum (HigherPowerCoeffsD a k) 0 :=
      (show ∀ᶠ w : ℂ in 𝓝 z, (‖w‖₊ : ℝ≥0∞) < PowerRadius a from hopen.mem_nhds hz).mono (fun w hw => ih w hw)
    have hd := powerSum_complex_derivative_D (HigherPowerCoeffsD a k) z
      (by rwa [higherPower_radius_D])
    exact (hd.congr_of_eventuallyEq he).deriv



-- The primitive series has at least the original convergence radius.
def PrimitivePowerCoeffsD (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => a n/(n+1 : ℂ)

theorem primitivePower_derivative_coeff_D (a : ℕ → ℂ) :
    PowerDerivativeCoeffs (PrimitivePowerCoeffsD a)=a := by
  funext n
  simp only [PowerDerivativeCoeffs,PrimitivePowerCoeffsD]
  have hn : (n+1 : ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hn]

theorem primitivePower_radius_D (a : ℕ → ℂ) :
    PowerRadius (PrimitivePowerCoeffsD a)=PowerRadius a := by
  rw [← powerDerivative_radius_D (PrimitivePowerCoeffsD a),primitivePower_derivative_coeff_D]

theorem primitivePower_value_D (a : ℕ → ℂ) (x : ℝ)
    (hx : (‖(x : ℂ)‖₊ : ℝ≥0∞)<PowerRadius a) :
    RealPowerSumD (PrimitivePowerCoeffsD a) x =
      ∑' n : ℕ, (a n/(n+1 : ℂ))*(x : ℂ)^(n+1) := by
  have hs := (t7_2_abs (PrimitivePowerCoeffsD a) 0 (x : ℂ)
    (by simpa [primitivePower_radius_D] using hx)).of_norm
  simp only [sub_zero] at hs
  unfold RealPowerSumD PowerSum
  simp only [sub_zero]
  rw [hs.tsum_eq_zero_add]
  simp only [PrimitivePowerCoeffsD,pow_zero,zero_mul,zero_add]

theorem p8_8_termwise_integral_D (a : ℕ → ℂ) (x : ℝ)
    (hx : (‖(x : ℂ)‖₊ : ℝ≥0∞)<PowerRadius a) :
    CDIntegrable (min 0 x) (max 0 x) (RealPowerSumD a) ∧
      (if 0≤x then CDIntegral 0 x (RealPowerSumD a)
        else -CDIntegral x 0 (RealPowerSumD a)) =
      ∑' n : ℕ, (a n/(n+1 : ℂ))*(x : ℂ)^(n+1) := by
  have hnorm (t : ℝ) (ht : t∈Icc (min 0 x) (max 0 x)) :
      (‖(t : ℂ)‖₊ : ℝ≥0∞)<PowerRadius a := by
    have habs : |t|≤|x| := by
      rcases le_total 0 x with h|h
      · rw [min_eq_left h,max_eq_right h] at ht
        rw [abs_of_nonneg ht.1,abs_of_nonneg h]
        exact ht.2
      · rw [min_eq_right h,max_eq_left h] at ht
        rw [abs_of_nonpos ht.2,abs_of_nonpos h]
        exact neg_le_neg ht.1
    apply lt_of_le_of_lt _ hx
    exact ENNReal.coe_le_coe.mpr (by exact_mod_cast (show ‖(t : ℂ)‖≤‖(x : ℂ)‖ by
      simpa [Complex.norm_real,Real.norm_eq_abs] using habs))
  have hc : ContinuousOn (RealPowerSumD a) (Icc (min 0 x) (max 0 x)) := by
    intro t ht
    exact (realPower_derivative_D a t (hnorm t ht)).continuousAt.continuousWithinAt
  have hi := cdintegrable_continuousOn _ _ (min_le_max) _ hc
  refine ⟨hi,?_⟩
  have hd : ∀ t ∈ uIcc 0 x,
      HasDerivAt (RealPowerSumD (PrimitivePowerCoeffsD a)) (RealPowerSumD a t) t := by
    intro t ht
    have h := realPower_derivative_D (PrimitivePowerCoeffsD a) t
      (by rw [primitivePower_radius_D]; exact hnorm t ht)
    rwa [primitivePower_derivative_coeff_D] at h
  have hInt : IntervalIntegrable (RealPowerSumD a) volume 0 x :=
    (show ContinuousOn (RealPowerSumD a) (uIcc 0 x) from hc).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hInt
  have hzero : RealPowerSumD (PrimitivePowerCoeffsD a) 0=0 := by
    simp [RealPowerSumD,powerSum_zero_D,PrimitivePowerCoeffsD]
  rw [hzero,sub_zero,primitivePower_value_D a x hx] at hFTC
  by_cases h : 0≤x
  · rw [if_pos h]
    have hi' : CDIntegrable 0 x (RealPowerSumD a) := by
      simpa [min_eq_left h,max_eq_right h] using hi
    rw [(complex_darboux_interval_bridge 0 x h _ hi').2]
    exact hFTC
  · rw [if_neg h]
    have h' : x≤0 := le_of_not_ge h
    have hi' : CDIntegrable x 0 (RealPowerSumD a) := by
      simpa [min_eq_right h',max_eq_left h'] using hi
    rw [(complex_darboux_interval_bridge x 0 h' _ hi').2,← intervalIntegral.integral_symm]
    exact hFTC



-- Coordinate partial derivatives along the real and imaginary axes.
def CRPartialX (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => f (z+(t : ℂ))) 0

def CRPartialY (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => f (z+(t : ℂ)*Complex.I)) 0

theorem cr_directional_derivatives_D (f : ℂ → ℂ) (z : ℂ) (L : ℂ →L[ℝ] ℂ)
    (h : HasFDerivAt f L z) :
    HasDerivAt (fun t : ℝ => f (z+(t : ℂ))) (L 1) 0 ∧
    HasDerivAt (fun t : ℝ => f (z+(t : ℂ)*Complex.I)) (L Complex.I) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => z+(t : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (0 : ℝ))).const_add z
  have h₂ : HasDerivAt (fun t : ℝ => z+(t : ℂ)*Complex.I) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add z
  have h₁' : HasFDerivAt f L (z + (0 : ℝ)) := by simpa using h
  have h₂' : HasFDerivAt f L (z + (0 : ℝ) * Complex.I) := by simpa using h
  exact ⟨h₁'.comp_hasDerivAt 0 h₁, h₂'.comp_hasDerivAt 0 h₂⟩

theorem cr_coordinate_entries_D (f : ℂ → ℂ) (z : ℂ) (L : ℂ →L[ℝ] ℂ)
    (h : HasFDerivAt f L z) :
    deriv (fun t : ℝ => (f (z+(t : ℂ))).re) 0 = (L 1).re ∧
    deriv (fun t : ℝ => (f (z+(t : ℂ))).im) 0 = (L 1).im ∧
    deriv (fun t : ℝ => (f (z+(t : ℂ)*Complex.I)).re) 0 = (L Complex.I).re ∧
    deriv (fun t : ℝ => (f (z+(t : ℂ)*Complex.I)).im) 0 = (L Complex.I).im := by
  obtain ⟨hx,hy⟩ := cr_directional_derivatives_D f z L h
  exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hx).deriv,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hx).deriv,
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hy).deriv,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hy).deriv⟩

theorem cr_real_linear_equivalence_D (f : ℂ → ℂ) (z : ℂ) :
    DifferentiableAt ℂ f z ↔
      ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt f L z ∧
        ∀ c v : ℂ, L (c*v)=c*L v := by
  constructor
  · intro h
    obtain ⟨L,hL,h₁,h₂,hd⟩ := p10_2_cr_forward f z (deriv f z) h.hasDerivAt
    have hmul := (p10_2_cr_matrix L).mp ⟨h₁,h₂⟩
    refine ⟨L,hL,fun c v => ?_⟩
    rw [hmul,hmul v]
    ring
  · rintro ⟨L,hL,hlin⟩
    have he := hlin Complex.I 1
    rw [mul_one] at he
    have hcr := (p10_2_cr_matrix L).mpr ((real_linear_mul_I_iff L).mp he)
    exact (p10_2_cr_converse f z L hL hcr).differentiableAt

theorem p10_2_coordinate_CR_D (f : ℂ → ℂ) (z : ℂ) (d : ℂ)
    (hd : HasDerivAt f d z) :
    deriv (fun t : ℝ => (f (z+(t : ℂ))).re) 0 =
      deriv (fun t : ℝ => (f (z+(t : ℂ)*Complex.I)).im) 0 ∧
    deriv (fun t : ℝ => (f (z+(t : ℂ)*Complex.I)).re) 0 =
      -deriv (fun t : ℝ => (f (z+(t : ℂ))).im) 0 ∧
    d = (deriv (fun t : ℝ => (f (z+(t : ℂ))).re) 0 : ℂ)+
      (deriv (fun t : ℝ => (f (z+(t : ℂ))).im) 0 : ℂ)*Complex.I := by
  obtain ⟨L,hL,h₁,h₂,he⟩ := p10_2_cr_forward f z d hd
  obtain ⟨hx,hy,hix,hiy⟩ := cr_coordinate_entries_D f z L hL
  have hcx : deriv (fun t : ℝ => ((f (z+(t : ℂ))).re : ℂ)) 0 = ((L 1).re : ℂ) := by
    obtain ⟨hdir,_⟩ := cr_directional_derivatives_D f z L hL
    have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hdir
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hreal).deriv
  have hcy : deriv (fun t : ℝ => ((f (z+(t : ℂ))).im : ℂ)) 0 = ((L 1).im : ℂ) := by
    obtain ⟨hdir,_⟩ := cr_directional_derivatives_D f z L hL
    have himag := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hdir
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 himag).deriv
  rw [hx,hy,hix,hiy,← he]
  refine ⟨h₁,h₂,?_⟩
  first | exact (Complex.re_add_im (L 1)).symm | rw [hcx,hcy]; exact (Complex.re_add_im (L 1)).symm

-- Real C¹ coordinate functions imply real Fréchet differentiability.
-- The coordinate equations therefore imply complex differentiability
-- throughout the open domain, not just at one point.
theorem p10_2_C1_coordinates_D (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hu : ContDiffOn ℝ 1 (fun z => (f z).re) U)
    (hv : ContDiffOn ℝ 1 (fun z => (f z).im) U)
    (hcr : ∀ z ∈ U,
      deriv (fun t : ℝ => (f (z+(t : ℂ))).re) 0 =
        deriv (fun t : ℝ => (f (z+(t : ℂ)*Complex.I)).im) 0 ∧
      deriv (fun t : ℝ => (f (z+(t : ℂ)*Complex.I)).re) 0 =
        -deriv (fun t : ℝ => (f (z+(t : ℂ))).im) 0) :
    DifferentiableOn ℂ f U := by
  intro z hz
  have hreal : DifferentiableAt ℝ f z := by
    have hur := ((hu z hz).differentiableWithinAt (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have hvr := ((hv z hz).differentiableWithinAt (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have hre := Complex.ofRealCLM.differentiableAt.comp z hur
    have him := (Complex.ofRealCLM.differentiableAt.comp z hvr).mul_const Complex.I
    have he : (fun w => ((f w).re : ℂ)+((f w).im : ℂ)*Complex.I)=f :=
      funext (fun w => Complex.re_add_im (f w))
    exact he ▸ hre.add him
  let L := fderiv ℝ f z
  obtain ⟨hx,hy,hix,hiy⟩ := cr_coordinate_entries_D f z L hreal.hasFDerivAt
  have hc := hcr z hz
  rw [hx,hy,hix,hiy] at hc
  exact (p10_2_cr_converse f z L hreal.hasFDerivAt hc).differentiableAt.differentiableWithinAt



-- Explicit scalar coefficients of a translated formal multilinear series.
def ShiftedPowerCoeffD (a : ℕ → ℂ) (w : ℂ) (k : ℕ) : ℂ :=
  ∑' l : ℕ, ((k+l).choose k : ℂ)*a (k+l)*w^l

theorem shiftPowerCoeff_abs_D (a : ℕ → ℂ) (w : ℂ)
    (hw : (‖w‖₊ : ℝ≥0∞)<PowerRadius a) (k : ℕ) :
    Summable (fun l : ℕ => ‖((k+l).choose k : ℂ)*a (k+l)*w^l‖) := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hs := p.changeOriginSeries_summable_aux₂ hw k
  have ht := (NNReal.summable_sigma.1 hs).2
  have he (l : ℕ) :
      (∑' _s : {s : Finset (Fin (k+l)) // s.card=l},
        ‖p (k+l)‖₊*‖w‖₊^l) =
        ((k+l).choose k : ℝ≥0)*‖a (k+l)‖₊*‖w‖₊^l := by
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_finset_len,
      Fintype.card_fin,Nat.choose_symm_add,nsmul_eq_mul]
    have hn : ‖p (k+l)‖₊ = ‖a (k+l)‖₊ := by
      apply Subtype.ext
      exact FormalMultilinearSeries.ofScalars_norm ℂ a _
    rw [hn]
    ring
  simp_rw [he] at ht
  have hreal := NNReal.summable_coe.mpr ht
  simpa only [NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast,coe_nnNorm,norm_mul,
    norm_pow,Complex.norm_natCast] using hreal

theorem shiftPower_term_D (a : ℕ → ℂ) (k l : ℕ) (w h : ℂ) :
    ((FormalMultilinearSeries.ofScalars ℂ a).changeOriginSeries k l (fun _ => w))
      (fun _ => h) =
        ((k+l).choose k : ℂ)*a (k+l)*w^l*h^k := by
  classical
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have he (s : {s : Finset (Fin (k+l)) // s.card=l}) :
      p.changeOriginSeriesTerm k l s.val s.property (fun _ => w) (fun _ => h) =
        a (k+l)*w^l*h^k := by
    rw [FormalMultilinearSeries.changeOriginSeriesTerm_apply]
    simp only [p,FormalMultilinearSeries.ofScalars,ContinuousMultilinearMap.smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply,List.prod_ofFn,smul_eq_mul]
    rw [Finset.prod_piecewise,Finset.univ_inter,Finset.prod_const,Finset.prod_const,
      s.property,Finset.card_sdiff,Finset.card_univ,Fintype.card_fin]
    rw [Finset.inter_univ,s.property,Nat.add_sub_cancel]
    ring
  change (p.changeOriginSeries k l (fun _ => w)) (fun _ => h)=_
  simp only [FormalMultilinearSeries.changeOriginSeries,ContinuousMultilinearMap.sum_apply]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_finset_len,Fintype.card_fin,
    Nat.choose_symm_add,nsmul_eq_mul]
  ring

theorem shiftPower_eval_D (a : ℕ → ℂ) (w h : ℂ) (k : ℕ)
    (hw : (‖w‖₊ : ℝ≥0∞)<PowerRadius a) :
    ((FormalMultilinearSeries.ofScalars ℂ a).changeOrigin w k) (fun _ => h) =
      ShiftedPowerCoeffD a w k*h^k := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hw' : (‖w‖₊ : ℝ≥0∞)<(p.changeOriginSeries k).radius :=
    hw.trans_le (p.le_changeOriginSeries_radius k)
  have hs := (p.changeOriginSeries k).summable (by simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hw')
  let E := ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => ℂ) ℂ (fun _ => h)
  have hm := hs.hasSum.mapL E
  have hm' : HasSum
      (fun l : ℕ => ((p.changeOriginSeries k l (fun _ => w)) (fun _ => h)))
      ((p.changeOrigin w k) (fun _ => h)) := by
    simpa [E,FormalMultilinearSeries.changeOrigin,FormalMultilinearSeries.sum] using hm
  have he : (fun l : ℕ => ((p.changeOriginSeries k l (fun _ => w)) (fun _ => h))) =
      (fun l : ℕ => (((k+l).choose k : ℂ)*a (k+l)*w^l)*h^k) := by
    funext l
    exact shiftPower_term_D a k l w h
  have hm'' : HasSum (fun l : ℕ => (((k+l).choose k : ℂ)*a (k+l)*w^l)*h^k) ((p.changeOrigin w k) (fun _ => h)) := by
    rw [← he]
    exact hm'
  have ht := ((shiftPowerCoeff_abs_D a w hw k).of_norm.hasSum.mul_right (h^k))
  exact hm''.unique (by simpa [ShiftedPowerCoeffD] using ht)

theorem p8_8_center_exact_D (a : ℕ → ℂ) (w h : ℂ)
    (hw : (‖w‖₊ : ℝ≥0∞)<PowerRadius a)
    (hh : (‖h‖₊ : ℝ≥0∞)<PowerRadius a-‖w‖₊) :
    (∀ k : ℕ, Summable (fun l : ℕ => ‖((k+l).choose k : ℂ)*a (k+l)*w^l‖)) ∧
      HasSum (fun k => ShiftedPowerCoeffD a w k*h^k) (PowerSum a 0 (w+h)) := by
  refine ⟨shiftPowerCoeff_abs_D a w hw,?_⟩
  have hs := p8_8_change_center_sum a w h hw hh
  simpa only [shiftPower_eval_D a w h _ hw] using hs



-- Sesquilinearity of the actual Darboux integral pairing.
theorem integralInner_add_D (f g h : ℝ → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f)
    (hg : CDIntegrable (-Real.pi) Real.pi g)
    (hh : CDIntegrable (-Real.pi) Real.pi h) :
    IntegralInnerD (fun x => f x+g x) h=IntegralInnerD f h+IntegralInnerD g h := by
  have hc := cdintegrable_conj _ _ fourier_interval_nonempty.le h hh
  have h₁ := cdintegrable_mul _ _ fourier_interval_nonempty.le _ _ hf hc
  have h₂ := cdintegrable_mul _ _ fourier_interval_nonempty.le _ _ hg hc
  unfold IntegralInnerD
  simp_rw [add_mul]
  rw [cdintegral_add _ _ fourier_interval_nonempty.le _ _ h₁ h₂,mul_add]

theorem integralInner_smul_D (f g : ℝ → ℂ) (z : ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f)
    (hg : CDIntegrable (-Real.pi) Real.pi g) :
    IntegralInnerD (fun x => z*f x) g=z*IntegralInnerD f g := by
  have hp := cdintegrable_mul _ _ fourier_interval_nonempty.le _ _ hf
    (cdintegrable_conj _ _ fourier_interval_nonempty.le g hg)
  unfold IntegralInnerD
  simp_rw [mul_assoc]
  rw [cdintegral_const_mul _ _ fourier_interval_nonempty.le z _ hp]
  ring

theorem integralInner_symm_D (f g : ℝ → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f)
    (hg : CDIntegrable (-Real.pi) Real.pi g) :
    IntegralInnerD g f=star (IntegralInnerD f g) := by
  have hp := cdintegrable_mul _ _ fourier_interval_nonempty.le _ _ hf
    (cdintegrable_conj _ _ fourier_interval_nonempty.le g hg)
  have he : (fun x => star (f x*star (g x)))=fun x => g x*star (f x) := by
    funext x
    simp [map_mul,mul_comm]
  unfold IntegralInnerD
  rw [star_mul,← cdintegral_conj _ _ fourier_interval_nonempty.le _ hp,he]
  have hc : star (1 / (2 * (Real.pi : ℂ))) = 1 / (2 * (Real.pi : ℂ)) := by
    simp [Complex.star_def]
  rw [hc,mul_comm]

theorem meanSquare_triangle_D (f g : ℝ → ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f)
    (hg : CDIntegrable (-Real.pi) Real.pi g) :
    MeanSquareNormD (fun x => f x+g x)≤MeanSquareNormD f+MeanSquareNormD g := by
  rw [← c15_6_norm_D _ (cdintegrable_add _ _ fourier_interval_nonempty.le f g hf hg),
    c15_6_add_D f g hf hg,← c15_6_norm_D f hf,← c15_6_norm_D g hg]
  exact norm_add_le _ _

theorem meanSquare_smul_D (f : ℝ → ℂ) (z : ℂ)
    (hf : CDIntegrable (-Real.pi) Real.pi f) :
    MeanSquareNormD (fun x => z*f x)=‖z‖*MeanSquareNormD f := by
  rw [← c15_6_norm_D _ (cdintegrable_mul _ _ fourier_interval_nonempty.le _ _
    (cdintegrable_const _ _ fourier_interval_nonempty.le z) hf),
    c15_6_smul_D f hf z,norm_smul,c15_6_norm_D f hf]

theorem meanSquare_positive_definite_D (f : ℝ → ℂ) (hc : Continuous f)
    (hp : Function.Periodic f (2*Real.pi)) :
    MeanSquareNormD f=0 ↔ f=0 := by
  have hf := cdintegrable_continuousOn _ _ fourier_interval_nonempty.le f hc.continuousOn
  constructor
  · intro h
    have hz : FourierSequenceD f hf=0 := by
      apply norm_eq_zero.mp
      rw [c15_6_norm_D f hf,h]
    have hk (k : ℤ) : FourierCoeffD f k=0 := by
      have he := congrArg (fun v : lp (fun _ : ℤ => ℂ) (2 : ℝ≥0∞) => v k) hz
      simpa [FourierSequenceD] using he
    apply c14_4_fourier_unique_D f (fun _ => 0) hc continuous_const hp (fun _ => rfl)
    intro k
    rw [hk]
    simp [FourierCoeffD,cdintegral_zero _ _ fourier_interval_nonempty.le]
  · intro h
    subst f
    simp [MeanSquareNormD,IntegralInnerD,cdintegral_zero _ _ fourier_interval_nonempty.le]

-- The supremum on the actual continuous periodic function, represented
-- by the equivalent continuous map on the circle.
section MeanSquareContinuous
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def PeriodicSupNormD (f : ℝ → ℂ) (hc : Continuous f)
    (hp : Function.Periodic f (2*Real.pi)) : ℝ :=
  ‖periodicLift f hc hp‖

theorem periodicSupNorm_bound_D (f : ℝ → ℂ) (hc : Continuous f)
    (hp : Function.Periodic f (2*Real.pi)) (x : ℝ) :
    ‖f x‖≤PeriodicSupNormD f hc hp := by
  have h := ContinuousMap.norm_coe_le_norm (periodicLift f hc hp)
    (x : AddCircle (2*Real.pi))
  simpa only [periodicLift_apply,PeriodicSupNormD] using h

theorem periodicSupNorm_le_D (f : ℝ → ℂ) (hc : Continuous f)
    (hp : Function.Periodic f (2*Real.pi)) (M : ℝ) (hM : 0≤M)
    (hb : ∀ x : ℝ, ‖f x‖≤M) :
    PeriodicSupNormD f hc hp≤M := by
  unfold PeriodicSupNormD
  rw [ContinuousMap.norm_le _ hM]
  intro t
  induction t using QuotientAddGroup.induction_on with
  | H x => simpa only [periodicLift_apply] using hb x

theorem meanSquare_sup_bound_D (f : ℝ → ℂ) (hc : Continuous f)
    (hp : Function.Periodic f (2*Real.pi)) :
    MeanSquareNormD f≤PeriodicSupNormD f hc hp := by
  let M := PeriodicSupNormD f hc hp
  have hM : 0≤M := norm_nonneg _
  have hf := cdintegrable_continuousOn _ _ fourier_interval_nonempty.le f hc.continuousOn
  have hsq := dintegrable_norm_sq _ _ fourier_interval_nonempty.le f hf
  have hi : (∫ x in -Real.pi..Real.pi, ‖f x‖^2)≤
      ∫ _x in -Real.pi..Real.pi, M^2 := by
    apply intervalIntegral.integral_mono_on fourier_interval_nonempty.le
      (hc.norm.pow 2).continuousOn.intervalIntegrable intervalIntegrable_const
    intro x hx
    exact pow_le_pow_left₀ (norm_nonneg _) (periodicSupNorm_bound_D f hc hp x) 2
  rw [intervalIntegral.integral_const,show Real.pi- -Real.pi=2*Real.pi by ring,
    smul_eq_mul] at hi
  have he : MeanSquareEnergyD f≤M^2 := by
    unfold MeanSquareEnergyD
    rw [(darboux_interval_bridge _ _ fourier_interval_nonempty.le _ hsq).2]
    calc
      _ ≤ (2*Real.pi)⁻¹*((2*Real.pi)*M^2) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _ := by field_simp [Real.pi_ne_zero]
  rw [← meansquare_norm_sq_D f hf] at he
  exact le_of_sq_le_sq he hM

theorem dirichlet_meanSquare_D (N : ℕ) :
    MeanSquareNormD (DirichletKernel N)^2=2*(N : ℝ)+1 := by
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hD : DirichletKernel N=FourierPolyD S (fun _ => 1) := by
    funext x
    simp [DirichletKernel,FourierPolyD,S]
  have hi := cdintegrable_continuousOn _ _ fourier_interval_nonempty.le _
    (dirichlet_kernel_continuous N).continuousOn
  rw [meansquare_norm_sq_D _ hi]
  have h := parseval_D_integral (DirichletKernel N) hi
  change (∑' k : ℤ, ‖FourierCoeffD (DirichletKernel N) k‖^2)=
    MeanSquareEnergyD (DirichletKernel N) at h
  rw [← h]
  simp_rw [hD,fourier_coeff_poly_D]
  rw [tsum_eq_sum (s := S) (by intro k hk; simp [hk])]
  have hc : S.card=2*N+1 := by
    simp [S,Int.card_Icc]
    omega
  calc
    (∑ k ∈ S, ‖(if k∈S then (1 : ℂ) else 0)‖^2) = (S.card : ℝ) := by
      calc
        _ = ∑ _k ∈ S, (1 : ℝ) := Finset.sum_congr rfl (by intro k hk; simp [hk])
        _ = _ := by simp
    _ = _ := by rw [hc]; push_cast; ring

-- Dirichlet kernels are a different counterexample from the triangular
-- spikes of the lecture. Their sup norm grows like N, while the mean
-- square norm grows like sqrt(N).
theorem p12_7_no_reverse_D (C : ℝ) :
    ∃ f : ℝ → ℂ, ∃ hc : Continuous f, ∃ hp : Function.Periodic f (2*Real.pi),
      C*MeanSquareNormD f<PeriodicSupNormD f hc hp := by
  obtain ⟨N,hN⟩ := exists_nat_gt (C^2+1)
  let f := DirichletKernel N
  let hc := dirichlet_kernel_continuous N
  let hp := dirichlet_periodic N
  refine ⟨f,hc,hp,?_⟩
  have hs : MeanSquareNormD f^2=2*(N : ℝ)+1 := dirichlet_meanSquare_D N
  have hn : 0≤MeanSquareNormD f := Real.sqrt_nonneg _
  have hpos : 0<MeanSquareNormD f := by
    by_contra! h
    have hz : MeanSquareNormD f=0 := le_antisymm h hn
    rw [hz] at hs
    have hN0 : 0 ≤ (N : ℝ) := by positivity
    nlinarith
  have hsup := periodicSupNorm_bound_D f hc hp 0
  have hzero : ‖f 0‖=2*(N : ℝ)+1 := by
    dsimp [f]
    rw [dirichlet_value_zero_D]
    norm_cast

  rw [hzero] at hsup
  have hc' : C<MeanSquareNormD f := by
    by_contra! h
    have hC : 0≤C := hn.trans h
    have hh := mul_le_mul h h hn hC
    nlinarith
  calc
    C*MeanSquareNormD f < MeanSquareNormD f*MeanSquareNormD f :=
      mul_lt_mul_of_pos_right hc' hpos
    _ = 2*(N : ℝ)+1 := by rw [← pow_two,hs]
    _ ≤ _ := hsup
end MeanSquareContinuous

-- Axiom audit of every declaration in this development file.
#print axioms d1_1
#print axioms p1_2
#print axioms p1_2_cont
#print axioms p1_4
#print axioms t1_5_bounds
#print axioms p1_7
#print axioms PartialSums
#print axioms SeriesConverges
#print axioms AbsConverges
#print axioms p2_2_closed
#print axioms p2_2_finite
#print axioms p2_2_finite_closed
#print axioms t2_3_cauchy
#print axioms t2_3_tail_cauchy
#print axioms t2_3_abs
#print axioms t2_3_tail
#print axioms t2_4_forward
#print axioms p2_5
#print axioms p2_7_linear
#print axioms BoundedFunctions
#print axioms BoundedContinuousFunctions
#print axioms t3_2_bounded
#print axioms t3_2_continuous
#print axioms c3_3_bounded
#print axioms c3_3_complete
#print axioms EllInf
#print axioms EllOne
#print axioms IsCZero
#print axioms CZero
#print axioms t3_5_inf
#print axioms t3_5_one
#print axioms EllTwo
#print axioms t3_8_complete
#print axioms t3_8_norm
#print axioms Pointwise
#print axioms Uniformly
#print axioms d4_1_iff
#print axioms t4_2
#print axioms t4_3
#print axioms LocallyUniformOnCompacts
#print axioms p4_6
#print axioms t4_7
#print axioms EquicontinuousMetric
#print axioms t4_10_finite_net
#print axioms ComplexIntervalIntegral
#print axioms p5_3_bochner_bound
#print axioms t5_4_deriv
#print axioms FunctionPartialSums
#print axioms t6_2
#print axioms t6_2_tail
#print axioms p6_4
#print axioms PowerSum
#print axioms PowerRadius
#print axioms p7_4_inside
#print axioms p7_7_comparison
#print axioms CauchyProduct
#print axioms d9_1_series
#print axioms t9_2
#print axioms c9_3
#print axioms d9_4
#print axioms p9_5_euler
#print axioms p9_5_real
#print axioms p9_6_norm
#print axioms p9_6_period
#print axioms CoshExp
#print axioms SinhExp
#print axioms p9_8_identity
#print axioms ComplexDifferentiable
#print axioms HolomorphicOn
#print axioms p10_2_real
#print axioms p10_3
#print axioms p10_3_chain
#print axioms c10_5
#print axioms p10_7_scale
#print axioms p10_7_injective
#print axioms t11_1
#print axioms d11_2
#print axioms p11_3
#print axioms t11_4
#print axioms t11_5_series
#print axioms p11_8
#print axioms FourierCoeffInterval
#print axioms FourierSumInterval
#print axioms p12_2_circle
#print axioms MeanSquare
#print axioms IntegralInner
#print axioms PeriodicConvolution
#print axioms DirichletKernel
#print axioms p13_2_zero
#print axioms FejerAverage
#print axioms FejerKernel
#print axioms c14_4_circle_dense
#print axioms t15_1_parseval
#print axioms t15_1_sum
#print axioms p15_2_interval_parseval
#print axioms t15_3_summable
#print axioms t8_1_full
#print axioms c8_2_product
#print axioms c8_2_coeff
#print axioms t7_5_limit
#print axioms p9_5_series
#print axioms p9_8_imaginary
#print axioms p9_8_real_derivative
#print axioms c14_7_real
#print axioms t13_3_fourier_transform
#print axioms p6_8_banach_ring
#print axioms c6_3_bochner_majorant
#print axioms t10_4_derivative_step
#print axioms p14_6_integral_bound
#print axioms c15_6_sq_summable
#print axioms t2_4_iff
#print axioms p2_7_remove
#print axioms d7_1_radius
#print axioms t7_2_abs
#print axioms power_radius_of_ordered_convergence
#print axioms t7_2_diverges
#print axioms t7_2_uniform
#print axioms p7_4_ordered
#print axioms p7_7_radius
#print axioms p7_7_equal
#print axioms c8_2_radius
#print axioms c8_4_scalar
#print axioms c8_4_unique
#print axioms t8_3_smooth_real
#print axioms t10_4_analytic
#print axioms t10_4_holomorphic
#print axioms t11_5_inverse
#print axioms p12_4_bessel
#print axioms p12_4_finite_orthogonality
#print axioms FejerSquare
#print axioms p14_2_square_nonneg
#print axioms p14_2_square_zero
#print axioms DPartition
#print axioms DBounded
#print axioms DPartWidth
#print axioms dpart_width_nonneg
#print axioms dpart_nonempty
#print axioms dpart_sum_width
#print axioms dpart_interval_subset
#print axioms DLocal
#print axioms DSum
#print axioms DIntegral
#print axioms DIntegrable
#print axioms dlocal_image_bounded
#print axioms dlocal_bound
#print axioms dlocal_le_add
#print axioms dsum_bound
#print axioms dsum_le_add
#print axioms dintegral_range_bounded
#print axioms dintegral_le_add
#print axioms dintegral_uniform_bound
#print axioms t5_1_darboux
#print axioms partial_sums_shift
#print axioms partial_sums_term_zero
#print axioms abel_range
#print axioms p6_4_shift
#print axioms abel_range_norm_bound
#print axioms t6_5_uniform
#print axioms t7_5_uniform_segment
#print axioms CDIntegrable
#print axioms CDIntegral
#print axioms p5_3_complex_uniform
#print axioms closed_interval_derivative_bound
#print axioms t5_4_closed
#print axioms p5_6_local
#print axioms p8_6_taylor_error
#print axioms p8_6_taylor
#print axioms p8_8_change_center
#print axioms p8_8_change_center_sum
#print axioms p9_6_cartesian
#print axioms p4_6_compact_neighborhood
#print axioms p4_6_open_euclidean
#print axioms FourierCoeffD
#print axioms FourierSumD
#print axioms IntegralInnerD
#print axioms MeanSquareNormD
#print axioms PeriodicConvolutionD
#print axioms FejerAverageD
#print axioms dlocal_neg
#print axioms dsum_neg
#print axioms dintegral_neg
#print axioms cdintegral_conj
#print axioms p12_5_conj_d
#print axioms p12_7_circle_bound
#print axioms pointwise_fourier_oscillatory_remainder
#print axioms differentiable_local_linear_bound
#print axioms localization_difference_bound
#print axioms uniform_approximation_from_dense
#print axioms symmetric_integer_intervals_tendsto
#print axioms t15_1_symmetric_circle
#print axioms c15_6_circle_repr
#print axioms t1_5_tendsto
#print axioms t1_5_open
#print axioms t1_5_cauchy
#print axioms CZeroSpace
#print axioms d3_4_czero_tends
#print axioms czeroOfSequence
#print axioms d3_4_czero_coe
#print axioms d3_4_inf_membership
#print axioms d3_4_one_membership
#print axioms d3_4_inf_norm
#print axioms d3_4_one_norm
#print axioms d3_4_czero_norm
#print axioms t3_5_czero
#print axioms t3_8_inner
#print axioms t3_8_dense_finite_support
#print axioms t4_10_ascoli
#print axioms real_linear_mul_I_iff
#print axioms p10_2_cr_matrix
#print axioms p10_2_cr_converse
#print axioms p10_2_cr_forward
#print axioms p10_7_real_similarity
#print axioms p6_8_bounded_product
#print axioms c6_3_ordered_derivative
#print axioms c6_3_darboux_partial_sum_limit
#print axioms c14_7_complex
#print axioms DStep
#print axioms dpart_cell_exists
#print axioms dpart_cell_unique
#print axioms dpart_cell_subset_Ioc
#print axioms dstep_on_cell
#print axioms dstep_outside
#print axioms dstep_abs_bound
#print axioms dstep_sandwich
#print axioms dstep_measurable
#print axioms dvolume_finite
#print axioms dstep_integral
#print axioms dstep_integrable
#print axioms darboux_interval_bridge
#print axioms complex_darboux_interval_bridge
#print axioms DNodes
#print axioms dnodes_mem
#print axioms dnodes_bounds
#print axioms dpartition_of_nodes
#print axioms dpart_common_refinement
#print axioms dpart_refinement_cell
#print axioms dlocal_mono_interval
#print axioms dsum_refinement
#print axioms dsum_lower_le_upper
#print axioms dintegral_lower_le_upper
#print axioms dgap_criterion
#print axioms DOsc
#print axioms dlocal_diff_le_osc
#print axioms dosc_le_of_pair_bound
#print axioms dsum_gap_eq_osc
#print axioms dintegrable_of_pairwise_bound
#print axioms dintegrable_const
#print axioms dintegrable_add
#print axioms cdintegrable_add
#print axioms cdintegral_add
#print axioms cdintegrable_zero
#print axioms cdintegral_zero
#print axioms cdintegrable_norm
#print axioms p5_3_darboux_norm
#print axioms cdintegral_partial_sum
#print axioms c6_3_darboux_integral
#print axioms dintegral_add
#print axioms dintegral_real_zero
#print axioms dintegral_partial_sum
#print axioms c6_3_real_darboux_integral
#print axioms dintegrable_of_weighted_pairwise_bound
#print axioms dintegrable_mul
#print axioms dintegrable_neg
#print axioms cdintegrable_mul
#print axioms cdintegrable_conj
#print axioms dintegrable_continuousOn
#print axioms cdintegrable_continuousOn
#print axioms cdintegrable_memLp
#print axioms FourierPeriod
#print axioms fourier_interval_nonempty
#print axioms fourier_monomial_D
#print axioms fourier_coeff_bridge
#print axioms dintegrable_norm_sq
#print axioms parseval_D_integral
#print axioms OscIntegralD
#print axioms oscillatory_integrand_D
#print axioms oscIntegralD_eq_fourier
#print axioms t13_3_darboux_cocompact
#print axioms t13_3_darboux
#print axioms t13_3_fourierCoeffD
#print axioms p12_2_periodic_D
#print axioms fourier_monomial_circle
#print axioms fourier_coeff_circle_bridge
#print axioms fourier_coeff_monomial_D
#print axioms p12_2_orthogonal_D
#print axioms cdintegrable_const
#print axioms cdintegrable_neg
#print axioms cdintegrable_sub
#print axioms fourier_coeff_add_D
#print axioms fourier_coeff_const_mul_D
#print axioms fourier_coeff_sub_D
#print axioms FourierPolyD
#print axioms fourier_poly_continuous
#print axioms fourier_poly_integrable
#print axioms fourier_coeff_poly_D
#print axioms MeanSquareEnergyD
#print axioms fourier_square_summable_D
#print axioms p12_4_energy_D
#print axioms t15_1_energy_convergence_D
#print axioms t15_1_root_convergence_D
#print axioms meansquare_energy_nonneg_D
#print axioms inner_self_energy_D
#print axioms meansquare_norm_sq_D
#print axioms meansquare_norm_eq_sqrt_D
#print axioms fourier_sum_integrable_D
#print axioms p12_4_exact_D
#print axioms p12_4_second_D
#print axioms p12_4_minimum_D
#print axioms p12_4_unique_D
#print axioms p12_4_bessel_D
#print axioms t15_1_exact_D
#print axioms t15_1_continuous_periodic_D
#print axioms FourierSequenceD
#print axioms c15_6_norm_D
#print axioms c15_6_add_D
#print axioms c15_6_smul_D
#print axioms ExpMode
#print axioms PositiveModes
#print axioms expMode_zero
#print axioms expMode_add
#print axioms expMode_conj
#print axioms expMode_unit
#print axioms expMode_nat_pow
#print axioms positiveModes_succ_shift
#print axioms dirichlet_zero_index
#print axioms dirichlet_succ
#print axioms dirichlet_positive_modes
#print axioms positiveModes_norm_square
#print axioms fejer_square_identity
#print axioms fejer_kernel_nonneg_real
#print axioms fejer_kernel_at_zero
#print axioms positiveModes_geom
#print axioms expMode_half_sine
#print axioms expMode_sub_one_norm
#print axioms fejer_sine_ratio
#print axioms fejer_localization_bound
#print axioms cdintegral_const_mul
#print axioms cdintegral_finset_D
#print axioms expMode_sub_arg
#print axioms dirichlet_kernel_continuous
#print axioms fejer_kernel_continuous
#print axioms dirichlet_integral_shift_D
#print axioms fejer_integral_shift_D
#print axioms fourier_sum_kernel_D
#print axioms fejer_average_kernel_D
#print axioms fejer_square_integral_shift
#print axioms fejer_average_bound_D
#print axioms ContinuousPeriodic
#print axioms periodicLift
#print axioms periodicLift_apply
#print axioms circlePartial
#print axioms circleFejer
#print axioms circle_pullback_integrable
#print axioms circle_partial_pullback
#print axioms circle_fejer_pullback
#print axioms circle_function_integrable
#print axioms circle_partial_add
#print axioms circle_partial_smul
#print axioms circle_fejer_add
#print axioms circle_fejer_smul
#print axioms circle_fejer_contraction
#print axioms circleFejerLinear
#print axioms circleFejerOperator
#print axioms circle_fejer_opNorm_le
#print axioms circle_partial_monomial
#print axioms circle_fejer_zero_monomial
#print axioms p14_6_opNorm_D
#print axioms circle_partial_monomial_limit
#print axioms circle_fejer_monomial_limit
#print axioms circle_fejer_span_limit
#print axioms circle_fejer_limit
#print axioms t14_3_fejer_D
#print axioms c14_4_trig_approx_D
#print axioms c14_4_fourier_unique_D
#print axioms expMode_pair
#print axioms dirichlet_even
#print axioms dirichlet_sine_mul
#print axioms dirichlet_sine_ratio
#print axioms expMode_periodic
#print axioms dirichlet_periodic
#print axioms fejer_periodic
#print axioms periodic_interval_integrable_D
#print axioms periodic_reflected_integral
#print axioms fourier_sum_reflected_integral
#print axioms dirichlet_integral_normalized
#print axioms osc_interval_eq_fourier
#print axioms osc_interval_limit
#print axioms sine_osc_interval_limit
#print axioms PointFourierQuotient
#print axioms pointFourier_quotient_bound
#print axioms pointFourier_quotient_integrable
#print axioms pointFourier_remainder_D
#print axioms t13_4_pointwise_D
#print axioms c13_5_differentiable_D
#print axioms fourier_sum_sub_D
#print axioms c13_7_localization_D
#print axioms dosc_nonneg
#print axioms dpart_gap_nonneg
#print axioms dintegrable_restrict_D
#print axioms dintegrable_join_D
#print axioms dintegrable_translate_D
#print axioms dintegrable_reflect_D
#print axioms dintegrable_periodic_D
#print axioms cdintegrable_periodic_D
#print axioms p12_2_periodic_exact_D
#print axioms cdintegrable_periodic_reflection_D
#print axioms fourier_sum_convolution_D
#print axioms dirichlet_value_zero_D
#print axioms dirichlet_normalized_D
#print axioms fejer_average_convolution_D
#print axioms fejer_even_D
#print axioms fejer_normalized_D
#print axioms sin_half_ne_of_nonperiod
#print axioms dirichlet_ratio_nonperiod_D
#print axioms fejer_ratio_nonperiod_D
#print axioms symmetric_mode_mem_iff
#print axioms dirichlet_extend_sum
#print axioms mode_occurrence_sum
#print axioms fejer_weighted_sum_D
#print axioms RealFourierA
#print axioms RealFourierB
#print axioms cdintegrable_ofReal_D
#print axioms expMode_euler_D
#print axioms p12_5_coeff_formula_D
#print axioms p12_5_conj_exact_D
#print axioms realFourier_zero_B
#print axioms realFourier_pair_D
#print axioms p12_5_real_sum_D
#print axioms dpart_join_gap
#print axioms dpart_gap_bound
#print axioms dintegrable_continuous_interior_D
#print axioms dintegrable_finite_discontinuities_D
#print axioms p15_2_piecewise_D
#print axioms periodic_derivative_D
#print axioms expMode_derivative_D
#print axioms fourier_coeff_continuous_integral_D
#print axioms fourier_derivative_coeff_D
#print axioms fourier_coeff_bound_continuous_D
#print axioms fourier_C2_decay_D
#print axioms fourier_C2_abs_summable_D
#print axioms t15_3_C2_exact_D
#print axioms PeriodicSpikeD
#print axioms periodicSpike_periodic_D
#print axioms periodicSpike_zero_D
#print axioms periodicSpike_bound_D
#print axioms periodicSpike_off_zero_D
#print axioms periodicSpike_integrable_D
#print axioms d12_3_not_positive_definite_D
#print axioms PowerDerivativeCoeffs
#print axioms powerDerivative_radius_D
#print axioms powerSum_complex_derivative_D
#print axioms RealPowerSumD
#print axioms HigherPowerCoeffsD
#print axioms higherPower_radius_D
#print axioms higherPower_coeff_D
#print axioms realPower_derivative_D
#print axioms t8_3_iterated_D
#print axioms t8_3_formula_D
#print axioms t8_3_differentiable_all_D
#print axioms powerSum_zero_D
#print axioms c8_4_real_complex_coeff_D
#print axioms c8_4_real_complex_unique_D
#print axioms t10_4_exact_D
#print axioms t10_4_iterated_D
#print axioms PrimitivePowerCoeffsD
#print axioms primitivePower_derivative_coeff_D
#print axioms primitivePower_radius_D
#print axioms primitivePower_value_D
#print axioms p8_8_termwise_integral_D
#print axioms CRPartialX
#print axioms CRPartialY
#print axioms cr_directional_derivatives_D
#print axioms cr_coordinate_entries_D
#print axioms cr_real_linear_equivalence_D
#print axioms p10_2_coordinate_CR_D
#print axioms p10_2_C1_coordinates_D
#print axioms ShiftedPowerCoeffD
#print axioms shiftPowerCoeff_abs_D
#print axioms shiftPower_term_D
#print axioms shiftPower_eval_D
#print axioms p8_8_center_exact_D
#print axioms integralInner_add_D
#print axioms integralInner_smul_D
#print axioms integralInner_symm_D
#print axioms meanSquare_triangle_D
#print axioms meanSquare_smul_D
#print axioms meanSquare_positive_definite_D
#print axioms PeriodicSupNormD
#print axioms periodicSupNorm_bound_D
#print axioms periodicSupNorm_le_D
#print axioms meanSquare_sup_bound_D
#print axioms dirichlet_meanSquare_D
#print axioms p12_7_no_reverse_D
end
end Tokuron.ANA1
