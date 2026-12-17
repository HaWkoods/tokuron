import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Algebra.Spectrum

/- FA2, development only. The lecture proof need not be the library proof.
   See plans/FA2.md for the choice of hypotheses and alternate arguments. -/
open Filter Topology Module
namespace Tokuron.FA2

section Normed

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

theorem uniformBound [CompleteSpace X] {ι : Type*} (T : ι → X →L[𝕜] Y)
    (h : ∀ x, ∃ C, ∀ i, ‖T i x‖ ≤ C) : ∃ C, ∀ i, ‖T i‖ ≤ C :=
  banach_steinhaus (g := T) h

theorem halfLift [CompleteSpace Y] (T : X →L[𝕜] Y) (h : Function.Surjective T) :
    ∃ C ≥ 0, ∀ y, ∃ x, dist (T x) y ≤ 1 / 2 * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖ :=
  T.exists_approx_preimage_norm_le h

section Complete
variable [CompleteSpace X] [CompleteSpace Y]

theorem exactLift (T : X →L[𝕜] Y) (h : Function.Surjective T) :
    ∃ C > 0, ∀ y, ∃ x, T x = y ∧ ‖x‖ ≤ C * ‖y‖ :=
  T.exists_preimage_norm_le h

theorem openMapping (T : X →L[𝕜] Y) (h : Function.Surjective T) : IsOpenMap T :=
  T.isOpenMap h

theorem boundedInverse (T : X ≃ₗ[𝕜] Y) (h : Continuous T) : Continuous T.symm :=
  T.continuous_symm h

theorem closedGraph (T : X →ₗ[𝕜] Y) (h : IsClosed (T.graph : Set (X × Y))) :
    Continuous T := T.continuous_of_isClosed_graph h

theorem graphTest (T : X →ₗ[𝕜] Y)
    (h : ∀ (u : ℕ → X) (x y), Tendsto u atTop (𝓝 x) → Tendsto (T ∘ u) atTop (𝓝 y) → y = T x) :
    Continuous T := T.continuous_of_seq_closed_graph h

theorem closedRange (T : X →L[𝕜] Y) (h : Function.Injective T) :
    IsClosed (Set.range T) ↔ ∃ K, AntilipschitzWith K T :=
  T.isClosed_range_iff_antilipschitz_of_injective h
end Complete

open TopologicalSpace in
theorem weakTests {ι : Type*} (f : ι → X →ₗ[𝕜] 𝕜) (p : X →ₗ[𝕜] 𝕜) :
    p ∈ Submodule.span 𝕜 (Set.range f) ↔
    Continuous[⨅ i, induced (f i) inferInstance, inferInstance] p :=
  LinearMap.mem_span_iff_continuous p

theorem dualTopology :
    Continuous (fun f : StrongDual 𝕜 X => StrongDual.toWeakDual f) :=
  NormedSpace.Dual.toWeakDual_continuous

theorem weakStarBall [ProperSpace 𝕜] (r : ℝ) :
    IsCompact ((WeakDual.toStrongDual : WeakDual 𝕜 X → StrongDual 𝕜 X) ⁻¹'
      Metric.closedBall 0 r) :=
  WeakDual.isCompact_closedBall 0 r

theorem weakStarMetric [TopologicalSpace.SeparableSpace X]
    (K : Set (WeakDual 𝕜 X)) (h : IsCompact K) : TopologicalSpace.MetrizableSpace K :=
  WeakDual.metrizable_of_isCompact 𝕜 X K h

theorem weakStarSequences [TopologicalSpace.SeparableSpace X] [ProperSpace 𝕜] (r : ℝ) :
    IsSeqCompact ((WeakDual.toStrongDual : WeakDual 𝕜 X → StrongDual 𝕜 X) ⁻¹'
      Metric.closedBall 0 r) :=
  WeakDual.isSeqCompact_closedBall 𝕜 X 0 r

theorem compactBall (T : X →L[𝕜] Y) :
    IsCompactOperator T ↔ IsCompact (closure (T '' Metric.closedBall 0 1)) :=
  isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one

theorem compactComposition (T : X →L[𝕜] Y) (h : IsCompactOperator T)
    (A : X →L[𝕜] X) (B : Y →L[𝕜] Y) : IsCompactOperator (B ∘ T ∘ A) :=
  (h.comp_clm A).clm_comp B

theorem compactLimit [CompleteSpace Y] {T : ℕ → X →L[𝕜] Y} {S : X →L[𝕜] Y}
    (h : Tendsto T atTop (𝓝 S)) (hk : ∀ i, IsCompactOperator (T i)) : IsCompactOperator S :=
  isCompactOperator_of_tendsto h (Eventually.of_forall hk)

theorem compactIdentity [CompleteSpace 𝕜] [LocallyCompactSpace 𝕜] :
    IsCompactOperator (id : X → X) ↔ FiniteDimensional 𝕜 X :=
  isCompactOperator_id_iff_finiteDimensional

variable [CompleteSpace X]

theorem invertibleTest (T : X →L[𝕜] X) : IsUnit T ↔ Function.Bijective T :=
  ContinuousLinearMap.isUnit_iff_bijective

theorem openResolvent (T : X →L[𝕜] X) : IsOpen (resolventSet 𝕜 T) :=
  spectrum.isOpen_resolventSet T

theorem spectrumCompact [ProperSpace 𝕜] (T : X →L[𝕜] X) : IsCompact (spectrum 𝕜 T) :=
  spectrum.isCompact T

theorem fredholm (T : X →L[𝕜] X) (h : IsCompactOperator T) {z : 𝕜} (hz : z ≠ 0) :
    End.HasEigenvalue (T : End 𝕜 X) z ∨ z ∈ resolventSet 𝕜 T :=
  h.hasEigenvalue_or_mem_resolventSet hz

theorem compactSpectrum (T : X →L[𝕜] X) (h : IsCompactOperator T) {z : 𝕜} (hz : z ≠ 0) :
    End.HasEigenvalue (T : End 𝕜 X) z ↔ z ∈ spectrum 𝕜 T :=
  h.hasEigenvalue_iff_mem_spectrum hz
end Normed

theorem strictSeparation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x : E} (hc : Convex ℝ s) (h : IsClosed s) (hx : x ∉ s) :
    ∃ (f : StrongDual ℝ E) (u : ℝ), (∀ a ∈ s, f a < u) ∧ u < f x :=
  geometric_hahn_banach_closed_point hc h hx

section Hilbert
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] (T : H →L[𝕜] H)

theorem finiteMultiplicity (h : IsCompactOperator T) {z : 𝕜} (hz : z ≠ 0) :
    FiniteDimensional 𝕜 (End.eigenspace T.toLinearMap z) :=
  ContinuousLinearMap.finite_dimensional_eigenspace h z hz

theorem zeroCriterion (h : IsCompactOperator T) (hs : T.IsSymmetric) :
    (∀ z, End.HasEigenvalue (T : End 𝕜 H) z → z = 0) ↔ T = 0 :=
  ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero h hs

theorem spectralCompleteness (h : IsCompactOperator T) (hs : T.IsSymmetric) :
    (⨆ z, End.eigenspace (T : End 𝕜 H) z)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot h hs
end Hilbert

#print axioms uniformBound
#print axioms halfLift
#print axioms exactLift
#print axioms openMapping
#print axioms boundedInverse
#print axioms closedGraph
#print axioms graphTest
#print axioms closedRange
#print axioms weakTests
#print axioms dualTopology
#print axioms weakStarBall
#print axioms weakStarMetric
#print axioms weakStarSequences
#print axioms compactBall
#print axioms compactComposition
#print axioms compactLimit
#print axioms compactIdentity
#print axioms invertibleTest
#print axioms openResolvent
#print axioms spectrumCompact
#print axioms fredholm
#print axioms compactSpectrum
#print axioms strictSeparation
#print axioms finiteMultiplicity
#print axioms zeroCriterion
#print axioms spectralCompleteness
end Tokuron.FA2
