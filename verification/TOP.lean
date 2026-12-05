import Mathlib

/-!
# TOP — 位相空間論
Work in progress. Not a verification submission.
Source: lectures/TOP/main.tex; registry/knowledge/TOP.json.
Mathlib alternative proofs are used. No claim of compilation success.
Coverage is partial: lectures 1–5, selected statements only.
-/
namespace Tokuron.TOP
open Set Filter Topology
universe u v w
section Metric
variable {X : Type u} [MetricSpace X]
-- TOP-D-1.1: Mathlib MetricSpace (real-valued distance).
-- TOP-P-1.3
theorem p1_3a (x y z : X) :
    |dist x z - dist y z| ≤ dist x y := by
  apply abs_le.mpr
  constructor
  · have h := dist_triangle y x z
    rw [dist_comm y x] at h
    linarith
  · linarith [dist_triangle x y z]

theorem p1_3b (x y u v : X) :
    |dist x y - dist u v| ≤ dist x u + dist y v := by
  have h₁ := p1_3a x u y
  have h₂ := p1_3a y v u
  rw [dist_comm y u, dist_comm v u] at h₂
  have h₃ := abs_add (dist x y - dist u y) (dist u y - dist u v)
  calc
    |dist x y - dist u v| =
        |(dist x y - dist u y) + (dist u y - dist u v)| := by ring_nf
    _ ≤ |dist x y - dist u y| + |dist u y - dist u v| := h₃
    _ ≤ dist x u + dist y v := add_le_add h₁ h₂

-- TOP-D-1.4
def d1_4Open (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U

-- TOP-P-1.5
theorem p1_5 (x : X) (r : ℝ) : IsOpen (Metric.ball x r) :=
  Metric.isOpen_ball

-- TOP-T-2.3: metric openness coincides with the topology's open sets.
theorem t2_3 (U : Set X) : IsOpen U ↔ d1_4Open U :=
  Metric.isOpen_iff
end Metric

section TopologyBasics
variable {X : Type u} [TopologicalSpace X]
-- TOP-D-2.1: TopologicalSpace, IsOpen, IsClosed.
-- TOP-P-2.2 (forward direction)
theorem p2_2a : IsClosed (∅ : Set X) ∧ IsClosed (univ : Set X) :=
  ⟨isClosed_empty, isClosed_univ⟩
theorem p2_2b (S : Set (Set X)) (h : ∀ s ∈ S, IsClosed s) :
    IsClosed (⋂₀ S) := isClosed_sInter h
theorem p2_2c (A B : Set X) (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed (A ∪ B) := hA.union hB

-- TOP-D-4.1
def d4_1Neighborhood (x : X) (U : Set X) : Prop :=
  ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U

-- TOP-P-4.2 (openness)
theorem p4_2a (U : Set X) :
    IsOpen U ↔ ∀ x ∈ U, U ∈ 𝓝 x := by
  exact isOpen_iff_mem_nhds

-- TOP-D-4.3: interior, closure, frontier.
-- TOP-T-4.4 (interior)
theorem t4_4b (A : Set X) (x : X) :
    x ∈ interior A ↔ A ∈ 𝓝 x := mem_interior_iff_mem_nhds

-- TOP-P-4.5
theorem p4_5a (A : Set X) : closure (closure A) = closure A :=
  isClosed_closure.closure_eq
theorem p4_5b (A : Set X) : interior (interior A) = interior A :=
  isOpen_interior.interior_eq
theorem p4_5c (A B : Set X) : closure (A ∪ B) = closure A ∪ closure B :=
  closure_union
theorem p4_5d (A B : Set X) : interior (A ∩ B) = interior A ∩ interior B :=
  interior_inter
theorem p4_5e (A : Set X) : (closure A)ᶜ = interior Aᶜ := by
  rw [interior_compl]
theorem p4_5f (A : Set X) : frontier A = closure A \ interior A := rfl

-- TOP-D-4.6
theorem d4_6 (A : Set X) : Dense A ↔ closure A = univ := by
  constructor
  · intro h
    exact Set.eq_univ_of_forall h
  · intro h x
    rw [h]
    exact Set.mem_univ x
end TopologyBasics

section ContinuousMaps
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
-- TOP-D-5.1: Continuous, ContinuousAt.
-- TOP-T-5.2 (selected equivalences)
theorem t5_2a (f : X → Y) :
    Continuous f ↔ ∀ x, ContinuousAt f x := continuous_iff_continuousAt
theorem t5_2b (f : X → Y) :
    Continuous f ↔ ∀ F : Set Y, IsClosed F → IsClosed (f ⁻¹' F) :=
  continuous_iff_isClosed
theorem t5_2c (f : X → Y) (hf : Continuous f) (A : Set X) :
    f '' closure A ⊆ closure (f '' A) := by
  have hc : IsClosed (f ⁻¹' closure (f '' A)) :=
    isClosed_closure.preimage hf
  have hs : A ⊆ f ⁻¹' closure (f '' A) := by
    intro x hx
    exact subset_closure ⟨x, hx, rfl⟩
  rintro y ⟨x, hx, rfl⟩
  exact closure_minimal hs hc hx
theorem t5_2d (f : X → Y)
    (h : ∀ A : Set X, f '' closure A ⊆ closure (f '' A)) :
    Continuous f := by
  apply continuous_iff_isClosed.mpr
  intro F hF
  apply closure_subset_iff_isClosed.mp
  intro x hx
  have hy : f x ∈ closure (f '' (f ⁻¹' F)) :=
    h (f ⁻¹' F) ⟨x, hx, rfl⟩
  apply closure_minimal _ hF hy
  rintro y ⟨z, hz, rfl⟩
  exact hz

-- TOP-P-5.4
theorem p5_4a : Continuous (id : X → X) := continuous_id
theorem p5_4b (f : X → Y) (g : Y → Z)
    (hf : Continuous f) (hg : Continuous g) : Continuous (g ∘ f) :=
  hg.comp hf

-- TOP-D-5.5: IsOpenMap, IsClosedMap, Homeomorph.
end ContinuousMaps

section MetricContinuity
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
-- TOP-C-5.3
theorem c5_3 (f : X → Y) (x : X) :
    ContinuousAt f x ↔ ∀ ε > 0, ∃ δ > 0,
      ∀ y, dist y x < δ → dist (f y) (f x) < ε :=
  Metric.continuousAt_iff
end MetricContinuity

-- Preliminary axiom audit; extend to every declaration before submission.
#print axioms p1_3a
#print axioms p1_3b
#print axioms p1_5
#print axioms t2_3
#print axioms p2_2a
#print axioms p2_2b
#print axioms p2_2c
#print axioms p4_2a
#print axioms t4_4b
#print axioms p4_5a
#print axioms p4_5b
#print axioms p4_5c
#print axioms p4_5d
#print axioms p4_5e
#print axioms p4_5f
#print axioms d4_6
#print axioms t5_2a
#print axioms t5_2b
#print axioms t5_2c
#print axioms t5_2d
#print axioms p5_4a
#print axioms p5_4b
#print axioms c5_3
end Tokuron.TOP
