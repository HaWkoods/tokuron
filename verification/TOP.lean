import Mathlib

/-!
# TOP — 位相空間論
Full-source revised verification candidate (TOP 003; fixes from TOP_result002.txt).
Source: lectures/TOP/main.tex; registry/knowledge/TOP.json.
Mathlib alternative proofs are used. No claim of compilation success.
All 139 registry IDs are represented. Static review and supplements included.
Compilation and axiom results must be checked in the user's environment.
-/
namespace Tokuron.TOP
open Set Filter Topology TopologicalSpace
open scoped Topology NNReal
noncomputable section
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
  have h₃ : |(dist x y - dist u y) + (dist u y - dist u v)| ≤
      |dist x y - dist u y| + |dist u y - dist u v| := by
    exact abs_add_le _ _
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
section Basis
variable {X : Type u} [TopologicalSpace X]
-- TOP-D-3.1: IsTopologicalBasis.
-- TOP-P-3.7: local refinement implies inclusion of open families.
theorem p3_7 (t₁ t₂ : TopologicalSpace X) (B C : Set (Set X))
    (hB : ∀ U, t₁.IsOpen U ↔ ∀ x ∈ U, ∃ V ∈ B, x ∈ V ∧ V ⊆ U)
    (hC : ∀ U, t₂.IsOpen U ↔ ∀ x ∈ U, ∃ V ∈ C, x ∈ V ∧ V ⊆ U) :
    (∀ U, t₁.IsOpen U → t₂.IsOpen U) ↔
      (∀ V ∈ B, ∀ x ∈ V, ∃ W ∈ C, x ∈ W ∧ W ⊆ V) := by
  constructor
  · intro h V hV
    apply (hC V).mp
    apply h
    apply (hB V).mpr
    intro x hx
    exact ⟨V, hV, hx, Subset.rfl⟩
  · intro h U hU
    apply (hC U).mpr
    intro x hx
    obtain ⟨V, hV, hxV, hVU⟩ := (hB U).mp hU x hx
    obtain ⟨W, hW, hxW, hWV⟩ := h V hV x hxV
    exact ⟨W, hW, hxW, hWV.trans hVU⟩

-- TOP-D-3.4 / TOP-T-3.5: generated topology and finite intersections.
-- The finite-intersection basis characterization is t3_5b below.
def d3_4Generated (S : Set (Set X)) : TopologicalSpace X :=
  TopologicalSpace.generateFrom S

-- TOP-T-3.5 (minimality)
theorem t3_5a (S : Set (Set X)) (t : TopologicalSpace X)
    (h : ∀ U ∈ S, t.IsOpen U) :
    t ≤ TopologicalSpace.generateFrom S := by
  exact le_generateFrom_iff_subset_isOpen.mpr h
end Basis

section Subspace
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
-- TOP-D-6.1: subtype topology, induced by inclusion.
-- TOP-D-6.4: IsEmbedding.
-- TOP-P-6.2 (closed sets)
theorem p6_2a (A : Set X) (F : Set X) (hF : IsClosed F) :
    IsClosed ((Subtype.val : A → X) ⁻¹' F) :=
  hF.preimage continuous_subtypeVal

-- TOP-T-6.3
theorem t6_3a (A : Set X) : Continuous (Subtype.val : A → X) :=
  continuous_subtypeVal
theorem t6_3b (A : Set X) (g : Z → A) :
    Continuous g ↔ Continuous (fun z => (g z : X)) := by
  constructor
  · intro h
    exact continuous_subtypeVal.comp h
  · intro h
    exact Continuous.subtype_mk h _

-- TOP-P-6.5 (restriction)
theorem p6_5a (A : Set X) (f : X → Y) (hf : Continuous f) :
    Continuous (fun x : A => f x) :=
  hf.comp continuous_subtypeVal
end Subspace

section Product
universe i
variable {I : Type i} {X : I → Type u} {Y : I → Type v}
variable [∀ j, TopologicalSpace (X j)] [∀ j, TopologicalSpace (Y j)]
variable {Z : Type w} [TopologicalSpace Z]
-- TOP-D-7.1: dependent function space with the Mathlib product topology.
-- TOP-T-7.3 (continuity equivalence)
theorem t7_3a (f : Z → ∀ j, X j) :
    Continuous f ↔ ∀ j, Continuous (fun z => f z j) := by
  constructor
  · intro hf j
    exact (continuous_apply j).comp hf
  · intro h
    exact continuous_pi h

-- TOP-C-7.4 (componentwise continuous maps)
theorem c7_4a (f : ∀ j, X j → Y j) (hf : ∀ j, Continuous (f j)) :
    Continuous (fun x : (∀ j, X j) => fun j => f j (x j)) := by
  apply continuous_pi
  intro j
  exact (hf j).comp (continuous_apply j)
end Product

section QuotientTopology
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
-- TOP-D-8.1: coinduced topology with surjectivity.
def d8_1 (q : X → Y) : Prop :=
  Function.Surjective q ∧
    ∀ V : Set Y, IsOpen V ↔ IsOpen (q ⁻¹' V)

-- TOP-P-8.2 (open and closed surjections)
theorem p8_2a (q : X → Y) (hs : Function.Surjective q)
    (hc : Continuous q) (ho : IsOpenMap q) : d8_1 q := by
  refine ⟨hs, ?_⟩
  intro V
  constructor
  · exact fun h => h.preimage hc
  · intro h
    have hh := ho (q ⁻¹' V) h
    rwa [Set.image_preimage_eq V hs] at hh

theorem p8_2b (q : X → Y) (hs : Function.Surjective q)
    (hc : Continuous q) (hf : IsClosedMap q) : d8_1 q := by
  refine ⟨hs, ?_⟩
  intro V
  constructor
  · exact fun h => h.preimage hc
  · intro h
    have hh : IsClosed (q ⁻¹' Vᶜ) := by
      exact h.isClosed_compl
    have hh' := hf (q ⁻¹' Vᶜ) hh
    rw [Set.image_preimage_eq Vᶜ hs] at hh'
    simpa using hh'.isOpen_compl

-- TOP-T-8.3 (universal property)
theorem t8_3a (q : X → Y) (hq : d8_1 q) (g : Y → Z) :
    Continuous g ↔ Continuous (g ∘ q) := by
  constructor
  · intro hg
    apply hg.comp
    exact continuous_def.mpr (fun V hV => (hq.2 V).mp hV)
  · intro hg
    apply continuous_def.mpr
    intro V hV
    exact (hq.2 (g ⁻¹' V)).mpr (hV.preimage hg)

-- TOP-T-8.3 (unique descent, including continuity)
theorem t8_3b (q : X → Y) (hq : d8_1 q) (f : X → Z)
    (hf : Continuous f) (h : ∀ x y, q x = q y → f x = f y) :
    ∃! g : Y → Z, Continuous g ∧ g ∘ q = f := by
  classical
  let s : Y → X := fun y => Classical.choose (hq.1 y)
  have hs (y : Y) : q (s y) = y := Classical.choose_spec (hq.1 y)
  let g : Y → Z := f ∘ s
  have he : g ∘ q = f := by
    funext x
    exact h (s (q x)) x (hs (q x))
  refine ⟨g, ⟨(t8_3a q hq g).mpr (by rw [he]; exact hf), he⟩, ?_⟩
  intro g' hg'
  funext y
  obtain ⟨x, hx⟩ := hq.1 y
  subst y
  exact (congrFun hg'.2 x).trans (congrFun he x).symm
end QuotientTopology

section Sequences
variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]
-- TOP-D-9.1
def d9_1 (s : ℕ → X) (x : X) : Prop := Tendsto s atTop (𝓝 x)
-- TOP-P-9.2 (continuous maps preserve limits)
theorem p9_2b (f : X → Y) (hf : Continuous f) (s : ℕ → X)
    (x : X) (hs : d9_1 s x) : d9_1 (f ∘ s) (f x) :=
  hf.continuousAt.tendsto.comp hs
-- TOP-D-9.3: FirstCountableTopology, SecondCountableTopology, SeparableSpace.
end Sequences

section MetricSequences
variable {X : Type u} [MetricSpace X]
-- TOP-P-9.2 (metric characterization)
theorem p9_2a (s : ℕ → X) (x : X) :
    d9_1 s x ↔ Tendsto (fun n => dist (s n) x) atTop (𝓝 0) := by
  exact tendsto_iff_dist_tendsto_zero
end MetricSequences

#print axioms p3_7
#print axioms t3_5a
#print axioms p6_2a
#print axioms t6_3a
#print axioms t6_3b
#print axioms p6_5a
#print axioms t7_3a
#print axioms c7_4a
#print axioms p8_2a
#print axioms p8_2b
#print axioms t8_3a
#print axioms t8_3b
#print axioms p9_2a
#print axioms p9_2b

section Separation
variable {X : Type u} [TopologicalSpace X]
-- TOP-D-10.1: T0Space, T1Space, T2Space.
-- TOP-D-10.4: RegularSpace / NormalSpace together with T1Space.
-- TOP-P-10.2
theorem p10_2a [T2Space X] : T1Space X := inferInstance
theorem p10_2b [T1Space X] : T0Space X := inferInstance
theorem p10_2c [T1Space X] (x : X) : IsClosed ({x} : Set X) :=
  isClosed_singleton
theorem p10_2d (h : ∀ x : X, IsClosed ({x} : Set X)) : T1Space X :=
  ⟨h⟩

-- TOP-T-10.3
theorem t10_3a : T2Space X ↔ IsClosed {p : X × X | p.1 = p.2} := by
  exact t2_iff_isClosed_diagonal
theorem t10_3b [T2Space X] (s : ℕ → X) (x y : X)
    (hx : Tendsto s atTop (𝓝 x)) (hy : Tendsto s atTop (𝓝 y)) :
    x = y := tendsto_nhds_unique hx hy

-- TOP-P-10.7 (subspaces)
theorem p10_7a [T0Space X] (A : Set X) : T0Space A := inferInstance
theorem p10_7b [T1Space X] (A : Set X) : T1Space A := inferInstance
theorem p10_7c [T2Space X] (A : Set X) : T2Space A := inferInstance
theorem p10_7d [RegularSpace X] (A : Set X) : RegularSpace A := inferInstance
end Separation

section MetricSeparation
variable {X : Type u} [MetricSpace X]
theorem p10_2e : T2Space X := inferInstance
-- TOP-T-10.6
theorem t10_6a : NormalSpace X := inferInstance
theorem t10_6b : RegularSpace X := inferInstance
end MetricSeparation

section Compactness
variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]
-- TOP-D-11.1: CompactSpace and IsCompact (no T2 assumption).
-- TOP-T-11.2: finite intersection property, empty finite family included.
theorem t11_2a [CompactSpace X] {J : Type w} (F : J → Set X)
    (hc : ∀ j, IsClosed (F j))
    (hf : ∀ s : Finset J, (⋂ j ∈ s, F j).Nonempty) :
    (⋂ j, F j).Nonempty := by
  by_contra hn
  have hd : Disjoint (univ : Set X) (⋂ j, F j) := by
    rw [Set.disjoint_left]
    intro x _ hx
    exact hn ⟨x, hx⟩
  obtain ⟨s, hs⟩ := (isCompact_univ : IsCompact (univ : Set X)).elim_finite_subfamily_closed F hc hd
  obtain ⟨x, hx⟩ := hf s
  exact Set.disjoint_left.mp hs (Set.mem_univ x) hx
-- Converse FIP direction is t11_2b below.

-- TOP-T-11.3
theorem t11_3a [CompactSpace X] (A : Set X) (hA : IsClosed A) :
    IsCompact A := hA.isCompact
theorem t11_3b (A : Set X) (hA : IsCompact A) (f : X → Y)
    (hf : Continuous f) : IsCompact (f '' A) := hA.image hf
theorem t11_3c (A B : Set X) (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (A ∪ B) := hA.union hB
theorem t11_3d {J : Type w} (s : Finset J) (F : J → Set X)
    (hf : ∀ j ∈ s, IsCompact (F j)) : IsCompact (⋃ j ∈ s, F j) :=
  s.isCompact_biUnion hf

-- TOP-T-11.4 (closedness)
theorem t11_4a [T2Space X] (K : Set X) (hK : IsCompact K) :
    IsClosed K := hK.isClosed

-- TOP-C-11.5
theorem c11_5 [CompactSpace X] [T2Space Y] (e : X ≃ Y)
    (he : Continuous e) :
    ∃ h : X ≃ₜ Y, ∀ x, h x = e x := by
  have hc : IsClosedMap e := by
    intro A hA
    exact (hA.isCompact.image he).isClosed
  exact ⟨e.toHomeomorphOfContinuousClosed he hc, fun _ => rfl⟩

-- TOP-T-11.6
theorem t11_6 [CompactSpace X] [T2Space X] : NormalSpace X := inferInstance
end Compactness

section Ultrafilters
variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]
-- TOP-D-12.1
def d12_1 (F : Filter X) (x : X) : Prop := F ≤ 𝓝 x

-- TOP-T-12.2
theorem t12_2 : IsCompact (univ : Set X) ↔
    ∀ F : Ultrafilter X, ∃ x : X, (F : Filter X) ≤ 𝓝 x := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  simp

-- TOP-P-12.3: ultrafilter image and preservation of convergence.
def p12_3a (F : Ultrafilter X) (f : X → Y) : Ultrafilter Y := F.map f
theorem p12_3b (F : Ultrafilter X) (f : X → Y) (x : X)
    (hf : Continuous f) (hx : (F : Filter X) ≤ 𝓝 x) :
    ((F.map f : Ultrafilter Y) : Filter Y) ≤ 𝓝 (f x) := by
  exact (Filter.map_mono hx).trans hf.continuousAt
end Ultrafilters

section CompactProducts
variable {J : Type w} {X : J → Type u}
variable [∀ j, TopologicalSpace (X j)] [∀ j, CompactSpace (X j)]
-- TOP-T-12.4: arbitrary products, including empty index types.
theorem t12_4 : CompactSpace (∀ j, X j) := inferInstance
-- TOP-C-12.5 (closed rectangles in a finite product)
theorem c12_5a (n : ℕ) (a b : Fin n → ℝ) :
    IsCompact (Set.pi Set.univ (fun j => Set.Icc (a j) (b j))) := by
  exact isCompact_univ_pi (fun j => isCompact_Icc)
theorem c12_5b : CompactSpace (ℕ → Bool) := inferInstance
end CompactProducts

section Completeness
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
-- TOP-D-13.1: CauchySeq, CompleteSpace.
-- TOP-P-13.2
theorem p13_2a (s : ℕ → X) (x : X) (h : Tendsto s atTop (𝓝 x)) :
    CauchySeq s := h.cauchySeq
theorem p13_2b (s : ℕ → X) (x : X) (φ : ℕ → ℕ)
    (hs : CauchySeq s) (hφ : StrictMono φ)
    (h : Tendsto (s ∘ φ) atTop (𝓝 x)) :
    Tendsto s atTop (𝓝 x) := by
  exact tendsto_nhds_of_cauchySeq_of_subseq hs hφ.tendsto_atTop h
theorem p13_2c [CompleteSpace X] (A : Set X) (hA : IsClosed A) :
    IsComplete A := hA.isComplete
theorem p13_2d (A : Set X) (hA : IsComplete A) : IsClosed A := hA.isClosed

-- TOP-D-13.3: TotallyBounded, IsSeqCompact.
-- TOP-T-13.4
theorem t13_4a : IsCompact (univ : Set X) ↔ IsSeqCompact (univ : Set X) := by
  exact isCompact_iff_isSeqCompact
theorem t13_4b : IsCompact (univ : Set X) ↔
    IsComplete (univ : Set X) ∧ TotallyBounded (univ : Set X) := by
  exact isCompact_iff_totallyBounded_isComplete.trans and_comm

-- TOP-C-13.5
theorem c13_5 (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsCompact A ↔ IsClosed A ∧ Bornology.IsBounded A := by
  exact Metric.isCompact_iff_isClosed_bounded

-- TOP-T-13.6
theorem t13_6 [CompactSpace X] (f : X → Y) (hf : Continuous f) :
    UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
end Completeness

section Connectedness
variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]
-- TOP-D-14.1: use IsPreconnected / PreconnectedSpace because the
-- manuscript includes the empty set as connected.
-- TOP-T-14.3
theorem t14_3a (A : Set X) (hA : IsPreconnected A) (f : X → Y)
    (hf : Continuous f) : IsPreconnected (f '' A) :=
  hA.image f hf.continuousOn
theorem t14_3b (A B : Set X) (hA : IsPreconnected A)
    (hAB : A ⊆ B) (hBA : B ⊆ closure A) : IsPreconnected B :=
  hA.subset_closure hAB hBA
theorem t14_3c (x : X) (S : Set (Set X))
    (hx : ∀ A ∈ S, x ∈ A) (hS : ∀ A ∈ S, IsPreconnected A) :
    IsPreconnected (⋃₀ S) := isPreconnected_sUnion x S hx hS

-- TOP-T-14.4
theorem t14_4 (A : Set ℝ) : IsPreconnected A ↔ Set.OrdConnected A := by
  exact isPreconnected_iff_ordConnected

-- TOP-D-14.5: Path; formulation allowing empty spaces.
def d14_5 : Prop := ∀ x y : X, Nonempty (Path x y)

-- TOP-T-14.6 (path-connected implies preconnected)
theorem t14_6a (h : d14_5 (X := X)) : PreconnectedSpace X := by
  by_cases hX : Nonempty X
  · letI : PathConnectedSpace X := ⟨hX, fun x y => h x y⟩
    infer_instance
  · letI : IsEmpty X := not_nonempty_iff.mp hX
    apply preconnectedSpace_iff_univ.mpr
    have hu : (univ : Set X) = ∅ := by ext x; exact isEmptyElim x
    rw [hu]
    exact isPreconnected_empty

-- TOP-D-14.7: connectedComponent.
-- TOP-P-14.8
theorem p14_8a (x : X) : IsPreconnected (connectedComponent x) :=
  isPreconnected_connectedComponent
theorem p14_8b (x : X) (A : Set X) (hA : IsPreconnected A)
    (hx : x ∈ A) : A ⊆ connectedComponent x :=
  hA.subset_connectedComponent hx
theorem p14_8c (x : X) : IsClosed (connectedComponent x) :=
  isClosed_connectedComponent
theorem p14_8d (x y : X) (h : connectedComponent x ≠ connectedComponent y) :
    Disjoint (connectedComponent x) (connectedComponent y) :=
  connectedComponent_disjoint h
theorem p14_8e (x : X) : x ∈ connectedComponent x := mem_connectedComponent
end Connectedness

section ConnectedProducts
variable {J : Type w} {X : J → Type u}
variable [∀ j, TopologicalSpace (X j)] [∀ j, ConnectedSpace (X j)]
-- TOP-T-14.9
theorem t14_9 : ConnectedSpace (∀ j, X j) := inferInstance
end ConnectedProducts

section FixedPoints
open scoped NNReal
open Function
variable {X : Type u} [MetricSpace X]
-- TOP-D-15.1: Mathlib ContractingWith; nonnegative constant encoded by NNReal.
-- The distance-form equivalence is recorded separately.
theorem d15_1 (q : ℝ≥0) (T : X → X) :
    ContractingWith q T ↔
      q < 1 ∧ ∀ x y, dist (T x) (T y) ≤ (q : ℝ) * dist x y := by
  change (q < 1 ∧ LipschitzWith q T) ↔ _
  rw [lipschitzWith_iff_dist_le_mul]

variable [Nonempty X] [CompleteSpace X]
-- TOP-T-15.2: one point, uniqueness, iteration convergence and error bound.
theorem t15_2 (q : ℝ≥0) (T : X → X) (h : ContractingWith q T) :
    ∃ p : X, T p = p ∧ (∀ z : X, T z = z → z = p) ∧
      (∀ x : X, Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 p)) ∧
      (∀ (x : X) (n : ℕ), dist (T^[n] x) p ≤
        (q : ℝ)^n / (1 - (q : ℝ)) * dist (T x) x) := by
  refine ⟨ContractingWith.fixedPoint T h, h.fixedPoint_isFixedPt, ?_, ?_, ?_⟩
  · intro z hz
    exact h.fixedPoint_unique hz
  · intro x
    exact h.tendsto_iterate_fixedPoint x
  · intro x n
    have hh := h.apriori_dist_iterate_fixedPoint_le x n
    rw [dist_comm x (T x)] at hh
    calc
      _ ≤ dist (T x) x * (q : ℝ)^n / (1 - (q : ℝ)) := hh
      _ = _ := by ring
end FixedPoints

section Category
variable {X : Type u} [MetricSpace X] [CompleteSpace X]
-- TOP-D-15.4: nowhere dense and countable union of nowhere dense sets.
def d15_4a (A : Set X) : Prop := interior (closure A) = ∅
def d15_4b (A : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, d15_4a (F n)) ∧ A = ⋃ n, F n

-- TOP-T-15.5 (dense open intersections)
theorem t15_5a (G : ℕ → Set X) (ho : ∀ n, IsOpen (G n))
    (hd : ∀ n, Dense (G n)) : Dense (⋂ n, G n) := by
  exact dense_iInter_of_isOpen_nat ho hd
end Category

#print axioms p10_2a
#print axioms p10_2b
#print axioms p10_2c
#print axioms p10_2d
#print axioms t10_3a
#print axioms t10_3b
#print axioms p10_7a
#print axioms p10_7b
#print axioms p10_7c
#print axioms p10_7d
#print axioms p10_2e
#print axioms t10_6a
#print axioms t10_6b
#print axioms t11_2a
#print axioms t11_3a
#print axioms t11_3b
#print axioms t11_3c
#print axioms t11_3d
#print axioms t11_4a
#print axioms c11_5
#print axioms t11_6
#print axioms d12_1
#print axioms t12_2
#print axioms p12_3a
#print axioms p12_3b
#print axioms t12_4
#print axioms c12_5a
#print axioms c12_5b
#print axioms p13_2a
#print axioms p13_2b
#print axioms p13_2c
#print axioms p13_2d
#print axioms t13_4a
#print axioms t13_4b
#print axioms c13_5
#print axioms t13_6
#print axioms t14_3a
#print axioms t14_3b
#print axioms t14_3c
#print axioms t14_4
#print axioms d14_5
#print axioms t14_6a
#print axioms p14_8a
#print axioms p14_8b
#print axioms p14_8c
#print axioms p14_8d
#print axioms p14_8e
#print axioms t14_9
#print axioms d15_1
#print axioms t15_2
#print axioms d15_4a
#print axioms d15_4b
#print axioms t15_5a
section CoverageSupplement
open TopologicalSpace
variable {X : Type u} {Y : Type v}
-- TOP-D-2.5: Mathlib orders topologies in reverse order of open families.
def d2_5 (t₁ t₂ : TopologicalSpace X) : Prop :=
  ∀ U : Set X, t₁.IsOpen U → t₂.IsOpen U
-- TOP-P-2.6
theorem p2_6a (T : Set (TopologicalSpace X)) (U : Set X) :
    (sSup T).IsOpen U ↔ ∀ t ∈ T, t.IsOpen U := by
  exact isOpen_sSup_iff
theorem p2_6b (S : Set (Set X)) :
    ∃ t : TopologicalSpace X, (∀ U ∈ S, t.IsOpen U) ∧
      ∀ t' : TopologicalSpace X, (∀ U ∈ S, t'.IsOpen U) → d2_5 t t' := by
  refine ⟨generateFrom S, ?_, ?_⟩
  · intro U hU
    exact GenerateOpen.basic U hU
  · intro t' ht'
    exact le_generateFrom ht'

-- TOP-T-3.2: existence AND uniqueness of topology with prescribed basis.
theorem t3_2 (B : Set (Set X)) :
    (∃! t : TopologicalSpace X, @IsTopologicalBasis X t B) ↔
      (⋃₀ B = univ ∧
        ∀ U ∈ B, ∀ V ∈ B, ∀ x ∈ U ∩ V,
          ∃ W ∈ B, x ∈ W ∧ W ⊆ U ∩ V) := by
  constructor
  · rintro ⟨t, ht, _⟩
    exact ⟨ht.sUnion_eq, ht.exists_subset_inter⟩
  · rintro ⟨hcover, hrefine⟩
    refine ⟨generateFrom B, @IsTopologicalBasis.mk X (generateFrom B) B hrefine hcover rfl, ?_⟩
    intro t ht
    exact ht.eq_generateFrom

-- TOP-D-3.4 / TOP-T-3.5: finite intersections, including empty intersection.
theorem t3_5b (S : Set (Set X)) :
    @IsTopologicalBasis X (generateFrom S)
      ((fun F : Set (Set X) => ⋂₀ F) '' {F | F.Finite ∧ F ⊆ S}) :=
  @isTopologicalBasis_of_subbasis X (generateFrom S) S rfl

variable [TopologicalSpace X] [TopologicalSpace Y]
-- TOP-P-4.2: basis elements containing the point form a local basis.
theorem p4_2b (B : Set (Set X)) (hB : IsTopologicalBasis B)
    (x : X) (U : Set X) :
    U ∈ 𝓝 x ↔ ∃ V ∈ B, x ∈ V ∧ V ⊆ U :=
  hB.mem_nhds_iff

-- TOP-T-4.4: closure characterized by arbitrary neighborhoods.
theorem t4_4a (A : Set X) (x : X) :
    x ∈ closure A ↔ ∀ U ∈ 𝓝 x, (U ∩ A).Nonempty := by
  constructor
  · intro h U hU
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨y, hyV, hyA⟩ := mem_closure_iff.mp h V hVo hxV
    exact ⟨y, hVU hyV, hyA⟩
  · intro h
    apply mem_closure_iff.mpr
    intro V hVo hxV
    exact h V (hVo.mem_nhds hxV)

-- TOP-C-4.7
theorem c4_7a (A : Set X) :
    Dense A ↔ ∀ U : Set X, IsOpen U → U.Nonempty → (U ∩ A).Nonempty := by
  simpa using (isTopologicalBasis_opens (α := X)).dense_iff (s := A)
theorem c4_7b (B : Set (Set X)) (hB : IsTopologicalBasis B) (A : Set X) :
    Dense A ↔ ∀ U ∈ B, U.Nonempty → (U ∩ A).Nonempty :=
  hB.dense_iff

-- TOP-P-5.6: bijection, inverse continuity, open/closed maps.
theorem p5_6a (e : X ≃ Y) : Continuous e.symm ↔ IsOpenMap e := by
  constructor
  · intro h U hU
    have he : e '' U = e.symm ⁻¹' U := by
      ext y
      simp
    rw [he]
    exact hU.preimage h
  · intro h
    apply continuous_def.mpr
    intro U hU
    have he : e.symm ⁻¹' U = e '' U := by
      ext y
      simp
    rw [he]
    exact h U hU
theorem p5_6b (e : X ≃ Y) : Continuous e.symm ↔ IsClosedMap e := by
  constructor
  · intro h U hU
    have he : e '' U = e.symm ⁻¹' U := by
      ext y
      simp
    rw [he]
    exact hU.preimage h
  · intro h
    apply continuous_iff_isClosed.mpr
    intro U hU
    have he : e.symm ⁻¹' U = e '' U := by
      ext y
      simp
    rw [he]
    exact h U hU

-- TOP-P-6.2: all closed sets and closure of a subset in the subspace.
theorem p6_2b (A : Set X) (B : Set A) :
    IsClosed B ↔ ∃ F : Set X, IsClosed F ∧
      (Subtype.val : A → X) ⁻¹' F = B := by
  exact isClosed_induced_iff
theorem p6_2c (A : Set X) (B : Set A) :
    closure B = (Subtype.val : A → X) ⁻¹' closure (Subtype.val '' B) := by
  exact IsInducing.subtypeVal.closure_eq_preimage_closure_image B
theorem p6_2d (A : Set X) (B : Set (Set X)) (hB : IsTopologicalBasis B) :
    IsTopologicalBasis ((fun U => (Subtype.val : A → X) ⁻¹' U) '' B) :=
  IsInducing.subtypeVal.isTopologicalBasis hB

-- TOP-T-9.4
theorem t9_4a [FirstCountableTopology X] (A : Set X) (x : X) :
    x ∈ closure A ↔ ∃ s : ℕ → X, (∀ n, s n ∈ A) ∧ Tendsto s atTop (𝓝 x) :=
  mem_closure_iff_seq_limit
theorem t9_4b [FirstCountableTopology X] (f : X → Y) :
    Continuous f ↔ ∀ (s : ℕ → X) (x : X),
      Tendsto s atTop (𝓝 x) → Tendsto (f ∘ s) atTop (𝓝 (f x)) := by
  constructor
  · intro h s x hs
    exact h.continuousAt.tendsto.comp hs
  · intro h
    apply SeqContinuous.continuous
    intro s x hs
    exact h s x hs

-- TOP-P-9.5
theorem p9_5a [SecondCountableTopology X] : FirstCountableTopology X :=
  inferInstance
theorem p9_5b [SecondCountableTopology X] : SeparableSpace X :=
  inferInstance
theorem p9_5c [SecondCountableTopology X] {J : Type w} (U : J → Set X)
    (ho : ∀ j, IsOpen (U j)) (hc : (⋃ j, U j) = univ) :
    ∃ J' : Set J, J'.Countable ∧ (⋃ j ∈ J', U j) = univ := by
  obtain ⟨J', hJ', he⟩ := isOpen_iUnion_countable U ho
  exact ⟨J', hJ', he.trans hc⟩

-- TOP-P-10.5: normal shrinking property.
theorem p10_5b [NormalSpace X] (F U : Set X) (hF : IsClosed F)
    (hU : IsOpen U) (hFU : F ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ F ⊆ V ∧ closure V ⊆ U :=
  normal_exists_closure_subset hF hU hFU

-- TOP-T-11.2 converse (same universe as X, adequate for families of subsets).
theorem t11_2b
    (h : ∀ (J : Type u) (F : J → Set X), (∀ j, IsClosed (F j)) →
      (∀ s : Finset J, (⋂ j ∈ s, F j).Nonempty) →
      (⋂ j, F j).Nonempty) : IsCompact (univ : Set X) := by
  apply isCompact_of_finite_subfamily_closed
  intro J F hc hd
  by_contra hn
  have hf : ∀ s : Finset J, (⋂ j ∈ s, F j).Nonempty := by
    intro s
    by_contra hs
    apply hn
    refine ⟨s, Set.disjoint_left.mpr ?_⟩
    intro x _ hx
    exact hs ⟨x, hx⟩
  obtain ⟨x, hx⟩ := h J F hc hf
  exact Set.disjoint_left.mp hd (Set.mem_univ x) hx

-- TOP-P-14.2 (clopen criterion)
theorem p14_2a : PreconnectedSpace X ↔
    ∀ U : Set X, IsClopen U → U = ∅ ∨ U = univ :=
  preconnectedSpace_iff_clopen
end CoverageSupplement

section MetricBasisSupplement
open TopologicalSpace
variable {X : Type u} [MetricSpace X]
-- TOP-C-3.3
theorem c3_3a : IsTopologicalBasis
    {U : Set X | ∃ (x : X) (r : ℝ), 0 < r ∧ U = Metric.ball x r} := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro U ⟨x, r, hr, rfl⟩
    exact Metric.isOpen_ball
  · intro x U hx ho
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho x hx
    exact ⟨Metric.ball x r, ⟨x, r, hr, rfl⟩, Metric.mem_ball_self hr, hsub⟩
theorem c3_3b : IsTopologicalBasis
    {U : Set X | ∃ (x : X) (r : ℚ), 0 < r ∧ U = Metric.ball x (r : ℝ)} := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro U ⟨x, r, hr, rfl⟩
    exact Metric.isOpen_ball
  · intro x U hx ho
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho x hx
    obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn hr
    have hq : 0 < q := by exact_mod_cast hq0
    exact ⟨Metric.ball x (q : ℝ), ⟨x, q, hq, rfl⟩,
      Metric.mem_ball_self hq0, (Metric.ball_subset_ball hqr.le).trans hsub⟩

-- TOP-T-9.6
theorem t9_6a : FirstCountableTopology X := inferInstance
theorem t9_6b : SecondCountableTopology X ↔ SeparableSpace X := by
  constructor
  · intro h
    letI := h
    infer_instance
  · intro h
    letI := h
    exact UniformSpace.secondCountable_of_separable X
end MetricBasisSupplement

section ProductBasisSupplement
open TopologicalSpace
variable {J : Type w} {X : J → Type u} [∀ j, TopologicalSpace (X j)]
-- TOP-P-7.2: finite support boxes; unspecified coordinates are unrestricted.
theorem p7_2 : IsTopologicalBasis
    {S : Set (∀ j, X j) | ∃ (U : ∀ j, Set (X j)) (F : Finset J),
      (∀ j, j ∈ F → IsOpen (U j)) ∧ S = (F : Set J).pi U} := by
  exact isTopologicalBasis_pi (fun j => isTopologicalBasis_opens)
end ProductBasisSupplement

section BaireSupplement
variable {X : Type u} [MetricSpace X] [CompleteSpace X]
-- TOP-T-15.5: first category sets have empty interior.
theorem t15_5b (A : Set X) (hA : d15_4b A) : interior A = ∅ := by
  obtain ⟨F, hF, rfl⟩ := hA
  have hclosed : ∀ n, IsClosed (closure (F n)) := fun _ => isClosed_closure
  have hnd : ∀ n, IsNowhereDense (closure (F n)) := by
    intro n
    change interior (closure (closure (F n))) = ∅
    rw [isClosed_closure.closure_eq]
    exact hF n
  have he := interior_iUnion_eq_empty_of_isClosed_nat hclosed hnd
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hsub : (⋃ n, F n) ⊆ ⋃ n, closure (F n) :=
    Set.iUnion_mono fun n => subset_closure
  have hx' := interior_mono hsub hx
  rw [he] at hx'
  exact hx'

-- TOP-C-15.6
theorem c15_6 [Nonempty X] (F : ℕ → Set X)
    (hc : ∀ n, IsClosed (F n)) (hcover : (⋃ n, F n) = univ) :
    ∃ n, (interior (F n)).Nonempty :=
  nonempty_interior_of_iUnion_of_closed hc hcover
end BaireSupplement

#print axioms d2_5
#print axioms p2_6a
#print axioms p2_6b
#print axioms t3_2
#print axioms t3_5b
#print axioms p4_2b
#print axioms t4_4a
#print axioms c4_7a
#print axioms c4_7b
#print axioms p5_6a
#print axioms p5_6b
#print axioms p6_2b
#print axioms p6_2c
#print axioms p6_2d
#print axioms t9_4a
#print axioms t9_4b
#print axioms p9_5a
#print axioms p9_5b
#print axioms p9_5c
#print axioms p10_5b
#print axioms t11_2b
#print axioms p14_2a
#print axioms c3_3a
#print axioms c3_3b
#print axioms t9_6a
#print axioms t9_6b
#print axioms p7_2
#print axioms t15_5b
#print axioms c15_6
section UniversalPropertiesSupplement
open TopologicalSpace
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
-- TOP-T-5.2: continuity tested on a subbasis.
theorem t5_2e (S : Set (Set Y)) (hS : (inferInstance : TopologicalSpace Y) = generateFrom S)
    (f : X → Y) :
    Continuous f ↔ ∀ U ∈ S, IsOpen (f ⁻¹' U) := by
  change @Continuous X Y _ (inferInstance : TopologicalSpace Y) f ↔ _
  rw [hS]
  exact continuous_generateFrom_iff

-- TOP-P-8.2: coinduced topology is the finest making q continuous.
-- Mathlib's order is reverse inclusion of the open families.
theorem p8_2c (q : X → Y) (t : TopologicalSpace Y) :
    @Continuous X Y inferInstance t q ↔
      TopologicalSpace.coinduced q (inferInstance : TopologicalSpace X) ≤ t :=
  continuous_iff_coinduced_le
theorem p8_2d (q : X → Y) (V : Set Y) :
    (TopologicalSpace.coinduced q (inferInstance : TopologicalSpace X)).IsOpen V ↔
      IsOpen (q ⁻¹' V) := Iff.rfl

-- TOP-D-6.1: open subsets of a subspace are traces of ambient opens.
theorem d6_1 (A : Set X) (U : Set A) :
    IsOpen U ↔ ∃ V : Set X, IsOpen V ∧ (Subtype.val : A → X) ⁻¹' V = U := by
  exact isOpen_induced_iff

-- TOP-D-6.4: Mathlib embedding compared with homeomorphism onto the range.
theorem d6_4 (f : X → Y) (hf : IsEmbedding f) :
    ∃ e : X ≃ₜ Set.range f, ∀ x, (e x : Y) = f x := by
  exact ⟨hf.toHomeomorph, fun _ => rfl⟩
end UniversalPropertiesSupplement

section ProductSupplement
open TopologicalSpace
variable {J : Type w} {X : J → Type u} {Y : J → Type v}
variable [∀ j, TopologicalSpace (X j)] [∀ j, TopologicalSpace (Y j)]
-- TOP-T-7.3: coarsest topology making all projections continuous.
theorem t7_3b (t : TopologicalSpace (∀ j, X j))
    (h : ∀ j, @Continuous (∀ i, X i) (X j) t inferInstance (fun x => x j)) :
    t ≤ (Pi.topologicalSpace : TopologicalSpace (∀ j, X j)) := by
  change t ≤ ⨅ j, TopologicalSpace.induced (fun x : (∀ j, X j) => x j) inferInstance
  exact le_iInf fun j => continuous_iff_le_induced.mp (h j)

-- TOP-C-7.4: product of homeomorphisms.
theorem c7_4b (e : ∀ j, X j ≃ₜ Y j) :
    ∃ H : (∀ j, X j) ≃ₜ (∀ j, Y j), ∀ x j, H x j = e j (x j) := by
  let H : (∀ j, X j) ≃ₜ (∀ j, Y j) :=
    { toEquiv :=
        { toFun := fun x j => e j (x j)
          invFun := fun y j => (e j).symm (y j)
          left_inv := by intro x; funext j; simp
          right_inv := by intro y; funext j; simp }
      continuous_toFun := continuous_pi fun j => (e j).continuous.comp (continuous_apply j)
      continuous_invFun := continuous_pi fun j => (e j).symm.continuous.comp (continuous_apply j) }
  exact ⟨H, fun _ _ => rfl⟩

-- TOP-P-10.7: separation under arbitrary products.
theorem p10_7e [∀ j, T0Space (X j)] : T0Space (∀ j, X j) := inferInstance
theorem p10_7f [∀ j, T1Space (X j)] : T1Space (∀ j, X j) := inferInstance
theorem p10_7g [∀ j, T2Space (X j)] : T2Space (∀ j, X j) := inferInstance
theorem p10_7h [∀ j, RegularSpace (X j)] : RegularSpace (∀ j, X j) := inferInstance

-- TOP-T-14.6: product of nonempty path-connected spaces.
theorem t14_6d [∀ j, PathConnectedSpace (X j)] :
    PathConnectedSpace (∀ j, X j) := inferInstance
end ProductSupplement

section SeparationSupplement
variable {X : Type u} [TopologicalSpace X]
-- TOP-P-10.5: regularity iff open neighborhoods can be shrunk.
theorem p10_5a : RegularSpace X ↔
    ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U := by
  have he := (regularSpace_tfae X).out 1 4
  constructor
  · intro h x U ho hx
    obtain ⟨F, hFn, hFc, hFU⟩ := he.mp h x U (ho.mem_nhds hx)
    refine ⟨interior F, isOpen_interior, mem_interior_iff_mem_nhds.mpr hFn, ?_⟩
    exact (closure_minimal interior_subset hFc).trans hFU
  · intro h
    apply he.mpr
    intro x U hU
    obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp hU
    obtain ⟨V, hVo, hxV, hVW⟩ := h x W hWo hxW
    exact ⟨closure V, mem_of_superset (hVo.mem_nhds hxV) subset_closure,
      isClosed_closure, hVW.trans hWU⟩

-- TOP-P-10.5: converse of normal shrinking property.
theorem p10_5c
    (h : ∀ (F U : Set X), IsClosed F → IsOpen U → F ⊆ U →
      ∃ V : Set X, IsOpen V ∧ F ⊆ V ∧ closure V ⊆ U) : NormalSpace X := by
  constructor
  intro F K hF hK hd
  have hsub : F ⊆ Kᶜ := by
    intro x hx hk
    exact Set.disjoint_left.mp hd hx hk
  obtain ⟨V, hVo, hFV, hVK⟩ := h F Kᶜ hF hK.isOpen_compl hsub
  refine ⟨V, (closure V)ᶜ, hVo, isClosed_closure.isOpen_compl, hFV, ?_, ?_⟩
  · intro x hx hk
    exact (hVK hk) hx
  · exact Set.disjoint_left.mpr fun x hx hv => hv (subset_closure hx)

-- TOP-P-10.7: closed subspaces inherit normality.
theorem p10_7i [NormalSpace X] (A : Set X) (hA : IsClosed A) : NormalSpace A := by
  exact (hA.isClosedEmbedding_subtypeVal).normalSpace

-- TOP-T-11.4: separate a compact set from an outside point by disjoint opens.
theorem t11_4b [T2Space X] (K : Set X) (hK : IsCompact K)
    (x : X) (hx : x ∉ K) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ x ∈ V ∧ Disjoint U V :=
  hK.separation_of_notMem hx
end SeparationSupplement

section ConnectedSupplement
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
-- TOP-P-14.2: no continuous surjection to the discrete two-point space.
theorem p14_2b : PreconnectedSpace X ↔
    ¬ ∃ f : X → Bool, Continuous f ∧ Function.Surjective f := by
  classical
  constructor
  · intro h
    letI := h
    rintro ⟨f, hf, hs⟩
    have hc : IsClopen (f ⁻¹' ({true} : Set Bool)) :=
      (isClopen_discrete _).preimage hf
    obtain ⟨a, ha⟩ := hs true
    obtain ⟨b, hb⟩ := hs false
    have ha' : a ∈ f ⁻¹' ({true} : Set Bool) := by simp [ha]
    have hb' : b ∉ f ⁻¹' ({true} : Set Bool) := by simp [hb]
    rcases (preconnectedSpace_iff_clopen.mp h) _ hc with he | he
    · simpa [he] using ha'
    · exact hb' (by simp [he])
  · intro h
    apply preconnectedSpace_of_forall_constant
    intro f hf x y
    by_contra hn
    apply h
    refine ⟨f, hf, ?_⟩
    intro b
    cases hfx : f x <;> cases hfy : f y <;> cases b <;>
      simp_all <;> first | exact ⟨x, hfx⟩ | exact ⟨y, hfy⟩

-- TOP-T-14.6: continuous image of a path-connected set.
theorem t14_6c (A : Set X) (hA : IsPathConnected A) (f : X → Y)
    (hf : Continuous f) : IsPathConnected (f '' A) := hA.image hf

-- TOP-T-14.6: nonempty convex subsets in Euclidean space.
theorem t14_6b (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (hA : Convex ℝ A) (hn : A.Nonempty) : IsPathConnected A := by
  exact hA.isPathConnected hn
end ConnectedSupplement

#print axioms t5_2e
#print axioms p8_2c
#print axioms p8_2d
#print axioms d6_1
#print axioms d6_4
#print axioms t7_3b
#print axioms c7_4b
#print axioms p10_7e
#print axioms p10_7f
#print axioms p10_7g
#print axioms p10_7h
#print axioms t14_6d
#print axioms p10_5a
#print axioms p10_5c
#print axioms p10_7i
#print axioms t11_4b
#print axioms p14_2b
#print axioms t14_6c
#print axioms t14_6b
section DefinitionAlignment
variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]
-- TOP-D-4.1: the filter representation of an ordinary neighborhood.
theorem d4_1a (x : X) (U : Set X) :
    d4_1Neighborhood x U ↔ U ∈ 𝓝 x := by
  constructor
  · rintro ⟨V, ho, hx, hs⟩
    exact mem_of_superset (ho.mem_nhds hx) hs
  · intro h
    obtain ⟨V, hs, ho, hx⟩ := mem_nhds_iff.mp h
    exact ⟨V, ho, hx, hs⟩

def d4_1LocalBasis (x : X) (B : Set (Set X)) : Prop :=
  (∀ U ∈ B, IsOpen U ∧ x ∈ U) ∧
  ∀ V ∈ 𝓝 x, ∃ U ∈ B, U ⊆ V

-- TOP-D-4.3: exact set-family definitions in the manuscript.
theorem d4_3a (A : Set X) :
    interior A = ⋃₀ {U : Set X | IsOpen U ∧ U ⊆ A} := rfl
theorem d4_3b (A : Set X) :
    closure A = ⋂₀ {F : Set X | IsClosed F ∧ A ⊆ F} := rfl
theorem d4_3c (A : Set X) :
    frontier A = closure A ∩ closure Aᶜ := by
  rw [frontier, Set.diff_eq, closure_eq_compl_interior_compl (s := Aᶜ), compl_compl]

-- TOP-D-5.1: pointwise continuity with ordinary neighborhoods.
theorem d5_1a (f : X → Y) :
    Continuous f ↔ ∀ V : Set Y, IsOpen V → IsOpen (f ⁻¹' V) :=
  continuous_def
theorem d5_1b (f : X → Y) (x : X) :
    ContinuousAt f x ↔ ∀ V ∈ 𝓝 (f x), ∃ U ∈ 𝓝 x, MapsTo f U V := by
  constructor
  · intro h V hV
    exact ⟨f ⁻¹' V, h hV, fun _ hx => hx⟩
  · intro h
    change Tendsto f (𝓝 x) (𝓝 (f x))
    intro V hV
    obtain ⟨U, hU, hmap⟩ := h V hV
    change f ⁻¹' V ∈ 𝓝 x
    exact Filter.mem_of_superset hU (show U ⊆ f ⁻¹' V from hmap)

-- TOP-D-5.5: exact definitions of open/closed maps.
theorem d5_5a (f : X → Y) :
    IsOpenMap f ↔ ∀ A : Set X, IsOpen A → IsOpen (f '' A) := Iff.rfl
theorem d5_5b (f : X → Y) :
    IsClosedMap f ↔ ∀ A : Set X, IsClosed A → IsClosed (f '' A) := Iff.rfl

-- TOP-D-10.4: the manuscript includes T1 in regularity and normality.
def d10_4Regular : Prop := T1Space X ∧ RegularSpace X
def d10_4Normal : Prop := T1Space X ∧ NormalSpace X

-- TOP-D-11.1: open cover formulation, not a Hausdorff condition.
theorem d11_1 (A : Set X) :
    IsCompact A ↔ ∀ (J : Type u) (U : J → Set X),
      (∀ j, IsOpen (U j)) → A ⊆ ⋃ j, U j →
      ∃ F : Finset J, A ⊆ ⋃ j ∈ F, U j := by
  constructor
  · intro h J U ho hc
    exact h.elim_finite_subcover U ho hc
  · intro h
    apply isCompact_of_finite_subcover
    intro J U ho hc
    exact h J U ho hc

-- TOP-D-12.1: filter order vs membership of all neighborhoods.
theorem d12_1a (F : Filter X) (x : X) :
    d12_1 F x ↔ ∀ U ∈ 𝓝 x, U ∈ F := Iff.rfl

-- TOP-P-12.3: membership in the pushforward ultrafilter.
theorem p12_3c (F : Ultrafilter X) (f : X → Y) (B : Set Y) :
    B ∈ F.map f ↔ f ⁻¹' B ∈ F := by
  rfl

-- TOP-D-14.5: an arc is a path with an embedding into the ambient space.
def d14_5Arc {x y : X} (p : Path x y) : Prop :=
  IsEmbedding (p : Set.Icc (0 : ℝ) 1 → X)

-- TOP-D-14.7: component is the union of all preconnected sets containing x.
theorem d14_7 (x : X) :
    connectedComponent x = ⋃₀ {A : Set X | IsPreconnected A ∧ x ∈ A} := by
  apply Subset.antisymm
  · intro y hy
    exact Set.mem_sUnion.mpr ⟨connectedComponent x,
      ⟨isPreconnected_connectedComponent, mem_connectedComponent⟩, hy⟩
  · intro y hy
    obtain ⟨A, hA, hyA⟩ := Set.mem_sUnion.mp hy
    exact hA.1.subset_connectedComponent hA.2 hyA

-- TOP-T-14.6: continuous image in the manuscript's empty-allowed convention.
theorem t14_6e (f : X → Y) (hf : Continuous f) (hs : Function.Surjective f)
    (h : d14_5 (X := X)) : d14_5 (X := Y) := by
  intro y z
  obtain ⟨a, rfl⟩ := hs y
  obtain ⟨b, rfl⟩ := hs z
  exact Joined.map (h a b : Joined a b) hf
end DefinitionAlignment

section MetricDefinitionAlignment
variable {X : Type u} [MetricSpace X]
-- TOP-D-1.1: elementary distance axioms.
theorem d1_1 (x y z : X) :
    0 ≤ dist x y ∧ (dist x y = 0 ↔ x = y) ∧
      dist x y = dist y x ∧ dist x z ≤ dist x y + dist y z :=
  ⟨dist_nonneg, dist_eq_zero, dist_comm _ _, dist_triangle _ _ _⟩

-- TOP-P-6.5: the subtype metric induces precisely the relative topology.
theorem p6_5b (A : Set X) (U : Set A) :
    d1_4Open U ↔ ∃ V : Set X, IsOpen V ∧ (Subtype.val : A → X) ⁻¹' V = U :=
  (t2_3 U).symm.trans (d6_1 A U)

-- TOP-D-13.1: epsilon characterization of Cauchy sequences.
theorem d13_1a (s : ℕ → X) :
    CauchySeq s ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, dist (s n) (s m) < ε := by
  exact Metric.cauchySeq_iff

-- TOP-D-13.3: sequential compactness in explicit sequence form.
theorem d13_3a (A : Set X) :
    IsSeqCompact A ↔ ∀ s : ℕ → X, (∀ n, s n ∈ A) →
      ∃ x ∈ A, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (s ∘ φ) atTop (𝓝 x) :=
  Iff.rfl
end MetricDefinitionAlignment

#print axioms d4_1a
#print axioms d4_1LocalBasis
#print axioms d4_3a
#print axioms d4_3b
#print axioms d4_3c
#print axioms d5_1a
#print axioms d5_1b
#print axioms d5_5a
#print axioms d5_5b
#print axioms d10_4Regular
#print axioms d10_4Normal
#print axioms d11_1
#print axioms d12_1a
#print axioms p12_3c
#print axioms d14_5Arc
#print axioms d14_7
#print axioms t14_6e
#print axioms d1_1
#print axioms p6_5b
#print axioms d13_1a
#print axioms d13_3a
#print axioms d1_4Open
#print axioms d4_1Neighborhood
#print axioms d3_4Generated
#print axioms d8_1
#print axioms d9_1
section FinalDefinitionSupplement
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
-- TOP-D-3.1: basis as the local refinement formulation.
theorem d3_1 (B : Set (Set X)) (h : IsTopologicalBasis B) (U : Set X) :
    IsOpen U ↔ ∀ x ∈ U, ∃ V ∈ B, x ∈ V ∧ V ⊆ U :=
  h.isOpen_iff

-- TOP-D-3.4: the actual finite intersections forming the subbasis definition.
def d3_4 (S : Set (Set X)) : Prop :=
  IsTopologicalBasis ((fun F : Set (Set X) => ⋂₀ F) '' {F | F.Finite ∧ F ⊆ S})

-- TOP-D-5.5: continuous bijections with continuous inverse give homeomorphisms.
theorem d5_5c (e : X ≃ Y) (hf : Continuous e) (hg : Continuous e.symm) :
    ∃ H : X ≃ₜ Y, ∀ x, H x = e x :=
  ⟨{ toEquiv := e, continuous_toFun := hf, continuous_invFun := hg }, fun _ => rfl⟩

-- TOP-D-9.3: second countability and separability with actual sets.
theorem d9_3a [SecondCountableTopology X] :
    ∃ B : Set (Set X), B.Countable ∧ IsTopologicalBasis B := by
  obtain ⟨B, hc, _, hb⟩ := exists_countable_basis X
  exact ⟨B, hc, hb⟩
theorem d9_3b [SeparableSpace X] :
    ∃ A : Set X, A.Countable ∧ Dense A := exists_countable_dense X

-- TOP-T-10.6 and TOP-T-11.6: the manuscript's T1 convention.
end FinalDefinitionSupplement

section MetricFinalSupplement
variable {X : Type u} [MetricSpace X]
-- TOP-D-13.1: equivalence, not only the implication from completeness.
theorem d13_1b : CompleteSpace X ↔
    ∀ s : ℕ → X, CauchySeq s → ∃ x : X, Tendsto s atTop (𝓝 x) := by
  constructor
  · intro h s hs
    letI := h
    exact cauchySeq_tendsto_of_complete hs
  · exact UniformSpace.complete_of_cauchySeq_tendsto

-- TOP-D-13.3: finite ball covering formulation of total boundedness.
theorem d13_3b (A : Set X) :
    TotallyBounded A ↔ ∀ ε > 0, ∃ F : Set X, F.Finite ∧
      A ⊆ ⋃ y ∈ F, Metric.ball y ε :=
  Metric.totallyBounded_iff

-- TOP-T-10.6: the T1 requirements of both manuscript notions.
theorem t10_6c : d10_4Regular (X := X) ∧ d10_4Normal (X := X) :=
  ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩⟩
end MetricFinalSupplement

section CompactFinalSupplement
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
-- TOP-T-11.6: normality with T1 included.
theorem t11_6b : d10_4Normal (X := X) :=
  ⟨inferInstance, inferInstance⟩
end CompactFinalSupplement

#print axioms d3_1
#print axioms d3_4
#print axioms d5_5c
#print axioms d9_3a
#print axioms d9_3b
#print axioms d13_1b
#print axioms d13_3b
#print axioms t10_6c
#print axioms t11_6b
section FurtherCoreCoverage
variable {X : Type u} [TopologicalSpace X]
-- TOP-D-9.3: converse to the countable basis characterization.
theorem d9_3c (B : Set (Set X)) (hc : B.Countable) (hb : IsTopologicalBasis B) :
    SecondCountableTopology X :=
  ⟨⟨B, hc, hb.eq_generateFrom⟩⟩
theorem d9_3d (A : Set X) (hc : A.Countable) (hd : Dense A) :
    SeparableSpace X := ⟨⟨A, hc, hd⟩⟩

-- TOP-D-9.1: convergence in the original eventual membership formulation.
theorem d9_1a (s : ℕ → X) (x : X) :
    d9_1 s x ↔ ∀ U ∈ 𝓝 x, ∃ N : ℕ, ∀ n ≥ N, s n ∈ U := by
  constructor
  · intro h U hU
    exact eventually_atTop.mp (h.eventually hU)
  · intro h
    intro U hU
    exact eventually_atTop.mpr (h U hU)

-- TOP-P-2.2: construction of topology from a family of closed sets.
def p2_2d (C : Set (Set X)) (he : ∅ ∈ C) (hu : univ ∈ C)
    (hi : ∀ D : Set (Set X), D ⊆ C → ⋂₀ D ∈ C)
    (hj : ∀ A ∈ C, ∀ B ∈ C, A ∪ B ∈ C) : TopologicalSpace X where
  IsOpen U := Uᶜ ∈ C
  isOpen_univ := by simpa using he
  isOpen_inter := by
    intro A B hA hB
    rw [Set.compl_inter]
    exact hj _ hA _ hB
  isOpen_sUnion := by
    intro S hS
    rw [Set.compl_sUnion]
    apply hi
    rintro A ⟨B, hB, rfl⟩
    exact hS B hB

-- TOP-D-14.1: separation formulation includes the empty space.
theorem d14_1 (h : PreconnectedSpace X) (U V : Set X)
    (hu : IsOpen U) (hv : IsOpen V) (hc : U ∪ V = univ)
    (hd : Disjoint U V) : U = ∅ ∨ V = ∅ := by
  letI := h
  by_contra hn
  push_neg at hn
  have hne := nonempty_inter hu hv hc hn.1 hn.2
  obtain ⟨x, hxU, hxV⟩ := hne
  exact Set.disjoint_left.mp hd hxU hxV
end FurtherCoreCoverage

section ExamplesMetric
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
-- TOP-E-1.2: Euclidean distance.
theorem e1_2a (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    dist x y = ‖x - y‖ := dist_eq_norm _ _
-- TOP-E-1.2: discrete distance satisfies every distance axiom.
noncomputable def discreteDist {A : Type*} (x y : A) : ℝ := by
  classical
  exact if x = y then 0 else 1
theorem e1_2b {A : Type*} (x y z : A) :
    0 ≤ discreteDist x y ∧ (discreteDist x y = 0 ↔ x = y) ∧
    discreteDist x y = discreteDist y x ∧
    discreteDist x z ≤ discreteDist x y + discreteDist y z := by
  classical
  by_cases hxy : x = y
  · subst y
    simp [discreteDist]
  · by_cases hyz : y = z
    · subst z
      simp [discreteDist, hxy, Ne.symm hxy]
    · by_cases hxz : x = z <;> simp [discreteDist, hxy, Ne.symm hxy, hyz, Ne.symm hyz, hxz]

-- TOP-Q-1.8: truncation of the distance at 1.
theorem q1_8 (x y z : X) :
    0 ≤ min (dist x y) 1 ∧
    (min (dist x y) 1 = 0 ↔ x = y) ∧
    min (dist x y) 1 = min (dist y x) 1 ∧
    min (dist x z) 1 ≤ min (dist x y) 1 + min (dist y z) 1 := by
  refine ⟨le_min dist_nonneg (by norm_num), ?_, ?_, ?_⟩
  · constructor
    · intro h
      by_cases hh : dist x y ≤ 1
      · exact dist_eq_zero.mp (by simpa [min_eq_left hh] using h)
      · rw [min_eq_right (le_of_not_ge hh)] at h
        norm_num at h
    · rintro rfl
      simp
  · rw [dist_comm x y]
  · have ht := dist_triangle x y z
    have hx : 0 ≤ dist x y := dist_nonneg
    have hy : 0 ≤ dist y z := dist_nonneg
    have hz : 0 ≤ dist x z := dist_nonneg
    by_cases ha : dist x y ≤ 1
    · rw [min_eq_left ha]
      by_cases hb : dist y z ≤ 1
      · rw [min_eq_left hb]
        exact (min_le_left _ _).trans ht
      · rw [min_eq_right (le_of_not_ge hb)]
        linarith [min_le_right (dist x z) (1 : ℝ)]
    · rw [min_eq_right (le_of_not_ge ha)]
      have hn : 0 ≤ min (dist y z) 1 := le_min hy (by norm_num)
      linarith [min_le_right (dist x z) (1 : ℝ)]
-- TOP-Q-1.9: actual product metric is the maximum metric.
theorem q1_9 (x y : X × Y) :
    dist x y = max (dist x.1 y.1) (dist x.2 y.2) := rfl

-- TOP-Q-2.9: finite metric spaces have discrete topology.
theorem q2_9 [Finite X] : DiscreteTopology X := inferInstance

-- TOP-Q-4.9: boundary of complement and of union.
theorem q4_9a (A : Set X) : frontier Aᶜ = frontier A := frontier_compl A
theorem q4_9b (A B : Set X) : frontier (A ∪ B) ⊆ frontier A ∪ frontier B := by
  rw [frontier, frontier, frontier, closure_union]
  intro x hx
  have hnA : x ∉ interior A := fun h => hx.2 (interior_mono Set.subset_union_left h)
  have hnB : x ∉ interior B := fun h => hx.2 (interior_mono Set.subset_union_right h)
  rcases hx.1 with h | h
  · exact Or.inl ⟨h, hnA⟩
  · exact Or.inr ⟨h, hnB⟩

-- TOP-Q-13.9: Euclidean space is complete.
theorem q13_9 (n : ℕ) : CompleteSpace (EuclideanSpace ℝ (Fin n)) := inferInstance
end ExamplesMetric

section ExamplesTopology
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
-- TOP-E-2.4: discrete and indiscrete topologies, cofinite topology.
theorem e2_4a (U : Set X) : (⊥ : TopologicalSpace X).IsOpen U := by
  trivial
theorem e2_4b (U : Set X) : (⊤ : TopologicalSpace X).IsOpen U ↔ U = ∅ ∨ U = univ := by
  exact TopologicalSpace.isOpen_top_iff U
theorem e2_4c (U : Set (CofiniteTopology X)) :
    IsOpen U ↔ U = ∅ ∨ Uᶜ.Finite :=
  CofiniteTopology.isOpen_iff'

-- TOP-Q-6.7: an open subset of an open subspace is ambient open.
theorem q6_7 (A : Set X) (hA : IsOpen A) (U : Set A) (hU : IsOpen U) :
    IsOpen ((Subtype.val : A → X) '' U) :=
  hA.isOpenMap_subtypeVal U hU

-- TOP-Q-6.8: successive induced topologies equal directly induced topology.
theorem q6_8 (A : Set X) (B : Set A) :
    (inferInstance : TopologicalSpace B) =
      TopologicalSpace.induced (fun b : B => ((b : A) : X)) inferInstance := by
  exact induced_compose

-- TOP-Q-8.6: composite quotient maps.
theorem q8_6 (q : X → Y) (r : Y → Z) (hq : d8_1 q) (hr : d8_1 r) :
    d8_1 (r ∘ q) := by
  refine ⟨hr.1.comp hq.1, ?_⟩
  intro V
  exact (hr.2 V).trans (hq.2 (r ⁻¹' V))

-- TOP-Q-8.7: open sets in the collapse quotient, explicitly in terms of
-- the equivalence relation whose only nonsingleton class is A.
def collapseRel (A : Set X) (x y : X) : Prop := x = y ∨ (x ∈ A ∧ y ∈ A)
def collapseSetoid (A : Set X) : Setoid X where
  r := collapseRel A
  iseqv := ⟨fun x => Or.inl rfl, by
    intro x y h
    rcases h with h | ⟨hx, hy⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hy, hx⟩, by
    intro x y z h₁ h₂
    rcases h₁ with h₁ | ⟨hx, hy⟩
    · subst y; exact h₂
    · rcases h₂ with h₂ | ⟨hy', hz⟩
      · subst z; exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩⟩
theorem q8_7 (A : Set X) (V : Set (Quotient (collapseSetoid A))) :
    IsOpen V ↔ IsOpen (Quotient.mk (collapseSetoid A) ⁻¹' V) := Iff.rfl

-- TOP-Q-9.8 and TOP-Q-9.9
theorem q9_8 [SecondCountableTopology X] (A : Set X) :
    SecondCountableTopology A := inferInstance
theorem q9_9 (n : ℕ) : SecondCountableTopology (EuclideanSpace ℝ (Fin n)) := inferInstance

-- TOP-Q-10.9
theorem q10_9 [T1Space X] [RegularSpace X] : T2Space X := inferInstance
-- TOP-Q-10.10
theorem q10_10 [T2Space Y] (f g : X → Y) (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x : X | f x = g x} := isClosed_eq hf hg

-- TOP-W-11.7
theorem w11_7 (a b : ℝ) : IsCompact (Set.Icc a b) := isCompact_Icc
-- TOP-Q-11.9
theorem q11_9 [Infinite X] [DiscreteTopology X] : ¬ CompactSpace X := by
  intro h
  letI := h
  have hF := (isCompact_univ : IsCompact (univ : Set X)).finite_of_discrete
  exact Set.infinite_univ hF
-- TOP-Q-11.10
theorem q11_10 : CompactSpace (CofiniteTopology X) := inferInstance

-- TOP-Q-12.7
theorem q12_7 [T2Space X] (F : Ultrafilter X) (x y : X)
    (hx : (F : Filter X) ≤ 𝓝 x) (hy : (F : Filter X) ≤ 𝓝 y) : x = y :=
  (t2_iff_ultrafilter.mp (inferInstance : T2Space X)) F hx hy

-- TOP-Q-13.10
theorem q13_10 [CompactSpace X] (F : ℕ → Set X) (hc : ∀ n, IsClosed (F n))
    (hn : ∀ n, (F n).Nonempty) (hm : Antitone F) :
    (⋂ n, F n).Nonempty := by
  apply t11_2a F hc
  intro s
  let m := s.sup id
  obtain ⟨x, hx⟩ := hn m
  refine ⟨x, Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => ?_⟩
  exact hm (Finset.le_sup (f := id) hn) hx

-- TOP-Q-14.12: locally constant maps are constant, including empty domain.
theorem q14_12 [PreconnectedSpace X] (f : X → Y)
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ y ∈ U, f y = f x) :
    ∀ x y, f x = f y := by
  classical
  intro x y
  let A : Set X := {z | f z = f x}
  have ho : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨U, hU, he⟩ := h z
    exact mem_of_superset hU fun t ht => (he t ht).trans hz
  have hoc : IsOpen Aᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨U, hU, he⟩ := h z
    exact mem_of_superset hU fun t ht htA => hz ((he t ht).symm.trans htA)
  have hc : IsClopen A := ⟨by simpa using hoc.isClosed_compl, ho⟩
  have hA : A.Nonempty := ⟨x, rfl⟩
  have he := hc.eq_univ hA
  have hy : y ∈ A := by rw [he]; exact Set.mem_univ y
  exact hy.symm
end ExamplesTopology

section ExamplesProducts
variable {J : Type w} {X : J → Type u}
variable [∀ j, TopologicalSpace (X j)]
-- TOP-Q-12.8: compact nonempty product implies every factor compact.
theorem q12_8 [CompactSpace (∀ j, X j)] (a : ∀ j, X j) (j : J) :
    CompactSpace (X j) := by
  classical
  have hsurj : Function.Surjective (fun x : (∀ i, X i) => x j) := by
    intro b
    exact ⟨Function.update a j b, by simp⟩
  exact hsurj.compactSpace (continuous_apply j)
end ExamplesProducts

section BaireExercise
variable {X : Type u} [MetricSpace X] [CompleteSpace X] [Nonempty X]
-- TOP-Q-15.10: monotonicity of the cover is actually unnecessary.
theorem q15_10 (F : ℕ → Set X) (hc : ∀ n, IsClosed (F n))
    (hcover : (⋃ n, F n) = univ) :
    ∃ (n : ℕ) (x : X) (r : ℝ), 0 < r ∧ Metric.ball x r ⊆ F n := by
  obtain ⟨n, x, hx⟩ := c15_6 F hc hcover
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  exact ⟨n, x, r, hr, hsub.trans interior_subset⟩
end BaireExercise

#print axioms d9_3c
#print axioms d9_3d
#print axioms d9_1a
#print axioms p2_2d
#print axioms d14_1
#print axioms e1_2a
#print axioms discreteDist
#print axioms e1_2b
#print axioms q1_8
#print axioms q1_9
#print axioms q2_9
#print axioms q4_9a
#print axioms q4_9b
#print axioms q13_9
#print axioms e2_4a
#print axioms e2_4b
#print axioms e2_4c
#print axioms q6_7
#print axioms q6_8
#print axioms q8_6
#print axioms collapseRel
#print axioms collapseSetoid
#print axioms q8_7
#print axioms q9_8
#print axioms q9_9
#print axioms q10_9
#print axioms q10_10
#print axioms w11_7
#print axioms q11_9
#print axioms q11_10
#print axioms q12_7
#print axioms q13_10
#print axioms q14_12
#print axioms q12_8
#print axioms q15_10
section MoreExamples
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

-- TOP-W-4.8: distance to a nonempty set detects its closure.
theorem w4_8 {M : Type*} [MetricSpace M] (A : Set M) (hA : A.Nonempty) :
    closure A = {x | Metric.infDist x A = 0} := by
  ext x
  exact Metric.mem_closure_iff_infDist_zero hA

-- TOP-Q-5.10: inclusion of (0,1) into R, with A the entire domain.
theorem q5_10 :
    ∃ (A : Set (Set.Ioo (0 : ℝ) 1)),
      Continuous (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) ∧
      (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) '' closure A ≠
        closure (Subtype.val '' A) := by
  refine ⟨univ, continuous_subtypeVal, ?_⟩
  rw [closure_univ, image_univ, Subtype.range_coe, closure_Ioo (by norm_num : (0 : ℝ) < 1).ne]
  intro h
  have hz : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  rw [← h] at hz
  exact (lt_irrefl 0) hz.1

-- TOP-Q-7.8: diagonal embedding (a continuous left inverse is fst).
theorem q7_8 : IsEmbedding (fun x : X => (x, x)) := by
  exact IsEmbedding.of_comp (continuous_id.prodMk continuous_id) continuous_fst IsEmbedding.id

-- TOP-W-12.6: tube lemma with full compact factor.
theorem w12_6 [CompactSpace Y] (x : X) (O : Set (X × Y)) (ho : IsOpen O)
    (h : ({x} : Set X) ×ˢ (univ : Set Y) ⊆ O) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ×ˢ (univ : Set Y) ⊆ O := by
  obtain ⟨U, V, hU, hV, hx, hy, huv⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := x)) (isCompact_univ : IsCompact (univ : Set Y)) ho h
  exact ⟨U, hU, hx (by simp), (Set.prod_mono Subset.rfl hy).trans huv⟩

-- TOP-W-7.5: finite product max metric, expressed via all its upper bounds.
-- The instance on the finite Pi type already induces the product topology.
theorem w7_5 {J : Type w} [Fintype J] {M : J → Type u}
    [∀ j, MetricSpace (M j)] (a b : ∀ j, M j) (r : ℝ) (hr : 0 ≤ r) :
    dist a b ≤ r ↔ ∀ j, dist (a j) (b j) ≤ r :=
  dist_pi_le_iff hr

-- TOP-Q-15.9: incompleteness is essential, explicit contraction on (0,1).
theorem q15_9 :
    ∃ (T : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1),
      ContractingWith (1 / 2 : ℝ≥0) T ∧ ¬ ∃ p, T p = p := by
  let T : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 :=
    fun x => ⟨(x : ℝ) / 2, by
      constructor
      · linarith [x.property.1]
      · linarith [x.property.2]⟩
  refine ⟨T, (d15_1 _ T).mpr ⟨by norm_num, ?_⟩, ?_⟩
  · intro x y
    change dist ((x : ℝ) / 2) ((y : ℝ) / 2) ≤
      ((1 / 2 : ℝ≥0) : ℝ) * dist (x : ℝ) (y : ℝ)
    rw [Real.dist_eq, Real.dist_eq]
    have he : (x : ℝ) / 2 - (y : ℝ) / 2 = ((x : ℝ) - (y : ℝ)) / 2 := by ring
    rw [he, abs_div]
    norm_num <;> ring_nf <;> norm_num
  · rintro ⟨p, hp⟩
    have he : (p : ℝ) / 2 = (p : ℝ) := congrArg Subtype.val hp
    linarith [p.property.1]

-- TOP-Q-4.10: union of singletons in (0,1) approaching 0.
theorem q4_10 :
    ∃ A : ℕ → Set ℝ, closure (⋃ n, A n) ≠ ⋃ n, closure (A n) := by
  let A : ℕ → Set ℝ := fun n => {1 / ((n : ℝ) + 1)}
  refine ⟨A, ?_⟩
  have hz : (0 : ℝ) ∈ closure (⋃ n, A n) := by
    apply mem_closure_iff_seq_limit.mpr
    refine ⟨fun n => 1 / ((n : ℝ) + 1), ?_, ?_⟩
    · intro n
      exact Set.mem_iUnion.mpr ⟨n, by simp [A]⟩
    · have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h
  intro he
  rw [he] at hz
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
  have hn' : (0 : ℝ) = 1 / ((n : ℝ) + 1) := by
    simpa [A, isClosed_singleton.closure_eq] using hn
  have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

end MoreExamples

#print axioms w4_8
#print axioms q5_10
#print axioms q7_8
#print axioms w12_6
#print axioms w7_5
#print axioms q15_9
#print axioms q4_10
section RemainingConcreteExamples
open scoped NNReal
-- TOP-W-1.6: the supremum metric of continuous functions on the closed unit interval.
theorem w1_6 (f g h : ContinuousMap (Set.Icc (0 : ℝ) 1) ℝ) :
    dist f g = (⨆ x, |f x - g x|) ∧
    (dist f g = 0 ↔ f = g) ∧ dist f g = dist g f ∧
    dist f h ≤ dist f g + dist g h := by
  refine ⟨?_, dist_eq_zero, dist_comm _ _, dist_triangle _ _ _⟩
  rw [ContinuousMap.dist_eq_iSup]
  simp only [Real.dist_eq]

-- TOP-E-1.7: in orthonormal coordinates finite-dimensional linear maps
-- are matrices. The scoped metric is the Frobenius metric (real or complex).
open scoped Matrix.Norms.Frobenius in
theorem e1_7 {𝕜 : Type*} [RCLike 𝕜] (m n : ℕ)
    (S T U : Matrix (Fin m) (Fin n) 𝕜) :
    dist S T = ‖S - T‖ ∧ (dist S T = 0 ↔ S = T) ∧
    dist S T = dist T S ∧ dist S U ≤ dist S T + dist T U :=
  ⟨dist_eq_norm _ _, dist_eq_zero, dist_comm _ _, dist_triangle _ _ _⟩

-- TOP-W-2.7: complements of the four specified open sets, on Fin 3.
theorem w2_7 (F : Set (Fin 3)) :
    (Fᶜ = ∅ ∨ Fᶜ = {0} ∨ Fᶜ = {0, 1} ∨ Fᶜ = univ) ↔
    (F = univ ∨ F = {1, 2} ∨ F = {2} ∨ F = ∅) := by
  classical
  have h₁ : ({0} : Set (Fin 3))ᶜ = {1, 2} := by
    ext x; fin_cases x <;> decide
  have h₂ : ({0, 1} : Set (Fin 3))ᶜ = {2} := by
    ext x; fin_cases x <;> decide
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (by simpa using congrArg (fun A : Set (Fin 3) => Aᶜ) h)
    · exact Or.inr (Or.inl (by simpa [h₁] using congrArg (fun A : Set (Fin 3) => Aᶜ) h))
    · exact Or.inr (Or.inr (Or.inl (by simpa [h₂] using congrArg (fun A : Set (Fin 3) => Aᶜ) h)))
    · exact Or.inr (Or.inr (Or.inr (by simpa using congrArg (fun A : Set (Fin 3) => Aᶜ) h)))
  · rintro (rfl | rfl | rfl | rfl)
    · simp
    · right; left; rw [← h₁, compl_compl]
    · right; right; left; rw [← h₂, compl_compl]
    · simp

-- TOP-W-3.6: the two families of open rays are the usual subbasis.
theorem w3_6 :
    (inferInstance : TopologicalSpace ℝ) =
      generateFrom {U : Set ℝ | ∃ a : ℝ, U = Ioi a ∨ U = Iio a} :=
  OrderTopology.topology_eq_generate_intervals

-- TOP-Q-3.8: construct the precise half-open interval topology, without
-- depending on the separate Counterexamples library.
def sorgenfreyBasis : Set (Set ℝ) :=
  {U | ∃ a b : ℝ, a < b ∧ U = Ico a b}
def sorgenfreyTopology : TopologicalSpace ℝ :=
  generateFrom sorgenfreyBasis

theorem q3_8a : @IsTopologicalBasis ℝ sorgenfreyTopology sorgenfreyBasis := by
  refine @IsTopologicalBasis.mk ℝ sorgenfreyTopology sorgenfreyBasis ?_ ?_ rfl
  · rintro U ⟨a,b,hab,rfl⟩ V ⟨c,d,hcd,rfl⟩ x hx
    have hxab : x ∈ Ico a b := hx.1
    have hxcd : x ∈ Ico c d := hx.2
    have he : x < min b d := lt_min hxab.2 hxcd.2
    refine ⟨Ico x (min b d), ⟨x,min b d,he,rfl⟩, ⟨le_rfl,he⟩, ?_⟩
    intro y hy
    exact ⟨⟨hxab.1.trans hy.1, hy.2.trans_le (min_le_left _ _)⟩,
      ⟨hxcd.1.trans hy.1, hy.2.trans_le (min_le_right _ _)⟩⟩
  · apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_sUnion.mpr ⟨Ico x (x+1), ⟨x,x+1,by linarith,rfl⟩,
      ⟨le_rfl,by linarith⟩⟩

theorem q3_8b : d2_5 (inferInstance : TopologicalSpace ℝ) sorgenfreyTopology := by
  intro U ho
  have hb : sorgenfreyTopology.IsOpen U ↔
      ∀ x ∈ U, ∃ V ∈ sorgenfreyBasis, x ∈ V ∧ V ⊆ U := @IsTopologicalBasis.isOpen_iff ℝ sorgenfreyTopology _ _ q3_8a
  apply hb.mpr
  intro x hx
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨Ico x (x+r), ⟨x,x+r,by linarith,rfl⟩, ⟨le_rfl,by linarith⟩, ?_⟩
  intro y hy
  apply hs
  change dist y x < r
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
  linarith [hy.2]

theorem q3_8c : ¬ d2_5 sorgenfreyTopology (inferInstance : TopologicalSpace ℝ) := by
  intro h
  have ho : sorgenfreyTopology.IsOpen (Ico (0 : ℝ) 1) :=
    GenerateOpen.basic _ ⟨0,1,by norm_num,rfl⟩
  have ho' := h _ ho
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho' 0 (by norm_num)
  have hm : -r/2 ∈ Metric.ball (0 : ℝ) r := by
    change dist (-r/2) 0 < r
    rw [Real.dist_eq, sub_zero, abs_of_nonpos (by linarith)]
    linarith
  have hn : (0 : ℝ) ≤ -r/2 := (hs hm).1
  linarith

-- TOP-Q-5.9: express both metric-open families directly in terms of
-- the distance functions. This proves equality of the induced topologies.
def openByDist {X : Type*} (d : X → X → ℝ) (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ r > 0, ∀ y, d x y < r → y ∈ U
theorem q5_9 {X : Type*} (d₁ d₂ : X → X → ℝ) (c C : ℝ)
    (hc : 0 < c) (hC : 0 < C)
    (h : ∀ x y, c * d₁ x y ≤ d₂ x y ∧ d₂ x y ≤ C * d₁ x y)
    (U : Set X) : openByDist d₁ U ↔ openByDist d₂ U := by
  constructor
  · intro ho x hx
    obtain ⟨r,hr,hs⟩ := ho x hx
    refine ⟨c*r,mul_pos hc hr,?_⟩
    intro y hy
    apply hs
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left hn hc.le
    exact (not_lt_of_ge (hh.trans (h x y).1)) hy
  · intro ho x hx
    obtain ⟨r,hr,hs⟩ := ho x hx
    refine ⟨r/C,div_pos hr hC,?_⟩
    intro y hy
    apply hs
    have hh : C * d₁ x y < r := by
      rw [mul_comm]
      exact (lt_div_iff₀ hC).mp hy
    exact (h x y).2.trans_lt hh

-- TOP-Q-3.9: a positive scalar multiple gives the same open families.
theorem q3_9 {X : Type*} (d : X → X → ℝ) (c : ℝ) (hc : 0 < c)
    (U : Set X) : openByDist d U ↔ openByDist (fun x y => c * d x y) U :=
  q5_9 d _ c c hc hc (fun _ _ => ⟨le_rfl,le_rfl⟩) U

-- TOP-W-5.7: first claim (the interval homeomorphism). The discrete
-- identity example is treated separately below.
theorem w5_7a : Nonempty (Set.Ioo (-1 : ℝ) 1 ≃ₜ ℝ) :=
  ⟨(orderIsoIooNegOneOne ℝ).toHomeomorph.symm⟩
theorem w5_7b : @Continuous ℝ ℝ ⊥ inferInstance id ∧
    ¬ @Continuous ℝ ℝ inferInstance ⊥ id := by
  refine ⟨continuous_def.mpr (fun _ _ => trivial), ?_⟩
  intro hc
  have ho : IsOpen ({0} : Set ℝ) := by
    have hd : (⊥ : TopologicalSpace ℝ).IsOpen ({0} : Set ℝ) := by trivial
    exact (@continuous_def ℝ ℝ (inferInstance : TopologicalSpace ℝ) ⊥ id).mp hc _ hd
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho 0 (by simp)
  have hm : r/2 ∈ Metric.ball (0 : ℝ) r := by
    change dist (r/2) 0 < r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by linarith)]
    linarith
  have he : r/2 = 0 := hs hm
  linarith

-- TOP-W-8.4: R / Z in Mathlib is AddCircle 1; Circle is the complex
-- unit circle, identified with the planar unit circle in coordinates.
theorem w8_4 : ∃ H : AddCircle (1 : ℝ) ≃ₜ Circle,
    ∀ t : ℝ, H (t : AddCircle (1 : ℝ)) = Circle.exp (2 * Real.pi * t) := by
  refine ⟨AddCircle.homeomorphCircle (by norm_num), ?_⟩
  intro t
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  norm_num

-- TOP-W-15.3: existence and uniqueness of the fixed point in [0,1].
theorem w15_3 : ∃! x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ Real.cos x = x := by
  let f : ℝ → ℝ := fun x => Real.cos x - x
  have hf : Continuous f := Real.continuous_cos.sub continuous_id
  have hzero : (0 : ℝ) ∈ Icc (f 1) (f 0) := by
    constructor
    · dsimp [f]; linarith [Real.cos_le_one 1]
    · norm_num [f]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf.continuousOn hzero
  have hxfix : Real.cos x = x := by dsimp [f] at he; linarith
  refine ⟨x,⟨hx,hxfix⟩,?_⟩
  intro y hy
  rcases lt_trichotomy y x with h | h | h
  · have hh := Real.cos_lt_cos_of_nonneg_of_le_pi hy.1.1
        (by linarith [hx.2,Real.pi_gt_three]) h
    linarith [hy.2,hxfix]
  · exact h
  · have hh := Real.cos_lt_cos_of_nonneg_of_le_pi hx.1
        (by linarith [hy.1.2,Real.pi_gt_three]) h
    linarith [hy.2,hxfix]

-- TOP-W-15.7: Baire argument. No isolated points means no open singleton.
theorem w15_7 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : ∀ x : X, ¬ IsOpen ({x} : Set X)) : ¬ Countable X := by
  intro hc
  letI := hc
  obtain ⟨s,hs⟩ := exists_surjective_nat X
  let F : ℕ → Set X := fun n => {s n}
  have hcover : (⋃ n, F n) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n,rfl⟩ := hs x
    exact Set.mem_iUnion.mpr ⟨n,by simp [F]⟩
  obtain ⟨n,hn⟩ := c15_6 F (fun _ => isClosed_singleton) hcover
  obtain ⟨x,hx⟩ := hn
  have hxs : x = s n := interior_subset hx
  have he : interior (F n) = F n := by
    apply Subset.antisymm interior_subset
    intro y hy
    have hy' : y = s n := hy
    simpa [hy',hxs] using hx
  apply h (s n)
  change IsOpen (F n)
  rw [← he]
  exact isOpen_interior

end RemainingConcreteExamples

#print axioms w1_6
#print axioms e1_7
#print axioms w2_7
#print axioms w3_6
#print axioms sorgenfreyBasis
#print axioms sorgenfreyTopology
#print axioms q3_8a
#print axioms q3_8b
#print axioms q3_8c
#print axioms openByDist
#print axioms q5_9
#print axioms q3_9
#print axioms w5_7a
#print axioms w5_7b
#print axioms w8_4
#print axioms w15_3
#print axioms w15_7
section ConcreteTopologyCompletion
-- TOP-Q-2.8: a three-point counterexample.
def oneOpenTopology {X : Type*} (A : Set X) : TopologicalSpace X where
  IsOpen U := U = ∅ ∨ U = A ∨ U = univ
  isOpen_univ := Or.inr (Or.inr rfl)
  isOpen_inter := by
    rintro U V (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp
  isOpen_sUnion := by
    classical
    intro S hS
    by_cases hu : univ ∈ S
    · right; right
      exact Set.eq_univ_of_forall fun x => Set.mem_sUnion.mpr ⟨univ,hu,Set.mem_univ x⟩
    · by_cases ha : A ∈ S
      · right; left
        apply Subset.antisymm
        · intro x hx
          obtain ⟨U,hU,hxU⟩ := Set.mem_sUnion.mp hx
          rcases hS U hU with he | he | he
          · simpa [he] using hxU
          · simpa [he] using hxU
          · exact (hu (he ▸ hU)).elim
        · intro x hx
          exact Set.mem_sUnion.mpr ⟨A,ha,hx⟩
      · left
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨U,hU,hxU⟩ := Set.mem_sUnion.mp hx
        rcases hS U hU with he | he | he
        · simpa [he] using hxU
        · exact ha (he ▸ hU)
        · exact hu (he ▸ hU)

theorem q2_8 : ∃ t₁ t₂ : TopologicalSpace (Fin 3),
    ¬ ∃ t : TopologicalSpace (Fin 3), ∀ U : Set (Fin 3),
      t.IsOpen U ↔ t₁.IsOpen U ∨ t₂.IsOpen U := by
  let A : Set (Fin 3) := {0}
  let B : Set (Fin 3) := {1}
  refine ⟨oneOpenTopology A,oneOpenTopology B,?_⟩
  rintro ⟨t,ht⟩
  have ha := (ht A).mpr (Or.inl (Or.inr (Or.inl rfl)))
  have hb := (ht B).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hab : t.IsOpen (A ∪ B) := @IsOpen.union _ _ _ t ha hb
  have h := (ht (A ∪ B)).mp hab
  change (A ∪ B = ∅ ∨ A ∪ B = A ∨ A ∪ B = univ) ∨
    (A ∪ B = ∅ ∨ A ∪ B = B ∨ A ∪ B = univ) at h
  rcases h with (he | he | he) | (he | he | he)
  · have hm : (0 : Fin 3) ∈ A ∪ B := by simp [A]
    rw [he] at hm; exact hm
  · have hm : (1 : Fin 3) ∈ A ∪ B := by simp [B]
    rw [he] at hm; simpa [A] using hm
  · have hm : (2 : Fin 3) ∈ A ∪ B := by rw [he]; trivial
    simpa [A,B] using hm
  · have hm : (1 : Fin 3) ∈ A ∪ B := by simp [B]
    rw [he] at hm; exact hm
  · have hm : (0 : Fin 3) ∈ A ∪ B := by simp [A]
    rw [he] at hm; simpa [B] using hm
  · have hm : (2 : Fin 3) ∈ A ∪ B := by rw [he]; trivial
    simpa [A,B] using hm

-- TOP-E-7.6: box topology and its strict difference from the product.
def boxBasis : Set (Set (ℕ → ℝ)) :=
  {S | ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ S = Set.pi univ U}
def boxTopology : TopologicalSpace (ℕ → ℝ) := generateFrom boxBasis
theorem e7_6a : @IsTopologicalBasis (ℕ → ℝ) boxTopology boxBasis := by
  refine @IsTopologicalBasis.mk (ℕ → ℝ) boxTopology boxBasis ?_ ?_ rfl
  · rintro S ⟨U,hU,rfl⟩ T ⟨V,hV,rfl⟩ x hx
    refine ⟨Set.pi univ (fun n => U n ∩ V n),
      ⟨_,fun n => (hU n).inter (hV n),rfl⟩,?_,?_⟩
    · intro n hn
      exact ⟨hx.1 n hn,hx.2 n hn⟩
    · intro y hy
      exact ⟨fun n hn => (hy n hn).1,fun n hn => (hy n hn).2⟩
  · apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_sUnion.mpr ⟨Set.pi univ (fun _ => univ),
      ⟨_,fun _ => isOpen_univ,rfl⟩,by simp⟩

def unitBox : Set (ℕ → ℝ) := Set.pi univ (fun _ => Ioo (-1 : ℝ) 1)
theorem e7_6b : boxTopology.IsOpen unitBox ∧ ¬ IsOpen unitBox := by
  refine ⟨GenerateOpen.basic _ ⟨_,fun _ => isOpen_Ioo,rfl⟩,?_⟩
  intro ho
  have hz : (fun _ : ℕ => (0 : ℝ)) ∈ unitBox := by
    intro n hn; norm_num
  obtain ⟨F,U,hU,hsub⟩ := isOpen_pi_iff.mp ho _ hz
  classical
  let j : ℕ := F.sup id + 1
  have hj : j ∉ F := by
    intro h
    have hh := Finset.le_sup (f := id) h
    change j ≤ F.sup id at hh
    dsimp [j] at hh
    omega
  let y : ℕ → ℝ := fun n => if n = j then 2 else 0
  have hy : y ∈ (F : Set ℕ).pi U := by
    intro n hn
    have hnj : n ≠ j := fun he => hj (he ▸ hn)
    simpa [y,hnj] using (hU n hn).2
  have hbad := hsub hy j (Set.mem_univ j)
  norm_num [y] at hbad

-- TOP-Q-7.7: product of arbitrary subspaces with their relative topologies.
theorem q7_7 {J : Type w} {X : J → Type u} [∀ j, TopologicalSpace (X j)]
    (A : ∀ j, Set (X j)) :
    IsEmbedding (fun x : (∀ j, A j) => fun j => (x j : X j)) :=
  IsEmbedding.piMap (fun j => IsEmbedding.subtypeVal)

-- TOP-W-6.6: relative open intervals and their closures in [0,1].
def unitSeg := Set.Icc (0 : ℝ) 1
theorem w6_6a :
    IsOpen {x : unitSeg | (x : ℝ) < 1/2} ∧
    IsOpen {x : unitSeg | 0 < (x : ℝ)} := by
  constructor
  · exact isOpen_Iio.preimage (continuous_subtypeVal : Continuous (Subtype.val : unitSeg → ℝ))
  · exact (isOpen_Ioi (a := (0 : ℝ))).preimage (continuous_subtypeVal : Continuous (Subtype.val : unitSeg → ℝ))
theorem w6_6b :
    closure {x : unitSeg | (x : ℝ) < 1/2} = {x : unitSeg | (x : ℝ) ≤ 1/2} ∧
    closure {x : unitSeg | 0 < (x : ℝ)} = (univ : Set unitSeg) := by
  have h₁ : (Subtype.val : unitSeg → ℝ) '' {x : unitSeg | (x : ℝ) < 1/2} =
      Ico (0 : ℝ) (1/2) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property.1,hx⟩
    · intro hz
      exact ⟨⟨z,⟨hz.1,by linarith [hz.2]⟩⟩,hz.2,rfl⟩
  have h₂ : (Subtype.val : unitSeg → ℝ) '' {x : unitSeg | 0 < (x : ℝ)} =
      Ioc (0 : ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,x.property.2⟩
    · intro hz
      exact ⟨⟨z,⟨hz.1.le,hz.2⟩⟩,hz.1,rfl⟩
  constructor
  · rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image,h₁,
      closure_Ico (by norm_num : (0 : ℝ) ≠ 1/2)]
    apply Set.ext
    intro x
    exact ⟨fun hx => hx.2,fun hx => ⟨x.property.1,hx⟩⟩
  · rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image,h₂,
      closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)]
    apply Set.ext
    intro x
    exact ⟨fun _ => Set.mem_univ x,fun _ => x.property⟩

-- TOP-E-5.8: local homeomorphism from C1 regularity and invertible derivative.
theorem e5_8 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (a : E) (D : E ≃L[ℝ] F)
    (hc : ContDiffAt ℝ 1 f a) (hd : HasFDerivAt f (D : E →L[ℝ] F) a) :
    ∃ e : OpenPartialHomeomorph E F, a ∈ e.source ∧ (e : E → F) = f := by
  have hs := hc.hasStrictFDerivAt hd (by norm_num)
  exact ⟨hs.toOpenPartialHomeomorph f,hs.mem_toOpenPartialHomeomorph_source,rfl⟩

-- TOP-Q-14.11: real line and plane cannot be homeomorphic because their
-- punctured spaces have different connectedness.
theorem q14_11 : ¬ Nonempty (ℝ ≃ₜ (Fin 2 → ℝ)) := by
  rintro ⟨e⟩
  have hr : 1 < Module.rank ℝ (Fin 2 → ℝ) := by
    rw [rank_fun']
    norm_num
  have hc := (isConnected_compl_singleton_of_one_lt_rank hr (e 0)).isPreconnected
  have hi := hc.image e.symm e.symm.continuous.continuousOn
  have he : e.symm '' ({e 0}ᶜ : Set (Fin 2 → ℝ)) = ({0}ᶜ : Set ℝ) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      intro hz
      apply hy
      change y = e 0
      rw [← hz]
      exact (e.apply_symm_apply y).symm
    · intro hx
      refine ⟨e x,?_,e.symm_apply_apply x⟩
      intro heq
      exact hx (e.injective heq)
  rw [he] at hi
  have ho := isPreconnected_iff_ordConnected.mp hi
  have hm : (0 : ℝ) ∈ ({0}ᶜ : Set ℝ) :=
    ho.out (show (-1 : ℝ) ∈ ({0}ᶜ : Set ℝ) by norm_num)
      (show (1 : ℝ) ∈ ({0}ᶜ : Set ℝ) by norm_num) (by norm_num)
  simpa using hm

end ConcreteTopologyCompletion

#print axioms oneOpenTopology
#print axioms q2_8
#print axioms boxBasis
#print axioms boxTopology
#print axioms e7_6a
#print axioms unitBox
#print axioms e7_6b
#print axioms q7_7
#print axioms unitSeg
#print axioms w6_6a
#print axioms w6_6b
#print axioms e5_8
#print axioms q14_11
section LastExamples
-- TOP-E-8.5: complementary subspaces in finite-dimensional real normed
-- spaces. The quotient norm topology agrees with the quotient topology.
theorem e8_5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U W : Submodule ℝ E) (h : IsCompl U W) :
    Nonempty ((E ⧸ U) ≃ₜ W) := by
  have ht : Submodule.IsTopCompl U W := ⟨h,
    (U.projection W h).continuous_of_finiteDimensional⟩
  exact ⟨(U.quotientEquivOfIsTopCompl W ht).toHomeomorph⟩

-- TOP-E-9.7: cocountable topology, given explicitly on the original type.
def cocountableTopology (X : Type*) : TopologicalSpace X where
  IsOpen U := U = ∅ ∨ Uᶜ.Countable
  isOpen_univ := by simp
  isOpen_inter := by
    intro U V hu hv
    rcases hu with rfl | hu
    · simp
    rcases hv with rfl | hv
    · simp
    · right
      rw [Set.compl_inter]
      exact hu.union hv
  isOpen_sUnion := by
    classical
    intro S hS
    by_cases he : ⋃₀ S = ∅
    · exact Or.inl he
    · right
      obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr he
      obtain ⟨U,hU,hxU⟩ := Set.mem_sUnion.mp hx
      rcases hS U hU with heU | hc
      · simpa [heU] using hxU
      · exact hc.mono (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hU))

theorem e9_7a {X : Type*} (s : ℕ → X) (x : X) :
    @Tendsto ℕ X s atTop (@nhds X (cocountableTopology X) x) ↔
    ∀ᶠ n in atTop, s n = x := by
  letI : TopologicalSpace X := cocountableTopology X
  constructor
  · intro h
    let B : Set X := Set.range s \ {x}
    have hc : B.Countable := (Set.countable_range s).mono Set.diff_subset
    have ho : IsOpen Bᶜ := by
      change Bᶜ = ∅ ∨ (Bᶜ)ᶜ.Countable
      exact Or.inr (by simpa using hc)
    have hx : x ∈ Bᶜ := by simp [B]
    have he := h.eventually (ho.mem_nhds hx)
    filter_upwards [he] with n hn
    by_contra hne
    exact hn ⟨⟨n,rfl⟩,hne⟩
  · intro h
    exact tendsto_const_nhds.congr' (by filter_upwards [h] with n hn; exact hn.symm)

theorem e9_7b {X : Type*} [Uncountable X] (x : X) :
    @Dense X (cocountableTopology X) ({x}ᶜ : Set X) := by
  letI : TopologicalSpace X := cocountableTopology X
  apply (dense_compl_singleton_iff_not_open).mpr
  intro ho
  change ({x} : Set X) = ∅ ∨ ({x} : Set X)ᶜ.Countable at ho
  rcases ho with he | hc
  · exact Set.singleton_ne_empty x he
  · have hh : (univ : Set X).Countable := by
      rw [← Set.union_compl_self ({x} : Set X)]
      exact (Set.countable_singleton x).union hc
    exact not_countable (Set.countable_univ_iff.mp hh)

theorem e9_7c {X : Type*} [Uncountable X] :
    ¬ @FirstCountableTopology X (cocountableTopology X) := by
  letI : TopologicalSpace X := cocountableTopology X
  intro h
  letI := h
  have hX : Nonempty X := inferInstance
  obtain ⟨x⟩ := hX
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp (e9_7b x x)
  have he := (e9_7a s x).mp ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  exact hs N (hN N le_rfl)

-- TOP-E-10.8: Sierpinski topology and infinite cofinite topology.
def sierpinskiTopology : TopologicalSpace Bool := oneOpenTopology {true}
theorem e10_8a : @T0Space Bool sierpinskiTopology ∧
    ¬ @T1Space Bool sierpinskiTopology := by
  letI : TopologicalSpace Bool := sierpinskiTopology
  constructor
  · apply (t0Space_iff_exists_isOpen_xor_mem Bool).mpr
    intro x y hxy
    cases x <;> cases y
    · exact (hxy rfl).elim
    · exact ⟨{true},Or.inr (Or.inl rfl),by simp⟩
    · exact ⟨{true},Or.inr (Or.inl rfl),by simp⟩
    · exact (hxy rfl).elim
  · intro h
    letI := h
    have ho : IsOpen ({false} : Set Bool) := by
      have hc : IsClosed ({true} : Set Bool) := isClosed_singleton
      convert hc.isOpen_compl using 1
      ext b; cases b <;> simp
    change ({false} : Set Bool) = ∅ ∨ {false} = {true} ∨ {false} = univ at ho
    rcases ho with he | he | he
    · exact Set.singleton_ne_empty false he
    · have hm : false ∈ ({false} : Set Bool) := by simp
      rw [he] at hm; simp at hm
    · have hm : true ∈ ({false} : Set Bool) := by rw [he]; trivial
      simp at hm

theorem e10_8b {X : Type*} [Infinite X] :
    T1Space (CofiniteTopology X) ∧ ¬ T2Space (CofiniteTopology X) := by
  constructor
  · constructor
    intro x
    exact CofiniteTopology.isClosed_iff.mpr (Or.inr (Set.finite_singleton x))
  · intro h
    letI := h
    have hnt : Nontrivial (CofiniteTopology X) := inferInstance
    obtain ⟨x,y,hxy⟩ := exists_pair_ne (CofiniteTopology X)
    obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := t2_separation hxy
    have hU := CofiniteTopology.isOpen_iff.mp hu ⟨x,hx⟩
    have hV := CofiniteTopology.isOpen_iff.mp hv ⟨y,hy⟩
    have hcov : (univ : Set (CofiniteTopology X)) ⊆ Uᶜ ∪ Vᶜ := by
      intro z hz
      by_cases hzu : z ∈ U
      · exact Or.inr (fun hzv => Set.disjoint_left.mp hd hzu hzv)
      · exact Or.inl hzu
    exact Set.infinite_univ ((hU.union hV).subset hcov)

-- TOP-E-13.7: bounded, complete discrete metric on an infinite set.
def discreteMetricSpace (X : Type*) : MetricSpace X := by
  letI : TopologicalSpace X := ⊥
  refine MetricSpace.ofDistTopology discreteDist ?_ ?_ ?_ ?_ ?_
  · intro x
    simp [discreteDist]
  · intro x y
    exact (e1_2b x y x).2.2.1
  · intro x y z
    exact (e1_2b x y z).2.2.2
  · intro U
    constructor
    · intro _ x hx
      refine ⟨1/2,by norm_num,?_⟩
      intro y hy
      by_cases he : x = y
      · simpa [← he] using hx
      · exfalso
        norm_num [discreteDist,he] at hy
    · intro _
      trivial
  · intro x y h
    exact (e1_2b x y x).2.1.mp h

theorem e13_7a (X : Type*) :
    @CompleteSpace X (discreteMetricSpace X).toUniformSpace := by
  letI : MetricSpace X := discreteMetricSpace X
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro s hs
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hs (1/2) (by norm_num)
  have he : ∀ n ≥ N, s n = s N := by
    intro n hn
    have hh := hN n hn N le_rfl
    change discreteDist (s n) (s N) < 1/2 at hh
    by_contra hne
    norm_num [discreteDist,hne] at hh
  exact ⟨s N,tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,fun n hn => (he n hn).symm⟩)⟩

theorem e13_7b (X : Type*) [Infinite X] :
    letI : MetricSpace X := discreteMetricSpace X
    (∀ x y : X, dist x y ≤ 1) ∧ ¬ TotallyBounded (univ : Set X) := by
  letI : MetricSpace X := discreteMetricSpace X
  constructor
  · intro x y
    change discreteDist x y ≤ 1
    classical
    by_cases h : x = y <;> simp [discreteDist,h]
  · intro ht
    obtain ⟨F,hF,hcov⟩ := Metric.totallyBounded_iff.mp ht (1/2) (by norm_num)
    have hall : (univ : Set X) ⊆ F := by
      intro x hx
      obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hcov hx)
      obtain ⟨hyF,hxy⟩ := Set.mem_iUnion.mp hy
      change discreteDist x y < 1/2 at hxy
      by_cases he : x = y
      · simpa [he] using hyF
      · exfalso
        norm_num [discreteDist,he] at hxy
    exact Set.infinite_univ (hF.subset hall)

end LastExamples

#print axioms e8_5
#print axioms cocountableTopology
#print axioms e9_7a
#print axioms e9_7b
#print axioms e9_7c
#print axioms sierpinskiTopology
#print axioms e10_8a
#print axioms e10_8b
#print axioms discreteMetricSpace
#print axioms e13_7a
#print axioms e13_7b
section FinalFourExamples

-- TOP-E-11.8: the interval with its endpoints identified.
-- EndpointIdent identifies precisely the two endpoints; the complex unit
-- circle represents the planar circle by real and imaginary coordinates.
theorem e11_8 :
    letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
    Nonempty (Quot (AddCircle.EndpointIdent (1 : ℝ) 0) ≃ₜ Circle) := by
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  exact ⟨(AddCircle.homeoIccQuot (1 : ℝ) 0).symm.trans
    (AddCircle.homeomorphCircle (by norm_num))⟩

-- TOP-E-13.8: compactness of the actual real orthogonal matrices.
-- Alternative to the Frobenius radius argument: each entry lies in [-1,1],
-- so the set is closed inside a compact finite product of intervals.
theorem e13_8 (n : ℕ) :
    IsCompact {A : Matrix (Fin n) (Fin n) ℝ | A.transpose * A = 1} := by
  let K : Set (Matrix (Fin n) (Fin n) ℝ) := (Set.Icc (-1 : ℝ) 1).matrix
  have hK : IsCompact K := isCompact_Icc.matrix
  have hc : IsClosed {A : Matrix (Fin n) (Fin n) ℝ | A.transpose * A = 1} := by
    apply isClosed_eq
    · apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      fun_prop
    · exact continuous_const
  refine hK.of_isClosed_subset hc ?_
  intro A hA i j
  have hA' : A.transpose * A = 1 := hA
  have hsum : ∑ k : Fin n, (A k j)^2 = 1 := by
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j j) hA'
    simpa [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using he
  have hsq : (A i j)^2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun k : Fin n => (A k j)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  change -1 ≤ A i j ∧ A i j ≤ 1
  constructor <;> nlinarith

-- TOP-E-15.8: quantitative contraction argument on the closed ball.
-- The derivative bound is expressed with DF-I instead of I-DF
-- (equal norms); the normalized derivative at 0 is not needed once
-- the uniform estimate on the ball is available.
theorem e15_8 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : E → E) (h0 : F 0 = 0)
    (r : ℝ) (hr : 0 < r) (q : ℝ≥0) (hq : q < 1)
    (hd : ∀ x ∈ Metric.closedBall (0 : E) r, DifferentiableAt ℝ F x)
    (hb : ∀ x ∈ Metric.closedBall (0 : E) r,
      ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ E‖ ≤ (q : ℝ))
    (y : E) (hy : ‖y‖ < (1 - (q : ℝ)) * r) :
    ∃! x : E, x ∈ Metric.closedBall (0 : E) r ∧ F x = y := by
  let B := Metric.closedBall (0 : E) r
  have hzero : (0 : E) ∈ B := Metric.mem_closedBall_self hr.le
  have hqR : (q : ℝ) < 1 := by exact_mod_cast hq
  have hq0 : 0 ≤ (q : ℝ) := q.coe_nonneg
  let G : E → E := fun x => x - F x
  have hG : ∀ x ∈ B, ∀ z ∈ B, ‖G x - G z‖ ≤ (q : ℝ) * ‖x - z‖ := by
    intro x hx z hz
    have hh := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le'
      (φ := ContinuousLinearMap.id ℝ E) hd hb hz hx
    have he : G x - G z = -(F x - F z - (ContinuousLinearMap.id ℝ E) (x-z)) := by
      dsimp [G]
      abel
    rw [he,norm_neg]
    exact hh
  have hmap : ∀ x ∈ B, G x + y ∈ B := by
    intro x hx
    have hx' : ‖x‖ ≤ r := by simpa [B,Metric.mem_closedBall,dist_eq_norm] using hx
    have hg0 : G 0 = 0 := by simp [G,h0]
    have hxG : ‖G x‖ ≤ (q : ℝ) * ‖x‖ := by
      simpa only [hg0,sub_zero] using hG x hx 0 hzero
    have hn : ‖G x + y‖ ≤ r := by
      calc
        ‖G x + y‖ ≤ ‖G x‖ + ‖y‖ := norm_add_le _ _
        _ ≤ (q : ℝ)*r + (1-(q : ℝ))*r :=
          add_le_add (hxG.trans (mul_le_mul_of_nonneg_left hx' hq0)) hy.le
        _ = r := by ring
    simpa [B,Metric.mem_closedBall,dist_eq_norm] using hn
  let T : B → B := fun x => ⟨G x + y,hmap x x.property⟩
  letI : Nonempty B := ⟨⟨0,hzero⟩⟩
  letI : CompleteSpace B := IsComplete.completeSpace_coe
    (Metric.isClosed_closedBall : IsClosed B).isComplete
  have hT : ContractingWith q T := by
    apply (d15_1 q T).mpr
    refine ⟨hq,?_⟩
    intro x z
    change dist (G x + y) (G z + y) ≤ (q : ℝ) * dist (x : E) (z : E)
    simpa [dist_eq_norm,add_sub_add_right_eq_sub] using hG x x.property z z.property
  obtain ⟨p,hp,hu,_,_⟩ := t15_2 q T hT
  have hfix : F (p : E) = y := by
    have he : (p : E) - F (p : E) + y = (p : E) := congrArg Subtype.val hp
    exact (sub_eq_zero.mp (show F (p : E) - y = 0 by
      calc
        F (p : E) - y = (p : E) - ((p : E) - F (p : E) + y) := by abel
        _ = 0 := by rw [he,sub_self]))
  refine ⟨(p : E),⟨p.property,hfix⟩,?_⟩
  intro z hz
  have htz : T (⟨z,hz.1⟩ : B) = ⟨z,hz.1⟩ := by
    apply Subtype.ext
    change z - F z + y = z
    rw [hz.2,sub_add_cancel]
  exact congrArg Subtype.val (hu _ htz)

end FinalFourExamples

section BoundedSineCurve
open Real
-- TOP-E-14.10: the manuscript's bounded curve, not the larger graph on Ioi 0.
-- Proof strategy: oscillating sequence and last zero of the horizontal
-- coordinate, as in the manuscript. Related upstream formalization:
-- Daniele Bolla and David Loeffler, Counterexamples/TopologistsSineCurve.lean
-- (Apache-2.0); no dependency on the Counterexamples package is required.
def sineGraph : Set (ℝ × ℝ) := (fun x : ℝ => (x,Real.sin x⁻¹)) '' Ioc 0 1
def sineVertical : Set (ℝ × ℝ) := (fun y : ℝ => ((0 : ℝ),y)) '' Icc (-1) 1
def boundedSineCurve : Set (ℝ × ℝ) := sineGraph ∪ sineVertical

def oscillationSeq (y : ℝ) (n : ℕ) : ℝ :=
  1 / (Real.arcsin y + ((n : ℝ)+1)*(2*Real.pi))

theorem oscillationSeq_pos (y : ℝ) (n : ℕ) : 0 < oscillationSeq y n := by
  rw [oscillationSeq,one_div_pos]
  nlinarith [Real.pi_pos,Real.neg_pi_div_two_le_arcsin y,show 0 ≤ (n : ℝ) by positivity]

theorem oscillationSeq_sin {y : ℝ} (hy : y ∈ Icc (-1) 1) (n : ℕ) :
    Real.sin (oscillationSeq y n)⁻¹ = y := by
  simpa [oscillationSeq, -Nat.cast_add, ← Nat.cast_succ] using Real.sin_arcsin' hy

theorem oscillationSeq_limit (y : ℝ) : Tendsto (oscillationSeq y) atTop (𝓝 0) := by
  refine Tendsto.comp (g := fun k : ℝ => 1 / (Real.arcsin y + (k+1)*(2*Real.pi))) ?_
    tendsto_natCast_atTop_atTop
  simp only [one_div]
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop_add_const_left
  exact (tendsto_atTop_add_const_right _ _ tendsto_id).atTop_mul_const (by positivity)

theorem smallOscillation {y a : ℝ} (hy : y ∈ Icc (-1) 1) (ha : 0 < a) :
    ∃ x ∈ Ioc 0 a, Real.sin x⁻¹ = y := by
  obtain ⟨N,hN⟩ := (Metric.tendsto_nhds.mp (oscillationSeq_limit y) (a/2) (by positivity)).exists
  have hp := oscillationSeq_pos y N
  rw [Real.dist_eq,sub_zero,abs_of_pos hp] at hN
  exact ⟨oscillationSeq y N,⟨hp,by linarith⟩,oscillationSeq_sin hy N⟩

theorem e14_10a : IsPreconnected boundedSineCurve := by
  have hG : IsPreconnected sineGraph := by
    apply isPreconnected_Ioc.image
    exact continuousOn_id.prodMk (by fun_prop (discharger := grind))
  apply hG.subset_closure Set.subset_union_left
  intro p hp
  rcases hp with hp | hp
  · exact subset_closure hp
  · obtain ⟨y,hy,rfl⟩ := hp
    apply mem_closure_iff_seq_limit.mpr
    -- Choose oscillations of size at most 1/(n+1).
    have hsmall (n : ℕ) : ∃ x ∈ Ioc 0 (1 / ((n : ℝ)+1)), Real.sin x⁻¹ = y :=
      smallOscillation hy (by positivity)
    choose x hx hsin using hsmall
    refine ⟨fun n => (x n,y),?_,?_⟩
    · intro n
      refine ⟨x n,⟨(hx n).1,?_⟩,by simp [hsin n]⟩
      exact (hx n).2.trans (by
        apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
        linarith [show 0 ≤ (n : ℝ) by positivity])
    · apply Tendsto.prodMk_nhds
      · apply squeeze_zero (fun n => (hx n).1.le) (fun n => (hx n).2)
        have hh : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
          tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hh
      · exact tendsto_const_nhds

theorem sineGraph_of_positive {p : ℝ × ℝ} (hp : p ∈ boundedSineCurve)
    (hx : 0 < p.1) : p.2 = Real.sin p.1⁻¹ := by
  rcases hp with ⟨x,_,rfl⟩ | ⟨y,_,rfl⟩
  · rfl
  · exact (lt_irrefl 0 hx).elim

theorem e14_10b : ¬ IsPathConnected boundedSineCurve := by
  intro hc
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ boundedSineCurve :=
    Or.inr ⟨0,by norm_num,rfl⟩
  have h1 : ((1 : ℝ), Real.sin 1⁻¹) ∈ boundedSineCurve :=
    Or.inl ⟨1,by norm_num,rfl⟩
  have hj := hc.joinedIn _ h0 _ h1
  let p := hj.somePath
  have hmem (t : unitInterval) : p t ∈ boundedSineCurve := hj.somePath_mem t
  have hu : Continuous (fun t => (p t).1) := continuous_fst.comp p.continuous
  have hv : Continuous (fun t => (p t).2) := continuous_snd.comp p.continuous
  let t0 : unitInterval := sSup {t | (p t).1 = 0}
  have hz : (p t0).1 = 0 :=
    (isClosed_singleton.preimage hu).sSup_mem ⟨0,by simp [p]⟩
  have ht0 : t0 < 1 := by
    apply lt_of_le_of_ne (unitInterval.le_one t0)
    intro he
    have he' : t0 = (1 : unitInterval) := Subtype.ext he
    rw [he',Path.target p] at hz
    norm_num at hz
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hv.continuousAt (x := t0)) 1 (by norm_num)
  let t1 : unitInterval := ⟨min ((t0 : ℝ)+δ/2) 1,
    le_min (by linarith [t0.property.1]) zero_le_one,min_le_right _ _⟩
  have ht01 : t0 < t1 := by
    change (t0 : ℝ) < min ((t0 : ℝ)+δ/2) 1
    exact lt_min (by linarith) ht0
  have hu1 : 0 < (p t1).1 := by
    rcases hmem t1 with ⟨x,hx,he⟩ | ⟨y,hy,he⟩
    · simpa [← he] using hx.1
    · have hz1 : (p t1).1 = 0 := by rw [← he]
      exact (not_le_of_gt ht01 (le_sSup hz1)).elim
  have hIV : Icc 0 (p t1).1 ⊆ (fun t => (p t).1) '' Icc t0 t1 := by
    have h := intermediate_value_Icc ht01.le hu.continuousOn
    simpa [hz] using h
  have hnear (y : ℝ) (hy : y ∈ Icc (-1) 1) :
      ∃ t : unitInterval, |(p t).2 - (p t0).2| < 1 ∧ (p t).2 = y := by
    obtain ⟨x,hx,hs⟩ := smallOscillation hy hu1
    obtain ⟨t,ht,he⟩ := hIV ⟨hx.1.le,hx.2⟩
    have hdt : dist t t0 < δ := by
      change dist (t : ℝ) (t0 : ℝ) < δ
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (t0 : ℝ) ≤ (t : ℝ) from ht.1))]
      have hle : (t : ℝ) ≤ min ((t0 : ℝ)+δ/2) 1 := ht.2
      linarith [min_le_left ((t0 : ℝ)+δ/2) (1 : ℝ)]
    change (p t).1 = x at he
    refine ⟨t,?_,?_⟩
    · simpa [Real.dist_eq] using hd hdt
    · have hp : 0 < (p t).1 := by rw [he]; exact hx.1
      rw [sineGraph_of_positive (hmem t) hp,he,hs]
  obtain ⟨t,hpos,hepos⟩ := hnear 1 (by norm_num)
  obtain ⟨s,hneg,heneg⟩ := hnear (-1) (by norm_num)
  rw [hepos] at hpos
  rw [heneg] at hneg
  have hA := abs_lt.mp hpos
  have hB := abs_lt.mp hneg
  linarith

end BoundedSineCurve

#print axioms e11_8
#print axioms e13_8
#print axioms e15_8
#print axioms sineGraph
#print axioms sineVertical
#print axioms boundedSineCurve
#print axioms oscillationSeq
#print axioms oscillationSeq_pos
#print axioms oscillationSeq_sin
#print axioms oscillationSeq_limit
#print axioms smallOscillation
#print axioms e14_10a
#print axioms sineGraph_of_positive
#print axioms e14_10b
section FinalCoreAudit
variable {X : Type u} [TopologicalSpace X]

-- TOP-D-2.1: explicit topology axioms and complement definition.
theorem d2_1a : IsOpen (∅ : Set X) ∧ IsOpen (univ : Set X) :=
  ⟨isOpen_empty,isOpen_univ⟩
theorem d2_1b (S : Set (Set X)) (h : ∀ U ∈ S, IsOpen U) :
    IsOpen (⋃₀ S) := isOpen_sUnion h
theorem d2_1c (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    IsOpen (U ∩ V) := hU.inter hV
theorem d2_1d (A : Set X) : IsClosed A ↔ IsOpen Aᶜ :=
  isOpen_compl_iff.symm

-- TOP-P-4.2: basis elements actually satisfy both local-basis clauses.
theorem p4_2c (B : Set (Set X)) (hB : IsTopologicalBasis B) (x : X) :
    d4_1LocalBasis x {U ∈ B | x ∈ U} := by
  constructor
  · intro U hU
    exact ⟨hB.isOpen hU.1,hU.2⟩
  · intro V hV
    obtain ⟨U,hU,hx,hsub⟩ := hB.mem_nhds_iff.mp hV
    exact ⟨U,⟨hU,hx⟩,hsub⟩

-- TOP-D-9.3: a countable local basis of open neighborhoods at each point.
theorem d9_3e [FirstCountableTopology X] (x : X) :
    ∃ B : Set (Set X), B.Countable ∧ d4_1LocalBasis x B := by
  classical
  letI : (𝓝 x).IsCountablyGenerated := FirstCountableTopology.nhds_generated_countable x
  obtain ⟨s,hs⟩ := Filter.exists_antitone_basis (𝓝 x)
  have hn (n : ℕ) : s n ∈ 𝓝 x := hs.toHasBasis.mem_of_mem (by trivial)
  have hw (n : ℕ) : ∃ U : Set X, U ⊆ s n ∧ IsOpen U ∧ x ∈ U :=
    mem_nhds_iff.mp (hn n)
  choose U hsub hopen hmem using hw
  refine ⟨Set.range U,Set.countable_range U,?_⟩
  constructor
  · rintro V ⟨n,rfl⟩
    exact ⟨hopen n,hmem n⟩
  · intro V hV
    obtain ⟨n,_,hsV⟩ := hs.toHasBasis.mem_iff.mp hV
    exact ⟨U n,⟨n,rfl⟩,(hsub n).trans hsV⟩

-- TOP-D-10.1: the original open-set separation definitions.
theorem d10_1a : T0Space X ↔
    Pairwise (fun x y : X => ∃ U : Set X, IsOpen U ∧ Xor (x ∈ U) (y ∈ U)) :=
  t0Space_iff_exists_isOpen_xor_mem X
theorem d10_1b : T1Space X ↔
    Pairwise (fun x y : X => ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ y ∉ U) :=
  t1Space_iff_exists_open
theorem d10_1c : T2Space X ↔
    ∀ x y : X, x ≠ y → ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  constructor
  · intro h x y hxy
    letI := h
    exact t2_separation hxy
  · intro h
    exact ⟨fun {x y} hxy => h x y hxy⟩

-- TOP-P-10.5: include the T1 convention explicitly.
theorem p10_5d [T1Space X] : d10_4Regular (X := X) ↔
    ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U := by
  exact (and_iff_right (inferInstance : T1Space X)).trans p10_5a
theorem p10_5e [T1Space X] : d10_4Normal (X := X) ↔
    ∀ (F U : Set X), IsClosed F → IsOpen U → F ⊆ U →
      ∃ V : Set X, IsOpen V ∧ F ⊆ V ∧ closure V ⊆ U := by
  constructor
  · intro h F U hF hU hFU
    letI := h.2
    exact p10_5b F U hF hU hFU
  · intro h
    exact ⟨inferInstance,p10_5c h⟩

-- TOP-P-10.7: the complete T1-inclusive conclusions.
theorem p10_7j (h : d10_4Regular (X := X)) (A : Set X) :
    d10_4Regular (X := A) := by
  letI := h.1
  letI := h.2
  exact ⟨inferInstance,inferInstance⟩
theorem p10_7k (h : d10_4Normal (X := X)) (A : Set X) (hA : IsClosed A) :
    d10_4Normal (X := A) := by
  letI := h.1
  letI := h.2
  exact ⟨inferInstance,p10_7i A hA⟩

-- TOP-P-14.8: maximality and the actual covering property.
theorem p14_8f (x : X) (A : Set X) (hA : IsPreconnected A)
    (h : connectedComponent x ⊆ A) : A = connectedComponent x :=
  Subset.antisymm (hA.subset_connectedComponent (h mem_connectedComponent)) h
theorem p14_8g : (⋃ x : X, connectedComponent x) = univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact Set.mem_iUnion.mpr ⟨x,mem_connectedComponent⟩
end FinalCoreAudit

section FinalProductAudit
variable {J : Type w} {X : J → Type u} [∀ j, TopologicalSpace (X j)]
-- TOP-D-7.1: the product topology is generated by inverse images of opens.
theorem d7_1 :
    (inferInstance : TopologicalSpace (∀ j, X j)) =
    generateFrom {U : Set (∀ j, X j) | ∃ (j : J) (V : Set (X j)),
      IsOpen V ∧ U = (fun x => x j) ⁻¹' V} := by
  let S : Set (Set (∀ j, X j)) := {U | ∃ (j : J) (V : Set (X j)),
    IsOpen V ∧ U = (fun x => x j) ⁻¹' V}
  apply le_antisymm
  · apply le_generateFrom
    rintro U ⟨j,V,hV,rfl⟩
    exact hV.preimage (continuous_apply j)
  · apply t7_3b (J := J) (X := X)
    intro j
    apply continuous_def.mpr
    intro V hV
    exact GenerateOpen.basic _ ⟨j,V,hV,rfl⟩

-- TOP-P-10.7: arbitrary product of manuscript-regular spaces.
theorem p10_7l (h : ∀ j, d10_4Regular (X := X j)) :
    d10_4Regular (X := ∀ j, X j) := by
  letI : ∀ j, T1Space (X j) := fun j => (h j).1
  letI : ∀ j, RegularSpace (X j) := fun j => (h j).2
  exact ⟨inferInstance,inferInstance⟩
end FinalProductAudit

section FinalMetricAudit
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
-- TOP-D-1.4: exact open ball membership.
theorem d1_4Ball (x y : X) (r : ℝ) :
    y ∈ Metric.ball x r ↔ dist x y < r := by
  rw [Metric.mem_ball,dist_comm]

-- TOP-T-13.6: explicit epsilon-delta conclusion.
theorem t13_6b [CompactSpace X] (f : X → Y) (hf : Continuous f) :
    ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → dist (f x) (f y) < ε :=
  Metric.uniformContinuous_iff.mp (t13_6 f hf)
end FinalMetricAudit

#print axioms d2_1a
#print axioms d2_1b
#print axioms d2_1c
#print axioms d2_1d
#print axioms p4_2c
#print axioms d9_3e
#print axioms d10_1a
#print axioms d10_1b
#print axioms d10_1c
#print axioms p10_5d
#print axioms p10_5e
#print axioms p10_7j
#print axioms p10_7k
#print axioms p14_8f
#print axioms p14_8g
#print axioms d7_1
#print axioms p10_7l
#print axioms d1_4Ball
#print axioms t13_6b
end
end Tokuron.TOP
