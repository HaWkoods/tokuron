import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Completion

open Set Topology Filter

namespace Tokuron.TOP.Expansion

variable {X : Type*} [TopologicalSpace X]

theorem locallyFinite_closure {ι : Type*} {A : ι → Set X}
    (h : LocallyFinite A) :
    closure (⋃ i, A i) = ⋃ i, closure (A i) :=
  h.closure_iUnion

theorem locallyFinite_closed_union {ι : Type*} {A : ι → Set X}
    (h : LocallyFinite A) (hc : ∀ i, IsClosed (A i)) :
    IsClosed (⋃ i, A i) :=
  h.isClosed_iUnion hc

theorem urysohn [NormalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    ∃ f : C(X, ℝ), EqOn f 0 A ∧ EqOn f 1 B ∧
      ∀ x, f x ∈ Icc (0 : ℝ) 1 :=
  exists_continuous_zero_one_of_isClosed hA hB hd

theorem sigmaCompact_secondCountable [LocallyCompactSpace X]
    [SecondCountableTopology X] : SigmaCompactSpace X := inferInstance

theorem compact_bump [T2Space X] [LocallyCompactSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ f : C(X, ℝ), EqOn f 1 K ∧ IsCompact (tsupport f) ∧
      tsupport f ⊆ U ∧ ∀ x, f x ∈ Icc 0 1 :=
  exists_continuousMap_one_of_isCompact_subset_isOpen hK hU h

end Tokuron.TOP.Expansion
#print axioms Tokuron.TOP.Expansion.locallyFinite_closure
#print axioms Tokuron.TOP.Expansion.locallyFinite_closed_union
#print axioms Tokuron.TOP.Expansion.urysohn
#print axioms Tokuron.TOP.Expansion.sigmaCompact_secondCountable
#print axioms Tokuron.TOP.Expansion.compact_bump
