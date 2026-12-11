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

theorem tietze [NormalSpace X] {A : Set X} (hA : IsClosed A)
    (f : C(A, ℝ)) : ∃ g : C(X, ℝ), g.restrict A = f :=
  f.exists_restrict_eq hA

theorem paracompact_sigma [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X]
    [T2Space X] : ParacompactSpace X := inferInstance

theorem paracompact_normal [T2Space X] [ParacompactSpace X] :
    NormalSpace X := inferInstance

theorem partition_unity [T2Space X] [ParacompactSpace X] {ι : Type*}
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hU : (⋃ i, U i) = univ) :
    ∃ p : PartitionOfUnity ι X univ, p.IsSubordinate U :=
  PartitionOfUnity.exists_isSubordinate isClosed_univ U ho (by rw [hU])

end Tokuron.TOP.Expansion
#print axioms Tokuron.TOP.Expansion.locallyFinite_closure
#print axioms Tokuron.TOP.Expansion.locallyFinite_closed_union
#print axioms Tokuron.TOP.Expansion.urysohn
#print axioms Tokuron.TOP.Expansion.sigmaCompact_secondCountable
#print axioms Tokuron.TOP.Expansion.compact_bump

#print axioms Tokuron.TOP.Expansion.tietze
#print axioms Tokuron.TOP.Expansion.paracompact_sigma
#print axioms Tokuron.TOP.Expansion.paracompact_normal
#print axioms Tokuron.TOP.Expansion.partition_unity
