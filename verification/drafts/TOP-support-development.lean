import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.ContinuousMap.CompactlySupported

open Function Set Filter Topology

namespace Tokuron.TOP.SupportRevision

variable {X K : Type*} [TopologicalSpace X] [Zero K]

theorem support_def (f : X → K) :
    tsupport f = closure {x | f x ≠ 0} := rfl

theorem support_closed (f : X → K) : IsClosed (tsupport f) :=
  isClosed_tsupport f

theorem support_complement (f : X → K) (x : X) :
    x ∉ tsupport f ↔ f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq

theorem compact_support_def (f : X → K) :
    HasCompactSupport f ↔ IsCompact (tsupport f) := Iff.rfl


theorem compact_support_criterion [T2Space X] (f : X → K) :
    HasCompactSupport f ↔ ∃ C : Set X, IsCompact C ∧ ∀ x, x ∉ C → f x = 0 :=
  exists_compact_iff_hasCompactSupport.symm

theorem support_minimal (f : X → K) (C : Set X)
    (hC : IsClosed C) (h : ∀ x, x ∉ C → f x = 0) :
    tsupport f ⊆ C := by
  apply closure_minimal
  · intro x hx
    by_contra hnot
    exact hx (h x hnot)
  · exact hC

end Tokuron.TOP.SupportRevision
#print axioms Tokuron.TOP.SupportRevision.support_def
#print axioms Tokuron.TOP.SupportRevision.support_closed
#print axioms Tokuron.TOP.SupportRevision.support_complement
#print axioms Tokuron.TOP.SupportRevision.compact_support_def

#print axioms Tokuron.TOP.SupportRevision.compact_support_criterion
#print axioms Tokuron.TOP.SupportRevision.support_minimal
