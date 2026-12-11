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

end Tokuron.TOP.SupportRevision
#print axioms Tokuron.TOP.SupportRevision.support_def
#print axioms Tokuron.TOP.SupportRevision.support_closed
#print axioms Tokuron.TOP.SupportRevision.support_complement
#print axioms Tokuron.TOP.SupportRevision.compact_support_def
