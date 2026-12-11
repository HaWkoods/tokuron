import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct

namespace Tokuron.GRP.Expansion

-- Partial correspondence with the pinned Mathlib; execution pending.
theorem order_dvd_exp {G : Type*} [Group G] (g : G) :
    orderOf g ∣ Monoid.exponent G :=
  Monoid.order_dvd_exponent g

theorem realize_exp {G : Type*} [CommGroup G] (h : Monoid.ExponentExists G) :
    ∃ g : G, orderOf g = Monoid.exponent G :=
  Monoid.exists_orderOf_eq_exponent h

theorem generator_injective {S : Type*} :
    Function.Injective (FreeGroup.of : S → FreeGroup S) :=
  FreeGroup.of_injective

def free_universal {S G : Type*} [Group G] :
    (S → G) ≃ (FreeGroup S →* G) :=
  FreeGroup.lift

end Tokuron.GRP.Expansion
#print axioms Tokuron.GRP.Expansion.order_dvd_exp
#print axioms Tokuron.GRP.Expansion.realize_exp
#print axioms Tokuron.GRP.Expansion.generator_injective
#print axioms Tokuron.GRP.Expansion.free_universal
