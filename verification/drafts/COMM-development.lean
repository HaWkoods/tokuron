import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

open scoped TensorProduct
namespace Tokuron.COMM
-- Preliminary statements, not a complete lecture verification.
theorem scalar_integral (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (r : R) : IsIntegral R (algebraMap R A r) :=
  isIntegral_algebraMap
theorem local_denominator_unit (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] (T : Submonoid R) [IsLocalization T S] (t : T) :
    IsUnit (algebraMap R S t) :=
  IsLocalization.map_units S t
theorem artinian_radical_nilpotent (R : Type*) [CommRing R] [IsArtinianRing R] :
    IsNilpotent (nilradical R) :=
  IsArtinianRing.isNilpotent_nilradical R
#print axioms scalar_integral
#print axioms local_denominator_unit
#print axioms artinian_radical_nilpotent
end Tokuron.COMM
