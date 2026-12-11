import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma

namespace Tokuron.RING.Expansion

-- Partial correspondence with the pinned Mathlib; execution pending.
theorem formal_product {R : Type*} [CommRing R] (f g : Polynomial R) :
    Polynomial.derivative (f * g) =
      Polynomial.derivative f * g + f * Polynomial.derivative g :=
  Polynomial.derivative_mul

theorem formal_chain {R : Type*} [CommRing R] (f g : Polynomial R) :
    Polynomial.derivative (f.comp g) =
      Polynomial.derivative g * (Polynomial.derivative f).comp g :=
  Polynomial.derivative_comp f g

theorem multivar_eval_generator {R S I : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : I → S) (i : I) :
    MvPolynomial.eval₂Hom φ x (MvPolynomial.X i) = x i :=
  MvPolynomial.eval₂Hom_X' φ x i

theorem finite_units_cyclic {R : Type*} [CommRing R] [IsDomain R]
    (G : Subgroup Rˣ) [Finite G] : IsCyclic G :=
  inferInstance

end Tokuron.RING.Expansion
#print axioms Tokuron.RING.Expansion.formal_product
#print axioms Tokuron.RING.Expansion.formal_chain
#print axioms Tokuron.RING.Expansion.multivar_eval_generator
#print axioms Tokuron.RING.Expansion.finite_units_cyclic
