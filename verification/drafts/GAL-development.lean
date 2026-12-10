import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Minpoly.Basic

/- 開発診断用・未実行。固定 Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。 -/
open Polynomial
namespace GALDevelopment
variable (F E : Type*) [Field F] [Field E] [Algebra F E]
theorem degree_one_criterion (x : E) :
    (minpoly F x).natDegree = 1 ↔ x ∈ (algebraMap F E).range :=
  minpoly.natDegree_eq_one_iff F x
theorem minpoly_irreducible (x : E) (h : IsIntegral F x) :
    Irreducible (minpoly F x) := minpoly.irreducible h
theorem automorphism_count [FiniteDimensional F E] [IsGalois F E] :
    Nat.card (E ≃ₐ[F] E) = Module.finrank F E :=
  IsGalois.card_aut_eq_finrank F E
#print axioms degree_one_criterion
#print axioms minpoly_irreducible
#print axioms automorphism_count
end GALDevelopment
