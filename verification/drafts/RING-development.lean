import Mathlib

open Module

namespace Tokuron.RING

-- Preliminary development, not a submission.
-- Lean v4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

theorem quotient_zero_iff_dvd {R : Type*} [CommRing R] (x y : R) :
    Ideal.Quotient.mk (Ideal.span ({x} : Set R)) y = 0 ↔ x ∣ y :=
  Ideal.Quotient.eq_zero_iff_dvd x y

theorem quotient_domain_iff_prime {R : Type*} [CommRing R] (I : Ideal R) :
    IsDomain (R ⧸ I) ↔ I.IsPrime :=
  Ideal.Quotient.isDomain_iff_prime I

theorem quotient_field_iff_maximal {R : Type*} [CommRing R] (I : Ideal R) :
    IsField (R ⧸ I) ↔ I.IsMaximal :=
  (Ideal.maximal_ideal_iff_isField_quotient I).symm

noncomputable def first_iso {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : R ⧸ RingHom.ker f ≃+* f.range :=
  f.quotientKerEquivRange

noncomputable def first_iso_surj {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) : R ⧸ RingHom.ker f ≃+* S :=
  f.quotientKerEquivOfSurjective hf

noncomputable def crt_two {R : Type*} [CommRing R] (I J : Ideal R)
    (h : IsCoprime I J) : R ⧸ (I ⊓ J) ≃+* (R ⧸ I) × (R ⧸ J) :=
  Ideal.quotientInfEquivQuotientProd I J h

noncomputable def crt_mul {R : Type*} [CommRing R] (I J : Ideal R)
    (h : IsCoprime I J) : R ⧸ (I * J) ≃+* (R ⧸ I) × (R ⧸ J) :=
  Ideal.quotientMulEquivQuotientProd I J h

theorem euclidean_pid (R : Type*) [EuclideanDomain R] : IsPrincipalIdealRing R :=
  inferInstance

theorem pid_ufd (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    UniqueFactorizationMonoid R :=
  inferInstance

theorem pid_submodule_free_basis {R M ι : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Finite ι]
    (b : Basis ι R M) (N : Submodule R M) :
    ∃ n : ℕ, Nonempty (Basis (Fin n) R N) :=
  N.nonempty_basis_of_pid b

theorem pid_torsion_free_free {R M : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [IsTorsionFree R M] : Module.Free R M :=
  inferInstance

-- This gives diagonalization only, not the ordered invariant factor theorem.
noncomputable def pid_diagonal_basis {R M ι : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Finite ι]
    (b : Basis ι R M) (N : Submodule R M) :
    Σ n : ℕ, Basis.SmithNormalForm N ι n :=
  N.smithNormalForm b

#print axioms quotient_zero_iff_dvd
#print axioms quotient_domain_iff_prime
#print axioms quotient_field_iff_maximal
#print axioms first_iso
#print axioms first_iso_surj
#print axioms crt_two
#print axioms crt_mul
#print axioms euclidean_pid
#print axioms pid_ufd
#print axioms pid_submodule_free_basis
#print axioms pid_torsion_free_free
#print axioms pid_diagonal_basis
end Tokuron.RING
