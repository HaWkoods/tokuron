import Mathlib

open Module Polynomial
open scoped BigOperators InnerProductSpace

namespace Tokuron.LIN2

-- LIN2-001. Statements based on lectures/LIN2/main.tex.
-- Library results are not a verification of the printed proofs.
-- Mathlib's inner product is linear in the second slot; the lecture
-- uses the reversed convention.

section QuotientDual
variable {K V W Z : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup Z] [Module K Z]

theorem quotient_dimension (U : Submodule K V) :
    Module.finrank K (V ⧸ U) = Module.finrank K V - Module.finrank K U := by
  have h := U.finrank_quotient_add_finrank
  omega

theorem quotient_kernel (U : Submodule K V) :
    LinearMap.ker U.mkQ = U := U.ker_mkQ

theorem quotient_surjective (U : Submodule K V) :
    Function.Surjective U.mkQ := U.mkQ_surjective

theorem quotient_universal (U : Submodule K V) (T : V →ₗ[K] W) :
    U ≤ LinearMap.ker T ↔ ∃! S : V ⧸ U →ₗ[K] W, S.comp U.mkQ = T := by
  constructor
  · intro h
    refine ⟨U.liftQ T h, U.liftQ_mkQ T h, ?_⟩
    intro S hS
    ext y
    obtain ⟨x,rfl⟩ := U.mkQ_surjective y
    exact LinearMap.congr_fun hS x
  · rintro ⟨S,hS,_⟩ x hx
    rw [LinearMap.mem_ker, ← hS, LinearMap.comp_apply]
    have h : U.mkQ x = 0 := by
      rw [← LinearMap.mem_ker,U.ker_mkQ]
      exact hx
    rw [h,map_zero]

theorem first_isomorphism (T : V →ₗ[K] W) :
    Nonempty ((V ⧸ LinearMap.ker T) ≃ₗ[K] LinearMap.range T) :=
  ⟨T.quotKerEquivRange⟩

theorem dual_dimension : Module.finrank K (Module.Dual K V) = Module.finrank K V :=
  Module.dual_finrank_eq

theorem dual_identity : (LinearMap.id : V →ₗ[K] V).dualMap = LinearMap.id :=
  LinearMap.dualMap_id

theorem dual_composition (T : V →ₗ[K] W) (S : W →ₗ[K] Z) :
    (S.comp T).dualMap = T.dualMap.comp S.dualMap := rfl

theorem dual_linearity (T R : V →ₗ[K] W) (a b : K) :
    (a • T + b • R).dualMap = a • T.dualMap + b • R.dualMap := by
  ext f x
  simp

theorem annihilator_dimension (U : Submodule K V) :
    Module.finrank K U.dualAnnihilator = Module.finrank K V - Module.finrank K U := by
  have h := U.finrank_add_finrank_dualAnnihilator_eq
  omega

theorem double_annihilator (U : Submodule K V) :
    U.dualAnnihilator.dualCoannihilator = U :=
  Submodule.dualAnnihilator_dualCoannihilator_eq

theorem quotient_dual (U : Submodule K V) :
    Nonempty (Module.Dual K (V ⧸ U) ≃ₗ[K] U.dualAnnihilator) := by
  exact ⟨(Basis.ofVectorSpace K (V ⧸ U)).toDualEquiv.symm.trans U.quotEquivAnnihilator⟩

theorem dual_kernel (T : V →ₗ[K] W) :
    LinearMap.ker T.dualMap = (LinearMap.range T).dualAnnihilator :=
  LinearMap.ker_dualMap_eq_dualAnnihilator_range

theorem dual_range (T : V →ₗ[K] W) :
    LinearMap.range T.dualMap = (LinearMap.ker T).dualAnnihilator :=
  LinearMap.range_dualMap_eq_dualAnnihilator_ker T

theorem dual_rank (T : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range T.dualMap) = Module.finrank K (LinearMap.range T) :=
  LinearMap.finrank_range_dualMap_eq_finrank_range T

theorem bidual_equivalence :
    Nonempty (V ≃ₗ[K] Module.Dual K (Module.Dual K V)) :=
  ⟨Module.evalEquiv K V⟩

theorem bidual_naturality (T : V →ₗ[K] W) (v : V) (f : Module.Dual K W) :
    (Module.Dual.eval K W (T v)) f =
      (T.dualMap.dualMap (Module.Dual.eval K V v)) f := rfl

end QuotientDual

section Polynomials
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem polynomial_degree_mul (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    (p*q).natDegree = p.natDegree + q.natDegree :=
  Polynomial.natDegree_mul hp hq

theorem polynomial_factor (p : K[X]) (a : K) :
    p.eval a = 0 ↔ X - C a ∣ p := by
  exact Polynomial.dvd_iff_isRoot.symm

theorem polynomial_evaluation (T : Module.End K V) (p q : K[X]) :
    aeval T (p+q) = aeval T p + aeval T q ∧
    aeval T (p*q) = aeval T p * aeval T q ∧
    aeval T (1 : K[X]) = 1 :=
  ⟨map_add _ _ _,map_mul _ _ _,map_one _⟩

theorem polynomial_evaluation_commutes (T : Module.End K V) (p q : K[X]) :
    aeval T p * aeval T q = aeval T q * aeval T p := by
  rw [← map_mul,← map_mul,mul_comm p q]

theorem polynomial_kernel_invariant (T : Module.End K V) (p : K[X])
    (v : V) (h : aeval T p v = 0) : aeval T p (T v) = 0 := by
  have hc := polynomial_evaluation_commutes T p X
  rw [aeval_X] at hc
  have he := LinearMap.congr_fun hc v
  change aeval T p (T v) = T (aeval T p v) at he
  rw [he,h,map_zero]

theorem minpoly_annihilates (T : Module.End K V) :
    aeval T (minpoly K T) = 0 := minpoly.aeval K T

theorem minpoly_divisibility (T : Module.End K V) (p : K[X]) :
    aeval T p = 0 ↔ minpoly K T ∣ p := by
  constructor
  · exact minpoly.dvd K T
  · rintro ⟨q,rfl⟩
    rw [map_mul,minpoly.aeval,zero_mul]

theorem characteristic_polynomial (T : Module.End K V) :
    T.charpoly.Monic ∧ T.charpoly.natDegree = Module.finrank K V :=
  ⟨T.charpoly_monic,T.charpoly_natDegree⟩

theorem characteristic_basis_independence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Module.End K V) (b : Basis ι K V) :
    (LinearMap.toMatrix b b T).charpoly = T.charpoly :=
  T.charpoly_toMatrix b

theorem eigenvector_polynomial (T : Module.End K V) (p : K[X]) (a : K) (v : V)
    (h : T v = a • v) : aeval T p v = p.eval a • v :=
  Module.End.aeval_apply_of_mem_apply_eq_smul h

theorem eigenspaces_independent (T : Module.End K V) :
    iSupIndep T.eigenspace := T.eigenspaces_iSupIndep

theorem cayley_hamilton (T : Module.End K V) :
    aeval T T.charpoly = 0 := T.aeval_self_charpoly

theorem minimal_divides_characteristic (T : Module.End K V) :
    minpoly K T ∣ T.charpoly := T.minpoly_dvd_charpoly

theorem generalized_eigenspace_stabilizes (T : Module.End K V) (a : K) :
    T.maxGenEigenspace a = T.genEigenspace a (Module.finrank K V) :=
  T.maxGenEigenspace_eq_genEigenspace_finrank a

theorem bezout_coprime (p q : K[X]) (h : IsCoprime p q) :
    ∃ a b : K[X], a*p+b*q=1 := h

-- Explicit algebraic reduction for the two-factor primary decomposition.
theorem coprime_kernel_decomposition (T : Module.End K V)
    (p q a b : K[X]) (hab : a*p+b*q=1) (v : V)
    (hv : aeval T (p*q) v = 0) :
    ∃ x y : V, aeval T p x = 0 ∧ aeval T q y = 0 ∧ v=x+y := by
  refine ⟨aeval T (b*q) v,aeval T (a*p) v,?_,?_,?_⟩
  · change (aeval T p * aeval T (b*q)) v = 0
    rw [← map_mul,show p*(b*q)=b*(p*q) by ring,map_mul]
    change aeval T b (aeval T (p*q) v) = 0
    rw [hv,map_zero]
  · change (aeval T q * aeval T (a*p)) v = 0
    rw [← map_mul,show q*(a*p)=a*(p*q) by ring,map_mul]
    change aeval T a (aeval T (p*q) v) = 0
    rw [hv,map_zero]
  · have he := congrArg (fun r : K[X] => aeval T r v) hab
    simpa [map_add,add_comm] using he.symm

theorem coprime_kernel_disjoint (T : Module.End K V)
    (p q a b : K[X]) (hab : a*p+b*q=1) (v : V)
    (hp : aeval T p v = 0) (hq : aeval T q v = 0) : v = 0 := by
  have he := congrArg (fun r : K[X] => aeval T r v) hab
  simp only [map_add,map_mul] at he
  change aeval T a (aeval T p v) + aeval T b (aeval T q v) = (1 : Module.End K V) v at he
  simpa [hp,hq] using he.symm

end Polynomials

theorem complex_polynomial_root (p : ℂ[X]) (h : 0 < p.degree) :
    ∃ z : ℂ, p.IsRoot z := Complex.exists_root h

section InnerProduct
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

theorem cauchy_schwarz (x y : E) :
    ‖@inner 𝕜 E _ y x‖ ≤ ‖x‖*‖y‖ := by
  rw [mul_comm]
  exact norm_inner_le_norm y x

theorem norm_homogeneous (a : 𝕜) (x : E) :
    ‖a • x‖ = ‖a‖*‖x‖ := norm_smul a x

theorem triangle (x y : E) : ‖x+y‖ ≤ ‖x‖+‖y‖ := norm_add_le x y

theorem orthogonal_decomposition (U : Submodule 𝕜 E) :
    IsCompl U Uᗮ := U.isCompl_orthogonal

theorem projection_residual (U : Submodule 𝕜 E) (x : E) :
    x-U.starProjection x ∈ Uᗮ := U.sub_starProjection_mem_orthogonal x

theorem projection_idempotent (U : Submodule 𝕜 E) (x : E) :
    U.starProjection (U.starProjection x) = U.starProjection x := by
  apply U.starProjection_eq_self_iff.mpr
  exact (U.orthogonalProjectionOnto x).property

theorem projection_contraction (U : Submodule 𝕜 E) (x : E) :
    ‖U.orthogonalProjectionOnto x‖ ≤ ‖x‖ :=
  U.norm_orthogonalProjectionOnto_apply_le x

theorem adjoint_relation (T : E →ₗ[𝕜] F) (x : E) (y : F) :
    @inner 𝕜 F _ (T x) y = @inner 𝕜 E _ x (T.adjoint y) := by
  exact (LinearMap.adjoint_inner_right T x y).symm

theorem adjoint_kernel_range (T : E →ₗ[𝕜] F) :
    T.adjoint.ker = T.rangeᗮ := T.orthogonal_range.symm

theorem adjoint_range_kernel (T : E →ₗ[𝕜] F) :
    T.adjoint.range = T.kerᗮ := T.orthogonal_ker.symm

theorem adjoint_square_kernel (T : E →ₗ[𝕜] F) :
    (T.adjoint.comp T).ker = T.ker := T.ker_adjoint_comp_self

theorem adjoint_rank (T : E →ₗ[𝕜] F) :
    Module.finrank 𝕜 T.adjoint.range = Module.finrank 𝕜 T.range :=
  T.finrank_range_adjoint

theorem selfadjoint_orthonormal_eigenbasis (T : E →ₗ[𝕜] E) (h : T.IsSymmetric) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
      ∃ λ : Fin (Module.finrank 𝕜 E) → ℝ, ∀ i, T (b i) = (λ i : 𝕜) • b i := by
  refine ⟨h.eigenvectorBasis rfl,h.eigenvalues rfl,?_⟩
  intro i
  exact Module.End.mem_eigenspace_iff.mp (h.hasEigenvector_eigenvectorBasis rfl i).1

end InnerProduct

-- These final statements are conditional algebraic lemmas, not existence
-- proofs of Jordan form, SVD, polar decomposition or optimal low-rank approximation.
section DecompositionChecks
variable {K : Type*} [Field K]

theorem nilpotent_shift {V : Type*} [AddCommGroup V] [Module K V]
    (T N : Module.End K V) (a : K) (s : ℕ)
    (h : T = a • 1 + N) (hn : N^s=0) :
    (T-a • 1)^s=0 := by
  rw [h,add_sub_cancel_left,hn]

theorem diagonal_singular_square {n : Type*} [Fintype n] [DecidableEq n]
    (σ : n → ℝ) :
    (Matrix.diagonal σ).transpose * Matrix.diagonal σ =
      Matrix.diagonal (fun i => σ i^2) := by
  rw [Matrix.transpose_diagonal,Matrix.diagonal_mul_diagonal]
  congr
  funext i
  ring

theorem least_squares_from_orthogonal_residual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (h : @inner ℝ E _ u v = 0) :
    ‖u‖ ≤ ‖u+v‖ := by
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v h
  nlinarith [norm_nonneg u,norm_nonneg (u+v),sq_nonneg ‖v‖]

end DecompositionChecks

#print axioms quotient_dimension
#print axioms quotient_kernel
#print axioms quotient_surjective
#print axioms quotient_universal
#print axioms first_isomorphism
#print axioms dual_dimension
#print axioms dual_identity
#print axioms dual_composition
#print axioms dual_linearity
#print axioms annihilator_dimension
#print axioms double_annihilator
#print axioms quotient_dual
#print axioms dual_kernel
#print axioms dual_range
#print axioms dual_rank
#print axioms bidual_equivalence
#print axioms bidual_naturality
#print axioms polynomial_degree_mul
#print axioms polynomial_factor
#print axioms polynomial_evaluation
#print axioms polynomial_evaluation_commutes
#print axioms polynomial_kernel_invariant
#print axioms minpoly_annihilates
#print axioms minpoly_divisibility
#print axioms characteristic_polynomial
#print axioms characteristic_basis_independence
#print axioms eigenvector_polynomial
#print axioms eigenspaces_independent
#print axioms cayley_hamilton
#print axioms minimal_divides_characteristic
#print axioms generalized_eigenspace_stabilizes
#print axioms bezout_coprime
#print axioms coprime_kernel_decomposition
#print axioms coprime_kernel_disjoint
#print axioms complex_polynomial_root
#print axioms cauchy_schwarz
#print axioms norm_homogeneous
#print axioms triangle
#print axioms orthogonal_decomposition
#print axioms projection_residual
#print axioms projection_idempotent
#print axioms projection_contraction
#print axioms adjoint_relation
#print axioms adjoint_kernel_range
#print axioms adjoint_range_kernel
#print axioms adjoint_square_kernel
#print axioms adjoint_rank
#print axioms selfadjoint_orthonormal_eigenbasis
#print axioms nilpotent_shift
#print axioms diagonal_singular_square
#print axioms least_squares_from_orthogonal_residual

#eval IO.println "END LIN2-001"
end Tokuron.LIN2
