import Mathlib

set_option maxErrors 300

open Module Polynomial
open scoped BigOperators InnerProductSpace

namespace Tokuron.LIN2

-- LIN2-057. Correction of errors reported in LIN2-056.
-- Alternative valid proofs and Mathlib are permitted; printed-proof fidelity is not certified.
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

omit [FiniteDimensional K V] in
theorem quotient_kernel (U : Submodule K V) :
    LinearMap.ker U.mkQ = U := U.ker_mkQ

omit [FiniteDimensional K V] in
theorem quotient_surjective (U : Submodule K V) :
    Function.Surjective U.mkQ := U.mkQ_surjective

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem quotient_universal (U : Submodule K V) (T : V →ₗ[K] W) :
    U ≤ LinearMap.ker T ↔ ∃! S : V ⧸ U →ₗ[K] W, S.comp U.mkQ = T := by
  constructor
  · intro h
    refine ⟨U.liftQ T h, U.liftQ_mkQ T h, ?_⟩
    intro S hS
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := U.mkQ_surjective y
    exact LinearMap.congr_fun (hS.trans (U.liftQ_mkQ T h).symm) x
  · rintro ⟨S,hS,_⟩ x hx
    rw [LinearMap.mem_ker, ← hS, LinearMap.comp_apply]
    have h : U.mkQ x = 0 := by
      rw [← LinearMap.mem_ker,U.ker_mkQ]
      exact hx
    rw [h,map_zero]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem first_isomorphism (T : V →ₗ[K] W) :
    Nonempty ((V ⧸ LinearMap.ker T) ≃ₗ[K] LinearMap.range T) :=
  ⟨T.quotKerEquivRange⟩

omit [FiniteDimensional K V] in
theorem dual_dimension : Module.finrank K (Module.Dual K V) = Module.finrank K V :=
  Subspace.dual_finrank_eq

omit [FiniteDimensional K V] in
theorem dual_identity : (LinearMap.id : V →ₗ[K] V).dualMap = LinearMap.id :=
  LinearMap.dualMap_id

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem dual_composition (T : V →ₗ[K] W) (S : W →ₗ[K] Z) :
    (S.comp T).dualMap = T.dualMap.comp S.dualMap := rfl

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem dual_linearity (T R : V →ₗ[K] W) (a b : K) :
    (a • T + b • R).dualMap = a • T.dualMap + b • R.dualMap := by
  ext f x
  simp

theorem annihilator_dimension (U : Submodule K V) :
    Module.finrank K U.dualAnnihilator = Module.finrank K V - Module.finrank K U := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  omega

omit [FiniteDimensional K V] in
theorem double_annihilator (U : Submodule K V) :
    U.dualAnnihilator.dualCoannihilator = U :=
  Subspace.dualAnnihilator_dualCoannihilator_eq

theorem quotient_dual (U : Submodule K V) :
    Nonempty (Module.Dual K (V ⧸ U) ≃ₗ[K] U.dualAnnihilator) := by
  classical
  exact ⟨(Basis.ofVectorSpace K (V ⧸ U)).toDualEquiv.symm.trans (Subspace.quotEquivAnnihilator U)⟩

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem dual_kernel (T : V →ₗ[K] W) :
    LinearMap.ker T.dualMap = (LinearMap.range T).dualAnnihilator :=
  LinearMap.ker_dualMap_eq_dualAnnihilator_range T

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem dual_range (T : V →ₗ[K] W) :
    LinearMap.range T.dualMap = (LinearMap.ker T).dualAnnihilator :=
  LinearMap.range_dualMap_eq_dualAnnihilator_ker T

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem dual_rank (T : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range T.dualMap) = Module.finrank K (LinearMap.range T) :=
  LinearMap.finrank_range_dualMap_eq_finrank_range T

theorem bidual_equivalence :
    Nonempty (V ≃ₗ[K] Module.Dual K (Module.Dual K V)) :=
  ⟨Module.evalEquiv K V⟩

omit [FiniteDimensional K V] [FiniteDimensional K W] in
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

omit [FiniteDimensional K V] in
theorem polynomial_evaluation (T : Module.End K V) (p q : K[X]) :
    aeval T (p+q) = aeval T p + aeval T q ∧
    aeval T (p*q) = aeval T p * aeval T q ∧
    aeval T (1 : K[X]) = 1 :=
  ⟨map_add _ _ _,map_mul _ _ _,map_one _⟩

omit [FiniteDimensional K V] in
theorem polynomial_evaluation_commutes (T : Module.End K V) (p q : K[X]) :
    aeval T p * aeval T q = aeval T q * aeval T p := by
  rw [← map_mul,← map_mul,mul_comm p q]

omit [FiniteDimensional K V] in
theorem polynomial_kernel_invariant (T : Module.End K V) (p : K[X])
    (v : V) (h : aeval T p v = 0) : aeval T p (T v) = 0 := by
  have hc := polynomial_evaluation_commutes T p X
  rw [aeval_X] at hc
  have he := LinearMap.congr_fun hc v
  change aeval T p (T v) = T (aeval T p v) at he
  rw [he,h,map_zero]

omit [FiniteDimensional K V] in
theorem minpoly_annihilates (T : Module.End K V) :
    aeval T (minpoly K T) = 0 := minpoly.aeval K T

omit [FiniteDimensional K V] in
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

omit [FiniteDimensional K V] in
theorem eigenvector_polynomial (T : Module.End K V) (p : K[X]) (a : K) (v : V)
    (h : T v = a • v) : aeval T p v = p.eval a • v :=
  Module.End.aeval_apply_of_mem_apply_eq_smul h

omit [FiniteDimensional K V] in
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
omit [FiniteDimensional K V] in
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

omit [FiniteDimensional K V] in
theorem coprime_kernel_disjoint (T : Module.End K V)
    (p q a b : K[X]) (hab : a*p+b*q=1) (v : V)
    (hp : aeval T p v = 0) (hq : aeval T q v = 0) : v = 0 := by
  have he := congrArg (fun r : K[X] => aeval T r v) hab
  simp only [map_add,map_mul,map_one] at he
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

omit [FiniteDimensional 𝕜 E] in
theorem cauchy_schwarz (x y : E) :
    ‖@inner 𝕜 E _ y x‖ ≤ ‖x‖*‖y‖ := by
  rw [mul_comm]
  exact norm_inner_le_norm y x

omit [FiniteDimensional 𝕜 E] in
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
      ∃ μ : Fin (Module.finrank 𝕜 E) → ℝ, ∀ i, T (b i) = (μ i : 𝕜) • b i := by
  refine ⟨h.eigenvectorBasis rfl,h.eigenvalues rfl,?_⟩
  intro i
  exact h.apply_eigenvectorBasis rfl i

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
  rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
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


section MoreDual
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem dual_coordinate_unique {ι : Type*} [Fintype ι] (b : Basis ι K V)
    (i : ι) (f : Module.Dual K V) (h : ∀ j, f (b j) = b.coord i (b j)) :
    f = b.coord i := by
  apply b.ext
  exact h

theorem dual_coordinate_delta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K V) (i j : ι) :
    b.coord i (b j) = if i = j then 1 else 0 := by
  simp [Basis.coord_apply, Finsupp.single_apply, eq_comm]

theorem dual_basis_exists {ι : Type*} [Fintype ι] (b : Basis ι K V) :
    Nonempty (Basis ι K (Module.Dual K V)) := by
  classical
  exact ⟨b.dualBasis⟩

theorem dual_transpose_entries {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Basis ι K V) (c : Basis κ K W) (T : V →ₗ[K] W) (i : ι) (j : κ) :
    T.dualMap (c.coord j) (b i) = c.coord j (T (b i)) := rfl

theorem dual_injective_of_surjective (T : V →ₗ[K] W)
    (h : Function.Surjective T) : Function.Injective T.dualMap := by
  intro f g he
  ext y
  obtain ⟨x,rfl⟩ := h y
  exact LinearMap.congr_fun he x

theorem dual_surjective_of_injective (T : V →ₗ[K] W)
    (h : Function.Injective T) : Function.Surjective T.dualMap := by
  rw [← LinearMap.range_eq_top, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.ker_eq_bot.mpr h]
  simp

end MoreDual

section MorePolynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem polynomial_ring_laws (p q r : K[X]) :
    p+q=q+p ∧ (p+q)+r=p+(q+r) ∧ p*q=q*p ∧
      (p*q)*r=p*(q*r) ∧ p*(q+r)=p*q+p*r :=
  ⟨add_comm _ _,add_assoc _ _ _,mul_comm _ _,mul_assoc _ _ _,mul_add _ _ _⟩

theorem polynomial_division (p q : K[X]) (hq : q ≠ 0) :
    ∃ a b : K[X], p = a*q+b ∧ (b=0 ∨ b.degree < q.degree) := by
  refine ⟨p/q,p%q,?_,?_⟩
  · simpa [mul_comm] using (EuclideanDomain.div_add_mod p q).symm
  · by_cases h : p%q=0
    · exact Or.inl h
    · exact Or.inr (Polynomial.degree_mod_lt p hq)

theorem polynomial_root_count (p : K[X]) : p.roots.card ≤ p.natDegree :=
  Polynomial.card_roots' p

theorem polynomial_image_invariant (T : Module.End K V) (p : K[X])
    (x : V) (hx : x ∈ LinearMap.range (aeval T p)) :
    T x ∈ LinearMap.range (aeval T p) := by
  obtain ⟨v,rfl⟩ := hx
  refine ⟨T v,?_⟩
  have he := LinearMap.congr_fun (polynomial_evaluation_commutes T p X) v
  simpa using he

theorem minpoly_minimal (T : Module.End K V) (p : K[X])
    (hm : p.Monic) (hp : aeval T p = 0) :
    (minpoly K T).degree ≤ p.degree :=
  minpoly.min K T hm hp

theorem eigenvalue_minpoly_root (T : Module.End K V) (a : K) (v : V)
    (hv : v ≠ 0) (h : T v = a • v) :
    (minpoly K T).eval a = 0 := by
  have he := eigenvector_polynomial T (minpoly K T) a v h
  rw [minpoly.aeval, LinearMap.zero_apply] at he
  exact (smul_eq_zero.mp he.symm).resolve_right hv

theorem bezout_gcd (p q : K[X]) [DecidableEq K[X]] :
    ∃ a b : K[X], a*p+b*q = EuclideanDomain.gcd p q := by
  exact ⟨EuclideanDomain.gcdA p q,EuclideanDomain.gcdB p q,
    by simpa [mul_comm] using (EuclideanDomain.gcd_eq_gcd_ab p q).symm⟩

theorem coprime_kernel_sup (T : Module.End K V) (p q : K[X])
    (h : IsCoprime p q) :
    LinearMap.ker (aeval T (p*q)) =
      LinearMap.ker (aeval T p) ⊔ LinearMap.ker (aeval T q) := by
  obtain ⟨a,b,hab⟩ := h
  apply le_antisymm
  · intro v hv
    obtain ⟨x,y,hx,hy,he⟩ := coprime_kernel_decomposition T p q a b hab v hv
    exact Submodule.mem_sup.mpr ⟨x,hx,y,hy,he.symm⟩
  · apply sup_le
    · intro v hv
      change aeval T (p*q) v = 0
      rw [mul_comm p q,map_mul]
      change aeval T q (aeval T p v) = 0
      rw [show aeval T p v = 0 from hv,map_zero]
    · intro v hv
      change aeval T (p*q) v = 0
      rw [map_mul]
      change aeval T p (aeval T q v) = 0
      rw [show aeval T q v = 0 from hv,map_zero]

theorem generalized_eigenspaces_independent (T : Module.End K V) (k : ℕ∞) :
    iSupIndep (fun a => T.genEigenspace a k) := T.independent_genEigenspace k

variable [FiniteDimensional K V]

theorem eigenvalue_characteristic_root (T : Module.End K V) (a : K) :
    T.HasEigenvalue a ↔ T.charpoly.IsRoot a :=
  T.hasEigenvalue_iff_isRoot_charpoly a

theorem minpoly_monic (T : Module.End K V) : (minpoly K T).Monic := by
  apply minpoly.monic
  exact ⟨T.charpoly,T.charpoly_monic,T.aeval_self_charpoly⟩

theorem minpoly_degree_bound (T : Module.End K V) :
    (minpoly K T).natDegree ≤ Module.finrank K V := by
  rw [← T.charpoly_natDegree]
  exact Polynomial.natDegree_le_of_dvd T.minpoly_dvd_charpoly T.charpoly_monic.ne_zero

theorem eigenvalue_exists_complex {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (T : Module.End ℂ E) :
    ∃ a : ℂ, T.HasEigenvalue a := T.exists_eigenvalue

end MorePolynomial

theorem complex_nth_root (z : ℂ) (k : ℕ) (hk : 0 < k) :
    ∃ w : ℂ, w^k=z := IsAlgClosed.exists_pow_nat_eq z hk

theorem complex_roots_count (p : ℂ[X]) : p.roots.card = p.natDegree :=
  IsAlgClosed.card_roots_eq_natDegree

section MatrixChecks
variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

theorem diagonal_charpoly (d : n → K) :
    (Matrix.diagonal d).charpoly = ∏ i, (X-C (d i)) :=
  Matrix.charpoly_diagonal d

-- An invariant flag is expressed using coordinate initial spans.
theorem upper_triangular_coordinate {n0 : ℕ} (A : Matrix (Fin n0) (Fin n0) K)
    (h : ∀ i j, j < i → A i j = 0) :
    ∀ j : Fin n0, ∀ i : Fin n0, j < i → (Matrix.mulVec A (Pi.single j 1)) i = 0 := by
  intro j i hij
  rw [Matrix.mulVec_single_one]
  exact h i j hij

theorem gram_adjoint_equation (G H B : Matrix n n K)
    (hG : IsUnit G) (h : G*B=H) : B=G⁻¹*H := by
  rw [← h,← mul_assoc,Matrix.nonsing_inv_mul G ((G.isUnit_iff_isUnit_det).mp hG),one_mul]

end MatrixChecks

section SpectralAlgebra
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

-- The complete direct sum is an explicit premise in this spectral identity.
theorem spectral_sum_on_components {ι : Type*} [Fintype ι]
    (T : Module.End K V) (d : ι → K) (v : ι → V)
    (hv : ∀ i, T (v i) = d i • v i) :
    T (∑ i,v i) = ∑ i,d i • v i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => hv i

theorem spectral_polynomial_on_components {ι : Type*} [Fintype ι]
    (T : Module.End K V) (p : K[X]) (d : ι → K) (v : ι → V)
    (hv : ∀ i, T (v i) = d i • v i) :
    aeval T p (∑ i,v i) = ∑ i,p.eval (d i) • v i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => eigenvector_polynomial T p _ _ (hv i)

theorem eigenbasis_spans_eigenspaces {ι : Type*}
    (T : Module.End K V) (b : Basis ι K V) (d : ι → K)
    (h : ∀ i, T (b i) = d i • b i) :
    (⨆ a, T.eigenspace a) = ⊤ := by
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (le_iSup T.eigenspace (d i)) (Module.End.mem_eigenspace_iff.mpr (h i))

-- Chain recurrence and its elementary consequences. Existence of a chain
-- basis, uniqueness of block lengths and their multiplicity formula remain separate.
theorem nilpotent_chain_power (N : Module.End K V) (v : ℕ → V)
    (h0 : v 0=0) (h : ∀ k, N (v (k+1))=v k) (k : ℕ) :
    (N^k) (v k)=0 := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [pow_succ]
    change (N^k) (N (v (k+1)))=0
    rw [h,ih]

theorem jordan_chain_eigenvector (N T : Module.End K V) (a : K)
    (h : T=a • 1+N) (v : V) (hv : N v=0) : T v=a • v := by
  rw [h]
  simp [hv]

-- Recover the number of blocks of length >= k from their contribution to
-- the nullity of N^k. The rank/nullity computation on a chain is not assumed proved.
theorem jordan_block_count_step (s k : ℕ) :
    min (k+1) s-min k s = if k<s then 1 else 0 := by
  split <;> omega

end SpectralAlgebra

section MoreInner
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

omit [FiniteDimensional 𝕜 E] in
theorem pythagoras (x y : E) (h : inner 𝕜 x y=0) :
    ‖x+y‖^2=‖x‖^2+‖y‖^2 := by
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y h

omit [FiniteDimensional 𝕜 E] in
theorem gram_schmidt_orthonormal {n : ℕ} (v : Fin n → E)
    (h : LinearIndependent 𝕜 v) :
    Orthonormal 𝕜 (InnerProductSpace.gramSchmidtNormed 𝕜 v) :=
  InnerProductSpace.gramSchmidtNormed_orthonormal h

omit [FiniteDimensional 𝕜 E] in
theorem gram_schmidt_prefix_span {n : ℕ} (v : Fin n → E) (j : Fin n) :
    Submodule.span 𝕜 (InnerProductSpace.gramSchmidt 𝕜 v '' Set.Iic j) =
      Submodule.span 𝕜 (v '' Set.Iic j) :=
  InnerProductSpace.span_gramSchmidt_Iic 𝕜 v j

theorem orthonormal_basis_exists :
    ∃ (s : Finset E), Nonempty (OrthonormalBasis s 𝕜 E) := by
  obtain ⟨s,b,_⟩ := exists_orthonormalBasis (𝕜 := 𝕜) (E := E)
  exact ⟨s,⟨b⟩⟩

omit [FiniteDimensional 𝕜 E] in
theorem orthonormal_expansion {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (x : E) :
    (∑ i, inner 𝕜 (b i) x • b i)=x := b.sum_repr' x

omit [FiniteDimensional 𝕜 E] in
theorem parseval {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 E) (x : E) :
    (∑ i, ‖inner 𝕜 (b i) x‖^2)=‖x‖^2 := b.sum_sq_norm_inner_right x

theorem projection_kernel (U : Submodule 𝕜 E) :
    U.orthogonalProjectionOnto.ker=Uᗮ := U.ker_orthogonalProjectionOnto

theorem projection_best (U : Submodule 𝕜 E) (x : E) :
    ∀ u : U, ‖x-U.starProjection x‖ ≤ ‖x-(u:E)‖ := by
  intro u
  let a := x-U.starProjection x
  let b := U.starProjection x-(u:E)
  have hb : b ∈ U := U.sub_mem (U.orthogonalProjectionOnto x).property u.property
  have ha : a ∈ Uᗮ := U.sub_starProjection_mem_orthogonal x
  have he : inner 𝕜 b a=0 := ha b hb
  have he' : ‖b+a‖^2=‖b‖^2+‖a‖^2 := pythagoras b a he
  have hsum : b+a=x-(u:E) := by dsimp [a,b]; abel
  rw [hsum] at he'
  nlinarith [norm_nonneg a,norm_nonneg (x-(u:E)),sq_nonneg ‖b‖]

theorem riesz_representation_continuous (f : StrongDual 𝕜 E) :
    ∃! y : E, ∀ x : E, f x=inner 𝕜 y x := by
  let := FiniteDimensional.completeSpace 𝕜 E
  refine ⟨(InnerProductSpace.toDual 𝕜 E).symm f,?_,?_⟩
  · intro x
    exact (InnerProductSpace.toDual_symm_apply).symm
  · intro y hy
    apply (InnerProductSpace.toDual 𝕜 E).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext x
    exact (hy x).symm

theorem adjoint_involutive (T : E →ₗ[𝕜] F) :
    T.adjoint.adjoint=T := T.adjoint_adjoint

theorem adjoint_composition (T : E →ₗ[𝕜] F) (S : F →ₗ[𝕜] G) :
    (S.comp T).adjoint=T.adjoint.comp S.adjoint :=
  LinearMap.adjoint_comp S T

theorem gram_positive (T : E →ₗ[𝕜] F) :
    (T.adjoint.comp T).IsPositive := T.isPositive_adjoint_comp_self

omit [FiniteDimensional 𝕜 E] in
theorem selfadjoint_eigenvalues_real (T : E →ₗ[𝕜] E) (h : T.IsSymmetric)
    (a : 𝕜) (ha : Module.End.HasEigenvalue T a) : star a=a := h.conj_eigenvalue_eq_self ha

omit [FiniteDimensional 𝕜 E] in
theorem selfadjoint_eigenspaces_orthogonal (T : E →ₗ[𝕜] E) (h : T.IsSymmetric) :
    OrthogonalFamily 𝕜 (fun a => Module.End.eigenspace T a) (fun a => (Module.End.eigenspace T a).subtypeₗᵢ) :=
  h.orthogonalFamily_eigenspaces

theorem positive_eigenvalues (T : E →ₗ[𝕜] E) (h : T.IsPositive)
    (i : Fin (Module.finrank 𝕜 E)) : 0 ≤ h.isSymmetric.eigenvalues rfl i :=
  h.nonneg_eigenvalues rfl i

theorem singular_values_nonnegative (T : E →ₗ[𝕜] F) (i : ℕ) :
    0 ≤ T.singularValues i := T.singularValues_nonneg i

theorem singular_values_sorted (T : E →ₗ[𝕜] F) :
    Antitone T.singularValues := T.singularValues_antitone

theorem singular_values_rank (T : E →ₗ[𝕜] F) (i : ℕ) :
    0 < T.singularValues i ↔ i < Module.finrank 𝕜 T.range :=
  T.singularValues_pos_iff_lt_finrank_range

theorem singular_values_gram (T : E →ₗ[𝕜] F) (i : Fin (Module.finrank 𝕜 E)) :
    T.singularValues i ^ 2 = T.isSymmetric_adjoint_comp_self.eigenvalues rfl i :=
  T.sq_singularValues_fin rfl i

theorem svd_right_basis (T : E →ₗ[𝕜] F) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
      ∀ i, T.adjoint (T (b i)) = (((T.singularValues i)^2 : ℝ) : 𝕜) • b i := by
  refine ⟨T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl,?_⟩
  intro i
  rw [T.sq_singularValues_fin rfl i]
  simpa only [LinearMap.comp_apply] using
    T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i

-- Normal equations in the continuous-linear-map formulation.
omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
theorem normal_equation_iff [CompleteSpace E] [CompleteSpace F] (T : E →L[𝕜] F) (b : F) (x : E) :
    (‖b-T x‖ = ⨅ z : T.range, ‖b-z‖) ↔ T.adjoint (T x)=T.adjoint b := by
  rw [T.norm_eq_iInf_range_iff_adjoint_apply_eq_zero, map_sub, sub_eq_zero, eq_comm]

theorem normal_equation_exists (T : E →ₗ[𝕜] F) (b : F) :
    ∃ x, T.adjoint (T x)=T.adjoint b := by
  have hb : T.adjoint b ∈ T.adjoint.range := ⟨b,rfl⟩
  rw [← T.range_adjoint_comp_self] at hb
  exact hb

end MoreInner

section ConditionalEstimates

-- The positive square root construction in diagonal coordinates.
theorem positive_square_root_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (h : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i => Real.sqrt (d i)))^2=Matrix.diagonal d := by
  rw [pow_two,Matrix.diagonal_mul_diagonal]
  congr
  funext i
  exact Real.mul_self_sqrt (h i)

theorem polar_isometry_on_range {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    (T : E →ₗ[ℝ] F) (S : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] F)
    (hf : Q.comp S=T) (hn : ∀ x, ‖S x‖=‖T x‖) (y : E) (hy : y ∈ S.range) :
    ‖Q y‖=‖y‖ := by
  obtain ⟨x,rfl⟩ := hy
  rw [show Q (S x)=T x from LinearMap.congr_fun hf x,hn]

theorem diagonal_operator_bound {n : Type*} [Fintype n]
    (s x : n → ℝ) (M : ℝ) (hM : 0 ≤ M) (h : ∀ i, |s i| ≤ M) :
    (∑ i, (s i*x i)^2) ≤ M^2 * ∑ i,x i^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hs : s i ^ 2 ≤ M^2 := by
    calc
      s i ^ 2 = |s i| ^ 2 := by rw [sq_abs]
      _ ≤ M^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr (h i)) (add_nonneg (abs_nonneg (s i)) hM)]
  calc
    (s i*x i)^2 = s i^2*x i^2 := by ring
    _ ≤ M^2*x i^2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)

theorem principal_axis_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d x : n → ℝ) :
    dotProduct x (Matrix.mulVec (Matrix.diagonal d) x)=∑ i,d i*(x i)^2 := by
  simp only [Matrix.mulVec_diagonal,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem frobenius_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) :
    (∑ i, ∑ j, (Matrix.diagonal d i j)^2)=∑ i,d i^2 := by
  apply Finset.sum_congr rfl
  intro i _
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Matrix.diagonal_apply_ne d h.symm]
  · simp

-- Lower bound once a unit vector in the intersection with ker B is found.
theorem low_rank_operator_lower_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T B : E →L[ℝ] F) (v : E) (s : ℝ)
    (hv : ‖v‖=1) (hb : B v=0) (ht : s ≤ ‖T v‖) :
    s ≤ ‖T-B‖ := by
  have h := (T-B).le_opNorm v
  simpa [hv,hb] using ht.trans (show ‖T v‖ ≤ ‖T-B‖ by simpa [hv,hb] using h)

end ConditionalEstimates


section MoreCoverage

theorem complex_polynomial_minimum (p : ℂ[X]) (h : 0 < p.degree) :
    ∃ z : ℂ, ∀ w : ℂ, ‖p.eval z‖ ≤ ‖p.eval w‖ := by
  obtain ⟨z,hz⟩ := complex_polynomial_root p h
  exact ⟨z,fun w => by simp [Polynomial.IsRoot.def.mp hz]⟩

theorem complex_polynomial_splits (p : ℂ[X]) : p.Splits :=
  IsAlgClosed.splits p

theorem complex_primary_decomposition {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) :
    (⨆ a : ℂ, T.genEigenspace a (Module.finrank ℂ V)) = ⊤ ∧
      iSupIndep (fun a => T.genEigenspace a (Module.finrank ℂ V)) := by
  refine ⟨?_,T.independent_genEigenspace _⟩
  simp_rw [← T.maxGenEigenspace_eq_genEigenspace_finrank]
  exact T.iSup_maxGenEigenspace_eq_top

theorem diagonalization_minpoly_dvd {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype ι]
    (T : Module.End K V) (b : Basis ι K V) (d : ι → K)
    (h : ∀ i, T (b i) = d i • b i) :
    minpoly K T ∣ ∏ i, (X-C (d i)) := by
  apply (minpoly_divisibility T _).mp
  apply b.ext
  intro i
  rw [eigenvector_polynomial T _ _ _ (h i)]
  simp [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)]

end MoreCoverage

section FurtherInner
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

omit [FiniteDimensional 𝕜 E] in
theorem cauchy_schwarz_equality (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖inner 𝕜 x y‖=‖x‖*‖y‖ ↔ ∃ a : 𝕜, a ≠ 0 ∧ y=a • x :=
  norm_inner_eq_norm_iff hx hy

omit [FiniteDimensional 𝕜 E] in
theorem gram_schmidt_normalized_prefix {n : ℕ} (v : Fin n → E) (j : Fin n) :
    Submodule.span 𝕜 (InnerProductSpace.gramSchmidtNormed 𝕜 v '' Set.Iic j) =
      Submodule.span 𝕜 (v '' Set.Iic j) := by
  rw [InnerProductSpace.span_gramSchmidtNormed,gram_schmidt_prefix_span]

theorem adjoint_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (b : OrthonormalBasis ι 𝕜 E) (c : OrthonormalBasis κ 𝕜 F) (T : E →ₗ[𝕜] F) :
    LinearMap.toMatrix c.toBasis b.toBasis T.adjoint =
      (LinearMap.toMatrix b.toBasis c.toBasis T).conjTranspose :=
  LinearMap.toMatrix_adjoint b c T

omit [FiniteDimensional 𝕜 E] in
theorem normal_norm [CompleteSpace E] (T : E →L[𝕜] E) (h : IsStarNormal T) :
    ∀ x, ‖T x‖=‖T.adjoint x‖ :=
  ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp h

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
theorem isometry_adjoint [CompleteSpace E] [CompleteSpace F] (T : E →L[𝕜] F) :
    Isometry T ↔ T.adjoint.comp T=1 :=
  ContinuousLinearMap.isometry_iff_adjoint_comp_self T

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
theorem normal_equation_minimizers [CompleteSpace E] [CompleteSpace F]
    (T : E →L[𝕜] F) (b : F) (x : E) :
    (∀ z : E, ‖b-T x‖ ≤ ‖b-T z‖) ↔ T.adjoint (T x)=T.adjoint b := by
  rw [T.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero,map_sub,sub_eq_zero,eq_comm]

-- A nonzero singular value provides the corresponding normalized left vector.
theorem singular_left_vector_norm_real {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) (v : E) (s : ℝ) (hs : 0 < s) (hv : ‖v‖=1)
    (he : T.adjoint (T v)=s^2 • v) : ‖s⁻¹ • T v‖=1 := by
  have h : inner ℝ (T v) (T v)=s^2 := by
    rw [← LinearMap.adjoint_inner_right,he,inner_smul_right]
    simp [hv]
  have hsq : ‖T v‖^2=s^2 := by simpa [real_inner_self_eq_norm_sq] using h
  have hn : ‖T v‖=s := by nlinarith [norm_nonneg (T v)]
  rw [norm_smul,hn,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),inv_mul_cancel₀ hs.ne']

end FurtherInner

section RankApproximation
-- The finite scalar inequality used in the Frobenius estimate.
theorem count_initial_segment {n k : ℕ} :
    (∑ i : Fin n, if i.val < k then (1:ℝ) else 0) = ((min n k : ℕ) : ℝ) := by
  by_cases hk : k ≤ n
  · rw [min_eq_right hk, Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast ((Fintype.card_subtype (fun i : Fin n => i.val < k)).symm.trans
      (Fintype.card_fin_lt_of_le hk))
  · have h : ∀ i : Fin n, i.val < k := fun i => lt_of_lt_of_le i.isLt (Nat.le_of_not_ge hk)
    simp [h,min_eq_left (Nat.le_of_not_ge hk)]

set_option maxHeartbeats 2000000 in
theorem weighted_tail_bound {n : ℕ} (a w : Fin n → ℝ) (k : ℕ)
    (c : ℝ) (hc : 0 ≤ c) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (ha : ∀ i, if i.val < k then c ≤ a i else a i ≤ c)
    (hs : ∑ i,w i ≤ k) :
    ∑ i,a i*w i ≤ ∑ i,(if i.val < k then a i else 0) := by
  classical
  have hk := count_initial_segment (n := n) (k := k)
  have hk' : ∑ i,w i ≤ ∑ i : Fin n, if i.val < k then (1:ℝ) else 0 := by
    rw [hk]
    rw [Nat.cast_min]
    refine le_min ?_ hs
    calc
      ∑ i,w i ≤ ∑ _i : Fin n,(1:ℝ) := Finset.sum_le_sum fun i _ => (hw i).2
      _ = n := by simp
  have hpoint : ∀ i : Fin n, a i*w i ≤
      (if i.val < k then a i else 0) + c*(w i-(if i.val < k then 1 else 0)) := by
    intro i
    specialize ha i
    split_ifs at ha ⊢ with hi
    · have hh := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (hw i).2)
      nlinarith only [hh]
    · have hh := mul_nonneg (sub_nonneg.mpr ha) (hw i).1
      nlinarith only [hh]
  calc
    ∑ i,a i*w i ≤ ∑ i,((if i.val < k then a i else 0)+c*(w i-(if i.val < k then 1 else 0))) :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
      linarith [mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hk')]

end RankApproximation


-- LIN2-005: additional proofs and explicit, unproved manuscript targets.
-- Definitions ending in Goal describe propositions. They are NOT proofs.
section FullAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem dual_injectivity_equivalence (T : V →ₗ[K] W) :
    Function.Injective T ↔ Function.Surjective T.dualMap :=
  LinearMap.dualMap_surjective_iff.symm

theorem dual_surjectivity_equivalence (T : V →ₗ[K] W) :
    Function.Surjective T ↔ Function.Injective T.dualMap :=
  LinearMap.dualMap_injective_iff.symm

theorem dual_basis_evaluation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K V) (i j : ι) :
    b.dualBasis i (b j) = if i = j then 1 else 0 := by
  simpa [eq_comm] using b.dualBasis_apply_self i j

theorem dual_transpose_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (b : Basis ι K V) (c : Basis κ K W) (T : V →ₗ[K] W) :
    LinearMap.toMatrix c.dualBasis b.dualBasis T.dualMap =
      (LinearMap.toMatrix b c T).transpose := by
  ext i j
  simp [LinearMap.toMatrix_apply,Matrix.transpose_apply]

theorem quotient_dual_natural_range (U : Submodule K V) :
    LinearMap.range U.mkQ.dualMap = U.dualAnnihilator :=
  U.range_dualMap_mkQ_eq


theorem bidual_evaluation_isomorphism [FiniteDimensional K V] :
    ∃ e : V ≃ₗ[K] Module.Dual K (Module.Dual K V),
      ∀ v f, e v f = f v :=
  ⟨Module.evalEquiv K V,fun _ _ => rfl⟩

theorem coprime_kernel_isCompl_on_top (T : Module.End K V)
    (p q : K[X]) (h : IsCoprime p q) (hz : aeval T (p*q) = 0) :
    IsCompl (LinearMap.ker (aeval T p)) (LinearMap.ker (aeval T q)) := by
  obtain ⟨a,b,hab⟩ := h
  constructor
  · rw [disjoint_iff_inf_le]
    intro v hv
    have h0 := coprime_kernel_disjoint T p q a b hab v hv.1 hv.2
    simp [h0]
  · rw [codisjoint_iff_le_sup, ← coprime_kernel_sup T p q ⟨a,b,hab⟩,hz]
    simp

theorem complex_monic_factorization (p : ℂ[X]) (h : p.Monic) :
    p = (p.roots.map (fun z => X - C z)).prod ∧
      p.roots.card = p.natDegree :=
  ⟨(complex_polynomial_splits p).eq_prod_roots_of_monic h,complex_roots_count p⟩

theorem generalized_eigenspace_kernel [FiniteDimensional K V]
    (T : Module.End K V) (a : K) :
    T.maxGenEigenspace a = LinearMap.ker ((T-a • 1)^(Module.finrank K V)) := by
  rw [generalized_eigenspace_stabilizes,Module.End.genEigenspace_nat]

end FullAlgebra

section FullInner
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem projection_range_kernel (U : Submodule 𝕜 E) :
    U.starProjection.range = U ∧ U.starProjection.ker = Uᗮ :=
  ⟨U.range_starProjection,U.ker_starProjection⟩

theorem projection_unique_minimizer (U : Submodule 𝕜 E) (x : E) :
    ∃! u : U, ∀ v : U, ‖x-(u:E)‖ ≤ ‖x-(v:E)‖ := by
  refine ⟨U.orthogonalProjectionOnto x,projection_best U x,?_⟩
  intro u hu
  let a := x-U.starProjection x
  let b := U.starProjection x-(u:E)
  have hb : b ∈ U := U.sub_mem (U.orthogonalProjectionOnto x).property u.property
  have ha : a ∈ Uᗮ := U.sub_starProjection_mem_orthogonal x
  have he := pythagoras b a (ha b hb)
  have hsum : b+a=x-(u:E) := by dsimp [a,b]; abel
  rw [hsum] at he
  have hle : ‖x-(u:E)‖ ≤ ‖a‖ := hu (U.orthogonalProjectionOnto x)
  have hz : ‖b‖=0 := by
    have hsq := mul_nonneg (sub_nonneg.mpr hle)
      (add_nonneg (norm_nonneg a) (norm_nonneg (x-(u:E))))
    nlinarith [sq_nonneg ‖b‖]
  apply Subtype.ext
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

theorem projection_basis_formula (U : Submodule 𝕜 E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 U) (x : E) :
    U.starProjection x = ∑ i, inner 𝕜 (b i : E) x • (b i : E) := by
  have h := congrArg (fun z : U => (z : E)) (b.sum_repr' (U.orthogonalProjectionOnto x))
  have hinner : ∀ i, inner 𝕜 (b i : E) (U.starProjection x) = inner 𝕜 (b i : E) x := by
    intro i
    have hz := (U.sub_starProjection_mem_orthogonal x) (b i) (b i).property
    rw [inner_sub_right,sub_eq_zero] at hz
    exact hz.symm
  calc
    U.starProjection x = ∑ i, inner 𝕜 (b i : E) (U.starProjection x) • (b i : E) := by
      simpa only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_inner,
        Submodule.starProjection_apply] using h.symm
    _ = _ := by simp_rw [hinner]

theorem adjoint_unique (T : E →ₗ[𝕜] F) (S : F →ₗ[𝕜] E) :
    S = T.adjoint ↔ ∀ y x, inner 𝕜 (S y) x = inner 𝕜 y (T x) :=
  LinearMap.eq_adjoint_iff S T

theorem adjoint_conjugate_linear (T R : E →ₗ[𝕜] F) (a b : 𝕜) :
    (a • T+b • R).adjoint = star a • T.adjoint+star b • R.adjoint := by
  symm
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro y x
  simp [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    LinearMap.adjoint_inner_left]

theorem riesz_algebraic (f : Module.Dual 𝕜 E) :
    ∃! y : E, ∀ x : E, f x = inner 𝕜 y x := by
  exact riesz_representation_continuous (LinearMap.toContinuousLinearMap f)

theorem singular_right_zero (T : E →ₗ[𝕜] F) (v : E)
    (h : T.adjoint (T v)=0) : T v=0 := by
  have h' : v ∈ (T.adjoint.comp T).ker := h
  rw [T.ker_adjoint_comp_self] at h'
  exact h'

-- The two complete orthonormal bases in the manuscript, with a shared
-- zero-based index for the nonzero singular values.
def FullSVDGoal (T : E →ₗ[𝕜] F) : Prop :=
  ∃ v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
    ∃ u : OrthonormalBasis (Fin (Module.finrank 𝕜 F)) 𝕜 F,
      (∀ i : Fin (Module.finrank 𝕜 E), ∀ j : Fin (Module.finrank 𝕜 F),
        i.val=j.val → i.val < Module.finrank 𝕜 T.range →
          T (v i) = (T.singularValues i : 𝕜) • u j) ∧
      (∀ i : Fin (Module.finrank 𝕜 E),
        Module.finrank 𝕜 T.range ≤ i.val → T (v i)=0)

-- Prove the left singular family before extending it to a full basis.
theorem svd_left_orthonormal_family (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (h : ∀ i, T.adjoint (T (v i)) = (((T.singularValues i)^2 : ℝ) : 𝕜) • v i) :
    Orthonormal 𝕜 (fun i : {i : Fin (Module.finrank 𝕜 E) //
      i.val < Module.finrank 𝕜 T.range} =>
      (↑(T.singularValues i.val) : 𝕜)⁻¹ • T (v i.val)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have hi : (T.singularValues i.val : ℝ) ≠ 0 :=
    ne_of_gt (T.singularValues_pos_iff_lt_finrank_range.mpr i.property)
  have hj : (T.singularValues j.val : ℝ) ≠ 0 :=
    ne_of_gt (T.singularValues_pos_iff_lt_finrank_range.mpr j.property)
  have hi' : (T.singularValues i.val : 𝕜) ≠ 0 := by exact_mod_cast hi
  have hj' : (T.singularValues j.val : 𝕜) ≠ 0 := by exact_mod_cast hj
  simp only [inner_smul_left,inner_smul_right, ← LinearMap.adjoint_inner_right,h]
  rw [(orthonormal_iff_ite.mp v.orthonormal) i.val j.val]
  by_cases he : i=j
  · subst j
    simp [map_inv₀,RCLike.conj_ofReal, RCLike.ofReal_pow]
    field_simp
  · have hne : i.val ≠ j.val := fun hh => he (Subtype.ext hh)
    simp [he,hne]

-- The finite-dimensional extension theorem completes the partial family.
theorem svd_full_basis (T : E →ₗ[𝕜] F) : FullSVDGoal T := by
  classical
  obtain ⟨v,hv⟩ := svd_right_basis T
  let r := Module.finrank 𝕜 T.range
  let n := Module.finrank 𝕜 E
  let m := Module.finrank 𝕜 F
  have hrn : r ≤ n := by
    by_contra! hh
    have hp := T.singularValues_pos_iff_lt_finrank_range.mpr hh
    rw [T.singularValues_of_finrank_le (le_refl n)] at hp
    exact (lt_irrefl 0) hp
  let S : Set (Fin m) := {j | j.val < r}
  let w : Fin m → F := fun j => if hj : j.val < r then
    (↑(T.singularValues j) : 𝕜)⁻¹ • T (v ⟨j.val,hj.trans_le hrn⟩) else 0
  have hw : Orthonormal 𝕜 (S.domRestrict w) := by
    let e : S → {i : Fin n // i.val < r} := fun j =>
      ⟨⟨j.val.val,j.property.trans_le hrn⟩,j.property⟩
    have he : Function.Injective e := by
      intro a b hab
      apply Subtype.ext
      apply Fin.ext
      exact congrArg (fun z : {i : Fin n // i.val < r} => z.val.val) hab
    have h := (svd_left_orthonormal_family T v hv).comp e he
    convert h using 1
    funext j
    have hj : j.val.val < r := j.property
    simp [w,e,Set.domRestrict,hj]
  obtain ⟨u,hu⟩ := hw.exists_orthonormalBasis_extension_of_card_eq
    (by simp [m])
  refine ⟨v,u,?_,?_⟩
  · intro i j hij hi
    have hj : j.val < r := by omega
    rw [hu j hj]
    simp only [w,dite_eq_left hj,← hij]
    have hs : (T.singularValues i : 𝕜) ≠ 0 := by
      exact_mod_cast (ne_of_gt (T.singularValues_pos_iff_lt_finrank_range.mpr hi))
    rw [smul_smul,mul_inv_cancel₀ hs,one_smul]
  · intro i hi
    apply singular_right_zero T
    rw [hv i,T.singularValues_eq_zero_iff_le_finrank_range.mpr hi]
    simp

end FullInner

section PositiveRootMatrix
open scoped MatrixOrder ComplexOrder
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

theorem positive_matrix_square_root (B : Matrix n n 𝕜) (hB : B.PosSemidef) :
    ∃! S : Matrix n n 𝕜, S.PosSemidef ∧ S^2=B := by
  have hb : 0 ≤ B := hB.nonneg
  refine ⟨CFC.sqrt B,⟨Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B),CFC.sq_sqrt B⟩,?_⟩
  intro S hS
  exact ((CFC.sqrt_eq_iff B S hb hS.1.nonneg).mpr (by simpa only [pow_two] using hS.2)).symm

end PositiveRootMatrix

-- Explicit remaining propositions, kept separate from proved declarations.
-- No axiom, sorry, or assumption of any of these propositions is introduced.
namespace Pending

section Algebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def DivisionUniqueGoal (f g : K[X]) : Prop :=
  g ≠ 0 → ∃! qr : K[X] × K[X],
    f=qr.1*g+qr.2 ∧ (qr.2=0 ∨ qr.2.degree<g.degree)

def InvariantPolynomialGoal (T : Module.End K V) (U : Submodule K V) : Prop :=
  (∀ x ∈ U, T x ∈ U) → ∀ p : K[X], ∀ x ∈ U, aeval T p x ∈ U

def MinimalPolynomialUniqueGoal [FiniteDimensional K V] (T : Module.End K V) : Prop :=
  ∃! p : K[X], p.Monic ∧ aeval T p=0 ∧
    ∀ q : K[X], q.Monic → aeval T q=0 → p.degree≤q.degree

def GeometricMultiplicityGoal [FiniteDimensional K V] (T : Module.End K V) (a : K) : Prop :=
  Module.finrank K (T.eigenspace a) ≤ Polynomial.rootMultiplicity a T.charpoly

def MonicGCDGoal (p q : K[X]) : Prop :=
  (p ≠ 0 ∨ q ≠ 0) → ∃! d : K[X], d.Monic ∧ d ∣ p ∧ d ∣ q ∧
    (∀ g : K[X], g ∣ p → g ∣ q → g ∣ d) ∧ ∃ a b : K[X], d=a*p+b*q

def TriangularBasisGoal [FiniteDimensional K V] (T : Module.End K V) : Prop :=
  ∃ b : Basis (Fin (Module.finrank K V)) K V,
    ∀ i j : Fin (Module.finrank K V), j < i → LinearMap.toMatrix b b T i j=0

def InvariantFlagGoal [FiniteDimensional K V] (T : Module.End K V) : Prop :=
  ∃ U : Fin (Module.finrank K V+1) → Submodule K V,
    Monotone U ∧ ∀ j, Module.finrank K (U j)=j.val ∧ ∀ x ∈ U j, T x ∈ U j

def FlagEquivalenceGoal [FiniteDimensional K V] (T : Module.End K V) : Prop :=
  TriangularBasisGoal T ↔ InvariantFlagGoal T

def DiagonalizableGoal [FiniteDimensional K V] (T : Module.End K V) : Prop :=
  ∃ b : Basis (Fin (Module.finrank K V)) K V, ∃ d : Fin (Module.finrank K V) → K,
    ∀ i, T (b i)=d i • b i

def DiagonalizationCriterionGoal [FiniteDimensional K V] (T : Module.End K V) : Prop :=
  (DiagonalizableGoal T ↔ (⨆ a, T.eigenspace a)=⊤) ∧
  (DiagonalizableGoal T ↔ ∃ (r : ℕ) (a : Fin r → K),
    Function.Injective a ∧ minpoly K T=∏ i, (X-C (a i)))

def SpectralProjectionGoal [FiniteDimensional K V] (T : Module.End K V)
    {r : ℕ} (a : Fin r → K) : Prop :=
  Function.Injective a → minpoly K T=∏ i, (X-C (a i)) →
    ∃ P : Fin r → Module.End K V,
      (∀ i, P i = aeval T (∏ j ∈ Finset.univ.erase i,
        C ((a i-a j)⁻¹)*(X-C (a j)))) ∧
      (∀ i, LinearMap.range (P i)=T.eigenspace (a i)) ∧
      (∀ i j, P i*P j=if i=j then P i else 0) ∧
      (∑ i,P i)=1 ∧ (∀ p : K[X], aeval T p=∑ i,p.eval (a i) • P i)

def PrimaryDecompositionGoal [FiniteDimensional K V] (T : Module.End K V)
    {r : ℕ} (a : Fin r → K) (s : Fin r → ℕ) : Prop :=
  Function.Injective a → (∀ i, 0<s i) →
  minpoly K T=∏ i,(X-C (a i))^(s i) →
    let G := fun i => LinearMap.ker ((T-a i • 1)^(s i))
    (⨆ i,G i)=⊤ ∧ iSupIndep G ∧
      (∀ i x, x ∈ G i → T x ∈ G i) ∧
      (∀ i x, x ∈ G i → ((T-a i • 1)^(s i)) x=0)

end Algebra

section Jordan
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

structure JordanData (T : Module.End K V) where
  r : ℕ
  s : Fin r → ℕ
  a : Fin r → K
  positive : ∀ i, 0<s i
  b : Basis (Σ i : Fin r, Fin (s i)) K V
  action : ∀ i j, T (b ⟨i,j⟩) = a i • b ⟨i,j⟩ +
    (if j.val=0 then 0 else b ⟨i,⟨j.val-1,
      lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩⟩)

def NilpotentChainBasisGoal [FiniteDimensional K V] (N : Module.End K V) : Prop :=
  IsNilpotent N → ∃ J : JordanData N, ∀ i, J.a i=0


def JordanPolynomialGoal [DecidableEq K] (T : Module.End K V) [FiniteDimensional K V] : Prop :=
  ∀ (J : JordanData T) (a : K),
    Polynomial.rootMultiplicity a T.charpoly =
      (∑ i : Fin J.r, if J.a i=a then J.s i else 0) ∧
    Polynomial.rootMultiplicity a (minpoly K T) =
      (Finset.univ.sup (fun i : Fin J.r => if J.a i=a then J.s i else 0))

end Jordan

section ComplexJordan
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def ComplexJordanGoal (T : Module.End ℂ V) : Prop :=
  Nonempty (JordanData T) ∧ ∀ J J' : JordanData T,
    ∃ e : Fin J.r ≃ Fin J'.r, ∀ i, J.s i=J'.s (e i) ∧ J.a i=J'.a (e i)

def ComplexTriangularizationGoal (T : Module.End ℂ V) : Prop :=
  TriangularBasisGoal T

end ComplexJordan

section Inner
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

def CSFullEqualityGoal (x y : E) : Prop :=
  (‖inner 𝕜 x y‖=‖x‖*‖y‖) ↔ ¬ LinearIndependent 𝕜 (![x,y] : Fin 2 → E)

def UnitaryCriterionGoal (T : E →ₗ[𝕜] E) : Prop :=
  (T.adjoint.comp T=1 ∧ T.comp T.adjoint=1) ↔
    ∀ x y, inner 𝕜 (T x) (T y)=inner 𝕜 x y

def NormalShiftGoal (T : E →ₗ[𝕜] E) (a : 𝕜) : Prop :=
  IsStarNormal T → IsStarNormal (T-a • 1) ∧
    LinearMap.ker (T-a • 1)=LinearMap.ker (T.adjoint-star a • 1)

def GramMatrixGoal {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (b : Basis ι 𝕜 E) (c : Basis κ 𝕜 F) (T : E →ₗ[𝕜] F) : Prop :=
  let G : Matrix ι ι 𝕜 := fun i j => inner 𝕜 (b i) (b j)
  let H : Matrix κ κ 𝕜 := fun i j => inner 𝕜 (c i) (c j)
  let A := LinearMap.toMatrix b c T
  IsUnit G ∧ LinearMap.toMatrix c b T.adjoint=G⁻¹*A.conjTranspose*H

def OrthogonalEigenbasis (T : E →ₗ[𝕜] E) : Prop :=
  ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
    ∃ d : Fin (Module.finrank 𝕜 E) → 𝕜, ∀ i,T (b i)=d i • b i

def RealSpectralConverseGoal (T : E →ₗ[𝕜] E) : Prop :=
  T.IsSymmetric ↔ ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
    ∃ d : Fin (Module.finrank 𝕜 E) → ℝ, ∀ i,T (b i)=(d i : 𝕜) • b i

def OrthogonalSpectralSumGoal (T : E →ₗ[𝕜] E) : Prop :=
  OrthogonalEigenbasis T →
    ∃ (r : ℕ) (a : Fin r → 𝕜), Function.Injective a ∧
      (∀ i, Module.End.HasEigenvalue T (a i)) ∧
      (∀ x, T x=∑ i,a i • (Module.End.eigenspace T (a i)).starProjection x) ∧
      OrthogonalFamily 𝕜 (fun a => Module.End.eigenspace T a)
        (fun a => (Module.End.eigenspace T a).subtypeₗᵢ)

def PositiveEigenvaluesGoal (T : E →ₗ[𝕜] E) (h : T.IsSymmetric) : Prop :=
  (T.IsPositive ↔ ∀ i : Fin (Module.finrank 𝕜 E), 0≤h.eigenvalues rfl i) ∧
  ((∀ x : E, x≠0 → 0<RCLike.re (inner 𝕜 (T x) x)) ↔
    ∀ i : Fin (Module.finrank 𝕜 E), 0<h.eigenvalues rfl i)

def PositiveRootGoal (B : E →ₗ[𝕜] E) : Prop :=
  B.IsPositive → ∃! S : E →ₗ[𝕜] E, S.IsPositive ∧ S.comp S=B

def OperatorNormGoal (T : E →ₗ[𝕜] F) : Prop :=
  T≠0 → ‖T.toContinuousLinearMap‖=T.singularValues 0

def PolarGoal (T : E →ₗ[𝕜] F) (S : E →ₗ[𝕜] E) : Prop :=
  S.IsPositive → S.comp S=T.adjoint.comp T →
    ∃! Q : E →ₗ[𝕜] F, Q.comp S=T ∧
      (∀ x ∈ T.ker, Q x=0) ∧
      (∀ x ∈ T.kerᗮ, ‖Q x‖=‖x‖) ∧
      (∀ y ∈ T.range, ∃ x ∈ T.kerᗮ, Q x=y)

def LeastSquaresMinNormGoal (T : E →ₗ[𝕜] F) (b : F) : Prop :=
  ∃! x : E, T.adjoint (T x)=T.adjoint b ∧
    ∀ y : E, T.adjoint (T y)=T.adjoint b → ‖x‖≤‖y‖

noncomputable def FrobeniusSq {ι : Type*} [Fintype ι]
    (T : E →ₗ[𝕜] F) (v : OrthonormalBasis ι 𝕜 E) : ℝ :=
  ∑ i, ‖T (v i)‖^2

def FrobeniusGoal (T : E →ₗ[𝕜] F)
    (v w : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) : Prop :=
  FrobeniusSq T v = FrobeniusSq T w ∧
  FrobeniusSq T v = ∑ i : Fin (Module.finrank 𝕜 E), T.singularValues i ^ 2

-- Direct operator and Frobenius optimality, using the zero-based indexing
-- of Mathlib's singular values.
def EckartYoungGoal (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) (k : ℕ) : Prop :=
  (∀ i, T.adjoint (T (v i)) = (((T.singularValues i)^2 : ℝ) : 𝕜) • v i) →
  ∃ R : E →ₗ[𝕜] F, Module.finrank 𝕜 R.range ≤ k ∧
    (∀ x, R x=∑ i : Fin (Module.finrank 𝕜 E),
      if i.val<k then inner 𝕜 (v i) x • T (v i) else 0) ∧
    (∀ B : E →ₗ[𝕜] F, Module.finrank 𝕜 B.range ≤ k →
      ‖(T-R).toContinuousLinearMap‖≤‖(T-B).toContinuousLinearMap‖ ∧
      FrobeniusSq (T-R) v ≤ FrobeniusSq (T-B) v) ∧
    (k < Module.finrank 𝕜 T.range →
      ‖(T-R).toContinuousLinearMap‖=T.singularValues k ∧
      FrobeniusSq (T-R) v =
        ∑ i : Fin (Module.finrank 𝕜 E), if k ≤ i.val then T.singularValues i ^ 2 else 0) ∧
    (Module.finrank 𝕜 T.range ≤ k → R=T)

def UnitaryBasisGoal (T : E →ₗ[𝕜] E) : Prop :=
  (T.adjoint.comp T=1 ∧ T.comp T.adjoint=1) ↔
    ∃ b c : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
      ∀ i, T (b i)=c i

def PolarUnitaryGoal (T S Q : E →ₗ[𝕜] E) : Prop :=
  Function.Bijective T → Q.comp S=T → S.IsPositive →
    S.comp S=T.adjoint.comp T → (∀ x, ‖Q x‖=‖x‖) →
    Q.adjoint.comp Q=1 ∧ Q.comp Q.adjoint=1

def LeastSquaresSVDFormulaGoal (T : E →ₗ[𝕜] F) (b : F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (u : OrthonormalBasis (Fin (Module.finrank 𝕜 F)) 𝕜 F) : Prop :=
  (∀ i j, (i : Fin (Module.finrank 𝕜 E)).val=(j : Fin (Module.finrank 𝕜 F)).val →
      i.val < Module.finrank 𝕜 T.range → T (v i)=(T.singularValues i : 𝕜) • u j) →
  (∀ i : Fin (Module.finrank 𝕜 E), Module.finrank 𝕜 T.range ≤ i.val → T (v i)=0) →
  ∀ hr : Module.finrank 𝕜 T.range ≤ Module.finrank 𝕜 F,
    let x₀ : E := ∑ i : Fin (Module.finrank 𝕜 E),
      if hi : i.val < Module.finrank 𝕜 T.range then
        (inner 𝕜 (u ⟨i.val,hi.trans_le hr⟩) b / (T.singularValues i : 𝕜)) • v i
      else 0
    T.adjoint (T x₀)=T.adjoint b ∧
      ∀ y, T.adjoint (T y)=T.adjoint b → ‖x₀‖≤‖y‖

def FrobeniusNormAxiomsGoal
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) : Prop :=
  let N := fun T : E →ₗ[𝕜] F => Real.sqrt (FrobeniusSq T v)
  (∀ T, 0 ≤ N T) ∧ (∀ T, N T=0 ↔ T=0) ∧
    (∀ (a : 𝕜) T, N (a • T)=‖a‖*N T) ∧
    (∀ T R, N (T+R)≤N T+N R)

end Inner

section RealPrincipal
variable {n : Type*} [Fintype n] [DecidableEq n]

def PrincipalAxesGoal (A : Matrix n n ℝ) : Prop :=
  A.transpose=A → ∃ (Q : Matrix n n ℝ) (d : n → ℝ),
    Q.transpose*Q=1 ∧ Q*Q.transpose=1 ∧
    Q.transpose*A*Q=Matrix.diagonal d ∧
    (∀ y : n → ℝ,
      dotProduct (Matrix.mulVec Q y) (Matrix.mulVec A (Matrix.mulVec Q y)) =
        ∑ i,d i*(y i)^2) ∧
    ((∀ x : n → ℝ,x≠0 → 0<dotProduct x (Matrix.mulVec A x)) ↔ ∀ i,0<d i)

end RealPrincipal

section ComplexNormal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
def ComplexNormalSpectralGoal (T : E →ₗ[ℂ] E) : Prop :=
  IsStarNormal T ↔ OrthogonalEigenbasis T
end ComplexNormal

end Pending


section LeastSquaresCompletion
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem normal_solution_difference (T : E →ₗ[𝕜] F) (b : F) (x y : E)
    (hx : T.adjoint (T x)=T.adjoint b) :
    T.adjoint (T y)=T.adjoint b ↔ y-x ∈ T.ker := by
  rw [← T.ker_adjoint_comp_self,LinearMap.mem_ker,LinearMap.comp_apply,map_sub,map_sub,
    hx,sub_eq_zero]

theorem least_squares_unique_minimum_norm (T : E →ₗ[𝕜] F) (b : F) :
    Pending.LeastSquaresMinNormGoal T b := by
  obtain ⟨x,hx⟩ := normal_equation_exists T b
  let p := T.ker.starProjection x
  let z := x-p
  have hp : p ∈ T.ker := T.ker.starProjection_apply_mem x
  have hz : T.adjoint (T z)=T.adjoint b := by
    apply (normal_solution_difference T b x z hx).mpr
    have he : z-x = -p := by dsimp [z]; abel
    rw [he]
    exact T.ker.neg_mem hp
  have ho : z ∈ T.kerᗮ := T.ker.sub_starProjection_mem_orthogonal x
  have hh : ∀ y : E, T.adjoint (T y)=T.adjoint b → ‖y‖^2=‖y-z‖^2+‖z‖^2 := by
    intro y hy
    have hd := (normal_solution_difference T b z y hz).mp hy
    have he := pythagoras (y-z) z (ho (y-z) hd)
    simpa only [sub_add_cancel] using he
  refine ⟨z,⟨hz,?_⟩,?_⟩
  · intro y hy
    nlinarith [hh y hy,norm_nonneg z,norm_nonneg y,sq_nonneg ‖y-z‖]
  · intro y hy
    have hle := hy.2 z hz
    have hsq := mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (norm_nonneg z) (norm_nonneg y))
    have he : ‖y-z‖=0 := by nlinarith [hh y hy.1,sq_nonneg ‖y-z‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp he)

end LeastSquaresCompletion


section AlgebraCompletion
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem minimal_polynomial_unique [FiniteDimensional K V] (T : Module.End K V) :
    Pending.MinimalPolynomialUniqueGoal T := by
  refine ⟨minpoly K T,⟨minpoly_monic T,minpoly_annihilates T,?_⟩,?_⟩
  · intro q hq hq0
    exact minpoly_minimal T q hq hq0
  · intro p hp
    exact minpoly.unique K T hp.1 hp.2.1 hp.2.2

theorem invariant_polynomial_full (T : Module.End K V) (U : Submodule K V) :
    Pending.InvariantPolynomialGoal T U := by
  intro h p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x hx
    rw [map_add, LinearMap.add_apply]
    exact U.add_mem (hp x hx) (hq x hx)
  | monomial n a =>
    intro x hx
    have hn : ∀ k : ℕ, (T^k) x ∈ U := by
      intro k
      induction k with
      | zero => simpa using hx
      | succ k ih =>
        rw [pow_succ']
        exact h _ ih
    rw [Polynomial.aeval_monomial]
    change a • ((T^n) x) ∈ U
    exact U.smul_mem a (hn n)

end AlgebraCompletion

section SpectralCompletion
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem selfadjoint_spectral_equivalence (T : E →ₗ[𝕜] E) :
    Pending.RealSpectralConverseGoal T := by
  constructor
  · exact selfadjoint_orthonormal_eigenbasis T
  · rintro ⟨b,d,hd⟩
    have h : T = T.adjoint := by
      apply (LinearMap.eq_adjoint_iff_basis b.toBasis b.toBasis T T).mpr
      intro i j
      change inner 𝕜 (T (b i)) (b j) = inner 𝕜 (b i) (T (b j))
      rw [hd i,hd j,inner_smul_left,inner_smul_right]
      classical
      rw [orthonormal_iff_ite.mp b.orthonormal i j]
      by_cases hij : i=j
      · subst j
        simp [RCLike.conj_ofReal]
      · simp [hij]
    exact (LinearMap.eq_adjoint_iff T T).mp h

-- Double application of Parseval, without assuming basis independence.
theorem frobenius_adjoint_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : E →ₗ[𝕜] F) (v : OrthonormalBasis ι 𝕜 E)
    (u : OrthonormalBasis κ 𝕜 F) :
    (∑ i, ‖T (v i)‖^2) = ∑ j, ‖T.adjoint (u j)‖^2 := by
  calc
    (∑ i, ‖T (v i)‖^2) = ∑ i, ∑ j, ‖inner 𝕜 (u j) (T (v i))‖^2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact (u.sum_sq_norm_inner_right (T (v i))).symm
    _ = ∑ j, ∑ i, ‖inner 𝕜 (T.adjoint (u j)) (v i)‖^2 := by
      simp_rw [← LinearMap.adjoint_inner_left]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact v.sum_sq_norm_inner_left (T.adjoint (u j))

theorem frobenius_basis_independent {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : E →ₗ[𝕜] F) (v : OrthonormalBasis ι 𝕜 E)
    (w : OrthonormalBasis κ 𝕜 E) :
    Pending.FrobeniusSq T v = Pending.FrobeniusSq T w := by
  obtain ⟨s,u,_⟩ := exists_orthonormalBasis (𝕜 := 𝕜) (E := F)
  unfold Pending.FrobeniusSq
  exact (frobenius_adjoint_sum T v u).trans (frobenius_adjoint_sum T w u).symm

theorem frobenius_singular_values (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) :
    Pending.FrobeniusSq T v = ∑ i : Fin (Module.finrank 𝕜 E), T.singularValues i ^ 2 := by
  obtain ⟨w,u,hw,hz⟩ := svd_full_basis T
  rw [frobenius_basis_independent T v w]
  unfold Pending.FrobeniusSq
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < Module.finrank 𝕜 T.range
  · let j : Fin (Module.finrank 𝕜 F) := ⟨i.val,hi.trans_le T.range.finrank_le⟩
    rw [hw i j rfl hi,norm_smul,u.orthonormal.norm_eq_one,mul_one,
      RCLike.norm_ofReal,abs_of_nonneg (T.singularValues_nonneg i)]
  · have hle := Nat.le_of_not_gt hi
    rw [hz i hle,T.singularValues_eq_zero_iff_le_finrank_range.mpr hle]
    simp

theorem frobenius_full (T : E →ₗ[𝕜] F)
    (v w : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) :
    Pending.FrobeniusGoal T v w :=
  ⟨frobenius_basis_independent T v w,frobenius_singular_values T v⟩

end SpectralCompletion


section FurtherCompletion007
variable {K : Type*} [Field K]

theorem polynomial_division_unique_full (f g : K[X]) :
    Pending.DivisionUniqueGoal f g := by
  intro hg
  obtain ⟨a,b,hab,hb⟩ := polynomial_division f g hg
  refine ⟨(a,b),⟨hab,hb⟩,?_⟩
  rintro ⟨c,d⟩ ⟨hcd,hd⟩
  change f=c*g+d at hcd
  change d=0 ∨ d.degree<g.degree at hd
  have hb' : b.degree < g.degree := by
    rcases hb with h | h
    · rw [h,Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hg)
    · exact h
  have hd' : d.degree < g.degree := by
    rcases hd with h | h
    · rw [h,Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hg)
    · exact h
  have hdiff : (c-a)*g=b-d := by
    linear_combination hab-hcd
  have hca : c=a := by
    by_contra hne
    have hneq : c-a ≠ 0 := sub_ne_zero.mpr hne
    have hlt : (b-d).degree < g.degree :=
      (Polynomial.degree_sub_le b d).trans_lt (max_lt_iff.mpr ⟨hb',hd'⟩)
    have hle : g.degree ≤ ((c-a)*g).degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hneq, Polynomial.degree_eq_natDegree hg]
      exact_mod_cast (Nat.le_add_left g.natDegree (c-a).natDegree)
    rw [hdiff] at hle
    exact (not_lt_of_ge hle) hlt
  subst c
  have hdb : d=b := by
    rw [hab] at hcd
    exact (add_left_cancel hcd).symm
  simp [hdb]

end FurtherCompletion007

section InnerCompletion007
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem unitary_criterion_full (T : E →ₗ[𝕜] E) :
    Pending.UnitaryCriterionGoal T := by
  constructor
  · rintro ⟨h,_⟩ x y
    rw [adjoint_relation T x (T y)]
    have hy := LinearMap.congr_fun h y
    change T.adjoint (T y)=y at hy
    rw [hy]
  · intro h
    have hi : ∀ x y, inner 𝕜 x (T.adjoint (T y))=inner 𝕜 x y := by
      intro x y
      rw [← adjoint_relation T x (T y),h]
    have hl : T.adjoint.comp T=1 := by
      apply LinearMap.ext
      intro y
      change T.adjoint (T y)=y
      have hz : inner 𝕜 (T.adjoint (T y)-y) (T.adjoint (T y)-y)=0 := by
        rw [inner_sub_right,hi,sub_self]
      exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := 𝕜)).mp hz)
    have hleft : Function.LeftInverse T.adjoint T := fun x => LinearMap.congr_fun hl x
    have hs := (LinearMap.injective_iff_surjective (f := T)).mp hleft.injective
    refine ⟨hl,?_⟩
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hs y
    change T (T.adjoint (T x))=T x
    rw [hleft x]

-- Squared norm from a complete singular right basis.
theorem singular_weighted_norm (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (h : ∀ i, T.adjoint (T (v i)) = (((T.singularValues i)^2 : ℝ) : 𝕜) • v i)
    (x : E) :
    ‖T x‖^2 = ∑ i : Fin (Module.finrank 𝕜 E), T.singularValues i ^ 2 * ‖inner 𝕜 (v i) x‖^2 := by
  have hAx : T.adjoint (T x) =
      ∑ i : Fin (Module.finrank 𝕜 E), inner 𝕜 (v i) x • ((((T.singularValues i)^2 : ℝ) : 𝕜) • v i) := by
    let A := T.adjoint.comp T
    change A x = _
    calc
      A x = A (∑ i : Fin (Module.finrank 𝕜 E), inner 𝕜 (v i) x • v i) := congrArg A (v.sum_repr' x).symm
      _ = _ := by simp only [map_sum,map_smul,A,LinearMap.comp_apply,h]
  have he : ((‖T x‖^2 : ℝ) : 𝕜) =
      ∑ i : Fin (Module.finrank 𝕜 E), (((T.singularValues i ^ 2 * ‖inner 𝕜 (v i) x‖^2 : ℝ)) : 𝕜) := by
    calc
      ((‖T x‖^2 : ℝ) : 𝕜) = inner 𝕜 (T x) (T x) := by rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
      _ = inner 𝕜 x (T.adjoint (T x)) := adjoint_relation T x (T x)
      _ = _ := by
        rw [hAx,inner_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [inner_smul_right,inner_smul_right,← inner_conj_symm x (v i)]
        change inner 𝕜 (v i) x * (↑(T.singularValues i ^ 2) * star (inner 𝕜 (v i) x)) = _
        rw [mul_left_comm, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_mul]
  exact_mod_cast he

theorem operator_norm_max_singular (T : E →ₗ[𝕜] F) :
    Pending.OperatorNormGoal T := by
  intro hT
  obtain ⟨v,hv⟩ := svd_right_basis T
  have hr : 0 < Module.finrank 𝕜 E := by
    by_contra! h
    have hzero : Module.finrank 𝕜 E=0 := by omega
    have : Subsingleton E := Module.finrank_zero_iff.mp hzero
    apply hT
    ext x
    have hx : x=0 := Subsingleton.elim _ _
    simp [hx]
  let i : Fin (Module.finrank 𝕜 E) := ⟨0,hr⟩
  have h0 : 0 ≤ T.singularValues 0 := T.singularValues_nonneg 0
  apply le_antisymm
  · apply T.toContinuousLinearMap.opNorm_le_bound h0
    intro x
    change ‖T x‖ ≤ T.singularValues 0 * ‖x‖
    have hs : ‖T x‖^2 ≤ (T.singularValues 0 * ‖x‖)^2 := by
      rw [singular_weighted_norm T v hv x,mul_pow,← v.sum_sq_norm_inner_right x,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hh := T.singularValues_antitone (Nat.zero_le j.val)
      have hsq : T.singularValues j ^ 2 ≤ T.singularValues 0 ^ 2 := by
        nlinarith [T.singularValues_nonneg j,mul_nonneg (sub_nonneg.mpr hh)
          (add_nonneg h0 (T.singularValues_nonneg j))]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    nlinarith [norm_nonneg (T x),mul_nonneg h0 (norm_nonneg x)]
  · have hnorm : ‖T (v i)‖=T.singularValues 0 := by
      have he := adjoint_relation T (v i) (T (v i))
      rw [hv i,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
        v.orthonormal.norm_eq_one] at he
      have he' : ‖T (v i)‖^2=T.singularValues 0 ^ 2 := by
        simpa [i, RCLike.ofReal_pow] using congrArg RCLike.re he
      nlinarith [norm_nonneg (T (v i))]
    have hb := T.toContinuousLinearMap.le_opNorm (v i)
    change ‖T (v i)‖ ≤ ‖T.toContinuousLinearMap‖ * ‖v i‖ at hb
    simpa [hnorm,v.orthonormal.norm_eq_one] using hb

end InnerCompletion007


section FurtherCompletion008
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem polar_unitary_full (T S Q : E →ₗ[𝕜] E) :
    Pending.PolarUnitaryGoal T S Q := by
  intro _ _ _ _ hQ
  exact (unitary_criterion_full Q).mpr ((LinearMap.norm_map_iff_inner_map_map Q).mp hQ)

-- Real quadratic form expressed in an orthonormal eigenbasis.
theorem symmetric_quadratic_form (T : E →ₗ[𝕜] E) (h : T.IsSymmetric) (x : E) :
    RCLike.re (inner 𝕜 (T x) x) =
      ∑ i : Fin (Module.finrank 𝕜 E),
        h.eigenvalues rfl i * ‖inner 𝕜 (h.eigenvectorBasis rfl i) x‖^2 := by
  let v := h.eigenvectorBasis rfl
  let d := h.eigenvalues rfl
  have he : T x = ∑ i : Fin (Module.finrank 𝕜 E),
      inner 𝕜 (v i) x • ((d i : 𝕜) • v i) := by
    calc
      T x = T (∑ i : Fin (Module.finrank 𝕜 E), inner 𝕜 (v i) x • v i) :=
        congrArg T (v.sum_repr' x).symm
      _ = _ := by simp only [map_sum,map_smul,v,d,h.apply_eigenvectorBasis]
  change RCLike.re (inner 𝕜 (T x) x) = _
  rw [he,sum_inner,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change RCLike.re (inner 𝕜 (inner 𝕜 (v i) x • ((d i : 𝕜) • v i)) x) =
    d i * ‖inner 𝕜 (v i) x‖^2
  rw [inner_smul_left,inner_smul_left,RCLike.conj_ofReal]
  rw [mul_left_comm,RCLike.conj_mul,RCLike.re_ofReal_mul,RCLike.re_ofReal_pow]

theorem positive_eigenvalues_equivalence (T : E →ₗ[𝕜] E) (h : T.IsSymmetric) :
    Pending.PositiveEigenvaluesGoal T h := by
  constructor
  · constructor
    · intro hp i
      exact hp.nonneg_eigenvalues rfl i
    · intro hd
      refine ⟨h,fun x => ?_⟩
      rw [symmetric_quadratic_form T h x]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hd i) (sq_nonneg _))
  · constructor
    · intro hp i
      let v := h.eigenvectorBasis rfl
      have hn : ‖v i‖=1 := v.norm_eq_one i
      have hv : v i ≠ 0 := by
        intro hz
        simp [hz] at hn
      have he := hp (v i) hv
      change 0 < RCLike.re (inner 𝕜 (T (v i)) (v i)) at he
      rw [show T (v i)=(h.eigenvalues rfl i : 𝕜) • v i from h.apply_eigenvectorBasis rfl i,
        inner_smul_left,RCLike.conj_ofReal,inner_self_eq_norm_sq_to_K,hn] at he
      simpa only [RCLike.ofReal_one,one_pow,mul_one,RCLike.ofReal_re] using he
    · intro hd x hx
      rw [symmetric_quadratic_form T h x]
      let v := h.eigenvectorBasis rfl
      have hsome : ∃ i, inner 𝕜 (v i) x ≠ 0 := by
        by_contra! hz
        apply hx
        rw [← v.sum_repr' x]
        simp [hz]
      obtain ⟨i,hi⟩ := hsome
      exact Finset.sum_pos' (fun j _ => mul_nonneg (le_of_lt (hd j)) (sq_nonneg _))
        ⟨i,Finset.mem_univ _,mul_pos (hd i) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi))⟩

end FurtherCompletion008


section PolarCompletion009
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

-- The positive square root has the same kernel and pointwise norm as T.
theorem polar_square_kernel (T : E →ₗ[𝕜] F) (S : E →ₗ[𝕜] E)
    (hS : S.IsPositive) (hEq : S.comp S=T.adjoint.comp T) :
    S.ker=T.ker := by
  have hs : S.adjoint.comp S=T.adjoint.comp T := by rw [hS.adjoint_eq,hEq]
  rw [← adjoint_square_kernel S,hs,adjoint_square_kernel T]

theorem polar_square_norm (T : E →ₗ[𝕜] F) (S : E →ₗ[𝕜] E)
    (hS : S.IsPositive) (hEq : S.comp S=T.adjoint.comp T) (x : E) :
    ‖S x‖=‖T x‖ := by
  have hs : S.adjoint.comp S=T.adjoint.comp T := by rw [hS.adjoint_eq,hEq]
  have he := congrArg (fun A : E →ₗ[𝕜] E => inner 𝕜 x (A x)) hs
  change inner 𝕜 x (S.adjoint (S x)) = inner 𝕜 x (T.adjoint (T x)) at he
  rw [← adjoint_relation S x (S x),← adjoint_relation T x (T x)] at he
  have hr := congrArg RCLike.re he
  simp only [inner_self_eq_norm_sq_to_K,RCLike.re_ofReal_pow] at hr
  nlinarith [norm_nonneg (S x),norm_nonneg (T x)]

-- For a given positive square root, construct the canonical partial isometry
-- using the quotient by its kernel and extend by orthogonal projection.
theorem polar_decomposition_given_root (T : E →ₗ[𝕜] F) (S : E →ₗ[𝕜] E) :
    Pending.PolarGoal T S := by
  intro hS hEq
  have hk := polar_square_kernel T S hS hEq
  have hr : S.range=T.kerᗮ := by
    calc
      S.range=S.adjoint.range := by rw [hS.adjoint_eq]
      _=S.kerᗮ := adjoint_range_kernel S
      _=T.kerᗮ := by rw [hk]
  let L := S.ker.liftQ T (le_of_eq hk)
  let R := L.comp S.quotKerEquivRange.symm.toLinearMap
  let Q := R.comp S.range.orthogonalProjectionOnto.toLinearMap
  have hQS : ∀ x, Q (S x)=T x := by
    intro x
    have hx : S x ∈ S.range := ⟨x,rfl⟩
    have hp : S.range.orthogonalProjectionOnto (S x)=⟨S x,hx⟩ := by
      apply Subtype.ext
      exact S.range.starProjection_eq_self_iff.mpr hx
    change L (S.quotKerEquivRange.symm (S.range.orthogonalProjectionOnto (S x)))=T x
    rw [hp,S.quotKerEquivRange_symm_apply_image]
    rfl
  have hQker : ∀ x ∈ T.ker, Q x=0 := by
    intro x hx
    have ho : x ∈ S.rangeᗮ := by
      rw [hr]
      exact T.ker.le_orthogonal_orthogonal hx
    change R (S.range.orthogonalProjectionOnto x)=0
    rw [S.range.orthogonalProjectionOnto_eq_zero_iff.mpr ho,map_zero]
  refine ⟨Q,⟨?_,hQker,?_,?_⟩,?_⟩
  · apply LinearMap.ext
    exact hQS
  · intro x hx
    have hmem : x ∈ S.range := hr.symm ▸ hx
    obtain ⟨z,rfl⟩ := hmem
    rw [hQS]
    exact (polar_square_norm T S hS hEq z).symm
  · intro y hy
    obtain ⟨x,rfl⟩ := hy
    refine ⟨S x,?_,hQS x⟩
    rw [← hr]
    exact ⟨x,rfl⟩
  · intro Q' hQ'
    apply LinearMap.ext
    intro x
    let p := T.ker.starProjection x
    have hp : p ∈ T.ker := T.ker.starProjection_apply_mem x
    have hrem : x-p ∈ S.range := by
      rw [hr]
      exact projection_residual T.ker x
    obtain ⟨z,hz⟩ := hrem
    have he : Q' (x-p)=Q (x-p) := by
      rw [← hz,hQS]
      exact LinearMap.congr_fun hQ'.1 z
    have hsum : p+(x-p)=x := by abel
    calc
      Q' x=Q' p+Q' (x-p) := by rw [← map_add,hsum]
      _=Q p+Q (x-p) := by rw [hQ'.2.1 p hp,hQker p hp,he]
      _=Q x := by rw [← map_add,hsum]

end PolarCompletion009


section RootCompletion010
open scoped ComplexOrder MatrixOrder
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

-- Transport existence and uniqueness of the positive matrix square root
-- through an orthonormal coordinate algebra equivalence.
theorem positive_operator_square_root (B : E →ₗ[𝕜] E) :
    Pending.PositiveRootGoal B := by
  intro hB
  let b := stdOrthonormalBasis 𝕜 E
  let e := LinearMap.toMatrixAlgEquiv b.toBasis
  have hpos (A : E →ₗ[𝕜] E) : (e A).PosSemidef ↔ A.IsPositive :=
    LinearMap.posSemidef_toMatrix_iff b
  obtain ⟨M,hM,huniq⟩ := positive_matrix_square_root (e B) ((hpos B).mpr hB)
  let S := e.symm M
  have hSM : e S=M := e.apply_symm_apply M
  have hSpos : S.IsPositive := (hpos S).mp (hSM.symm ▸ hM.1)
  have hSq : S.comp S=B := by
    apply e.injective
    change e (S*S)=e B
    rw [map_mul,hSM,← pow_two]
    exact hM.2
  refine ⟨S,⟨hSpos,hSq⟩,?_⟩
  intro R hR
  apply e.injective
  rw [hSM]
  apply huniq
  refine ⟨(hpos R).mpr hR.1,?_⟩
  rw [pow_two,← map_mul]
  exact congrArg e hR.2

-- Unique ordered pair (positive factor, canonical partial isometry).
theorem polar_decomposition_full (T : E →ₗ[𝕜] F) :
    ∃! SQ : (E →ₗ[𝕜] E) × (E →ₗ[𝕜] F),
      SQ.1.IsPositive ∧ SQ.1.comp SQ.1=T.adjoint.comp T ∧
      SQ.2.comp SQ.1=T ∧
      (∀ x ∈ T.ker, SQ.2 x=0) ∧
      (∀ x ∈ T.kerᗮ, ‖SQ.2 x‖=‖x‖) ∧
      (∀ y ∈ T.range, ∃ x ∈ T.kerᗮ, SQ.2 x=y) := by
  obtain ⟨S,hS,hSun⟩ := positive_operator_square_root (T.adjoint.comp T) (gram_positive T)
  obtain ⟨Q,hQ,hQun⟩ := polar_decomposition_given_root T S hS.1 hS.2
  refine ⟨(S,Q),⟨hS.1,hS.2,hQ⟩,?_⟩
  rintro ⟨S',Q'⟩ h
  change S'.IsPositive ∧ S'.comp S'=T.adjoint.comp T ∧ _ at h
  have he : S'=S := hSun S' ⟨h.1,h.2.1⟩
  subst S'
  exact Prod.ext rfl (hQun Q' h.2.2)

theorem polar_bijective_unitary (T S Q : E →ₗ[𝕜] E)
    (hT : Function.Bijective T) (hQ : Q.comp S=T)
    (hS : S.IsPositive) (hSq : S.comp S=T.adjoint.comp T)
    (hiso : ∀ x ∈ T.kerᗮ, ‖Q x‖=‖x‖) :
    Q.adjoint.comp Q=1 ∧ Q.comp Q.adjoint=1 := by
  have hk : T.ker=⊥ := LinearMap.ker_eq_bot.mpr hT.1
  apply polar_unitary_full T S Q hT hQ hS hSq
  intro x
  apply hiso
  rw [hk,Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

end RootCompletion010


section NormalCompletion011
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

theorem normal_kernel_adjoint (T : E →ₗ[𝕜] E) (h : IsStarNormal T) :
    T.ker=T.adjoint.ker := by
  have hc : T.adjoint.comp T=T.comp T.adjoint := h.star_comm_self
  have ha : (T.comp T.adjoint).ker=T.adjoint.ker := by
    simpa only [adjoint_involutive] using adjoint_square_kernel T.adjoint
  calc
    T.ker=(T.adjoint.comp T).ker := (adjoint_square_kernel T).symm
    _=(T.comp T.adjoint).ker := by rw [hc]
    _=T.adjoint.ker := ha

theorem normal_shift_full (T : E →ₗ[𝕜] E) (a : 𝕜) :
    Pending.NormalShiftGoal T a := by
  intro h
  let : IsStarNormal T := h
  let : IsStarNormal (a • (1 : E →ₗ[𝕜] E)) := by
    constructor
    change star (a • (1 : E →ₗ[𝕜] E)) * (a • 1) =
      (a • 1) * star (a • (1 : E →ₗ[𝕜] E))
    simp only [star_smul,star_one,mul_smul_comm,mul_one,smul_smul]
    rw [mul_comm (star a) a]
  have hc : Commute T (star (a • (1 : E →ₗ[𝕜] E))) := by
    change T * star (a • (1 : E →ₗ[𝕜] E)) = star (a • (1 : E →ₗ[𝕜] E)) * T
    simp only [star_smul,star_one,smul_mul_assoc,mul_smul_comm,mul_one,one_mul]
  have hn := hc.isStarNormal_sub
  refine ⟨hn,?_⟩
  have he := normal_kernel_adjoint (T-a • 1) hn
  have hadj : (T-a • 1).adjoint=T.adjoint-star a • 1 := by
    change star (T-a • (1 : E →ₗ[𝕜] E)) = star T-star a • 1
    rw [star_sub,star_smul,star_one]
  rwa [hadj] at he

theorem normal_eigenvector_adjoint (T : E →ₗ[𝕜] E) (h : IsStarNormal T)
    (a : 𝕜) (x : E) (hx : T x=a • x) :
    T.adjoint x=star a • x := by
  have hk := (normal_shift_full T a h).2
  have hm : x ∈ (T-a • 1).ker := by
    change T x-a • x=0
    rw [hx,sub_self]
  rw [hk] at hm
  change T.adjoint x-star a • x=0 at hm
  exact sub_eq_zero.mp hm

theorem normal_distinct_eigenvectors_orthogonal (T : E →ₗ[𝕜] E)
    (h : IsStarNormal T) (a b : 𝕜) (hab : a ≠ b) (x y : E)
    (hx : T x=a • x) (hy : T y=b • y) : inner 𝕜 x y=0 := by
  have hy' := normal_eigenvector_adjoint T h b y hy
  have he := adjoint_relation T x y
  rw [hx,hy',inner_smul_left,inner_smul_right] at he
  have hs : star a ≠ star b := fun h' => hab (star_injective h')
  have hz : (star a-star b)*inner 𝕜 x y=0 := by
    rw [sub_mul]
    exact sub_eq_zero.mpr he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs)

end NormalCompletion011


section NormalSpectralCompletion012
open Module.End
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

theorem normal_orthogonal_eigenspaces (T : E →ₗ[𝕜] E) (h : IsStarNormal T) :
    OrthogonalFamily 𝕜 (fun a => Module.End.eigenspace T a) (fun a => (Module.End.eigenspace T a).subtypeₗᵢ) := by
  rintro a b hab ⟨x,hx⟩ ⟨y,hy⟩
  exact normal_distinct_eigenvectors_orthogonal T h a b hab x y
    (mem_eigenspace_iff.mp hx) (mem_eigenspace_iff.mp hy)

theorem normal_orthogonal_complement_invariant (T : E →ₗ[𝕜] E)
    (h : IsStarNormal T) (a : 𝕜) (v : E) (hv : v ∈ (Module.End.eigenspace T a)ᗮ) :
    T v ∈ (Module.End.eigenspace T a)ᗮ := by
  intro w hw
  have he := normal_eigenvector_adjoint T h a w (mem_eigenspace_iff.mp hw)
  rw [← LinearMap.adjoint_inner_left,he,inner_smul_left,hv w hw,mul_zero]

-- The following complement/direct-sum argument follows the structure of
-- Mathlib/Analysis/InnerProductSpace/Spectrum.lean (Heather Macbeth,
-- Apache-2.0), replacing symmetry by normality and using algebraic closure.
theorem complex_normal_eigenspaces_span {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (T : H →ₗ[ℂ] H) (h : IsStarNormal T) :
    (⨆ a : ℂ,Module.End.eigenspace T a)ᗮ=⊥ := by
  let U : Submodule ℂ H := (⨆ a : ℂ,Module.End.eigenspace T a)ᗮ
  have hU : ∀ x ∈ U,T x ∈ U := by
    intro x hx
    change x ∈ (⨆ a : ℂ,Module.End.eigenspace T a)ᗮ at hx
    change T x ∈ (⨆ a : ℂ,Module.End.eigenspace T a)ᗮ
    rw [← Submodule.iInf_orthogonal] at hx ⊢
    rw [Submodule.mem_iInf] at hx ⊢
    intro a
    exact normal_orthogonal_complement_invariant T h a x (hx a)
  change U=⊥
  by_cases hn : Nontrivial U
  · let := hn
    obtain ⟨a,ha⟩ := eigenvalue_exists_complex (T.restrict hU)
    have hd : Disjoint (Module.End.eigenspace T a) U :=
      ((Submodule.isOrtho_orthogonal_right (⨆ b : ℂ,Module.End.eigenspace T b)).mono_left
        (le_iSup (Module.End.eigenspace T) a)).disjoint
    have hb := Module.End.eigenspace_restrict_eq_bot hU hd
    exact False.elim ((hasEigenvalue_iff.mp ha) hb)
  · have := not_nontrivial_iff_subsingleton.mp hn
    exact Submodule.eq_bot_of_subsingleton

theorem complex_normal_eigenbasis_exists {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (T : H →ₗ[ℂ] H) (h : IsStarNormal T) :
    Pending.OrthogonalEigenbasis T := by
  classical
  have hf : OrthogonalFamily ℂ (fun a : Eigenvalues T => Module.End.eigenspace T a)
      (fun a => (Module.End.eigenspace T a).subtypeₗᵢ) :=
    (normal_orthogonal_eigenspaces T h).comp Subtype.coe_injective
  have hb : (⨆ a : Eigenvalues T,Module.End.eigenspace T a)ᗮ=⊥ := by
    change (⨆ a : {a : ℂ // Module.End.eigenspace T a ≠ ⊥},Module.End.eigenspace T a)ᗮ=⊥
    rw [iSup_ne_bot_subtype]
    exact complex_normal_eigenspaces_span T h
  have hi : DirectSum.IsInternal (fun a : Eigenvalues T => Module.End.eigenspace T a) :=
    hf.isInternal_iff.mpr hb
  refine ⟨hi.subordinateOrthonormalBasis rfl hf,
    fun i => (hi.subordinateOrthonormalBasisIndex rfl i hf).val,?_⟩
  intro i
  exact mem_eigenspace_iff.mp (hi.subordinateOrthonormalBasis_subordinate rfl i hf)

theorem orthonormal_eigenbasis_adjoint (T : E →ₗ[𝕜] E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 E)
    (d : ι → 𝕜) (h : ∀ i,T (b i)=d i • b i) (i : ι) :
    T.adjoint (b i)=star (d i) • b i := by
  classical
  apply b.toBasis.repr.injective
  ext j
  simp only [OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply]
  rw [LinearMap.adjoint_inner_right,h j,inner_smul_left,inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal j i]
  by_cases hij : j=i
  · subst j
    simp
  · simp [hij]

theorem orthonormal_eigenbasis_implies_normal (T : E →ₗ[𝕜] E)
    (h : Pending.OrthogonalEigenbasis T) : IsStarNormal T := by
  obtain ⟨b,d,hd⟩ := h
  have ha := orthonormal_eigenbasis_adjoint T b d hd
  constructor
  change T.adjoint.comp T=T.comp T.adjoint
  apply b.toBasis.ext
  intro i
  change T.adjoint (T (b i))=T (T.adjoint (b i))
  rw [hd i,ha i,map_smul,map_smul,ha i,hd i,smul_smul,smul_smul,mul_comm (d i)]

theorem complex_normal_spectral_full {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (T : H →ₗ[ℂ] H) : Pending.ComplexNormalSpectralGoal T :=
  ⟨complex_normal_eigenbasis_exists T,orthonormal_eigenbasis_implies_normal T⟩

end NormalSpectralCompletion012


section RankApproximation015
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

noncomputable def truncateOperator (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) (k : ℕ) :
    E →ₗ[𝕜] F :=
  v.toBasis.constr 𝕜 (fun i => if i.val < k then T (v i) else 0)

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
theorem truncate_on_basis (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) (k : ℕ)
    (i : Fin (Module.finrank 𝕜 E)) :
    truncateOperator T v k (v i) = if i.val < k then T (v i) else 0 := by
  exact v.toBasis.constr_basis _ _ _

theorem truncate_formula (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) (k : ℕ) (x : E) :
    truncateOperator T v k x = ∑ i : Fin (Module.finrank 𝕜 E),
      if i.val < k then inner 𝕜 (v i) x • T (v i) else 0 := by
  calc
    truncateOperator T v k x =
        truncateOperator T v k (∑ i, inner 𝕜 (v i) x • v i) :=
      congrArg (truncateOperator T v k) (v.sum_repr' x).symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,truncate_on_basis]
      split_ifs <;> simp

theorem truncate_rank_bound (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) (k : ℕ) :
    Module.finrank 𝕜 (truncateOperator T v k).range ≤ k := by
  classical
  let I := (Finset.univ : Finset (Fin (Module.finrank 𝕜 E))).filter (fun i => i.val < k)
  let J := I.image (fun i => T (v i))
  have hle : (truncateOperator T v k).range ≤ Submodule.span 𝕜 (J : Set F) := by
    rintro y ⟨x,rfl⟩
    rw [truncate_formula]
    apply Submodule.sum_mem
    intro i _
    split_ifs with hi
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
    · exact Submodule.zero_mem _
  have hc : I.card ≤ k := by
    have hcount : (I.card : ℝ) =
        ∑ i : Fin (Module.finrank 𝕜 E), if i.val < k then (1:ℝ) else 0 := by
      rw [Finset.sum_ite]
      simp [I]
    rw [count_initial_segment] at hcount
    exact_mod_cast (show (I.card : ℝ) ≤ (k : ℝ) by rw [hcount]; exact_mod_cast min_le_right _ _)
  calc
    Module.finrank 𝕜 (truncateOperator T v k).range ≤
        Module.finrank 𝕜 (Submodule.span 𝕜 (J : Set F)) := Submodule.finrank_mono hle
    _ ≤ J.card := finrank_span_finset_le_card J
    _ ≤ I.card := Finset.card_image_le
    _ ≤ k := hc

theorem singular_basis_vector_norm (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (h : ∀ i,T.adjoint (T (v i))=(((T.singularValues i)^2 : ℝ) : 𝕜) • v i)
    (i : Fin (Module.finrank 𝕜 E)) :
    ‖T (v i)‖=T.singularValues i := by
  have he := adjoint_relation T (v i) (T (v i))
  rw [h i,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    v.orthonormal.norm_eq_one] at he
  have he' : ‖T (v i)‖^2=T.singularValues i ^ 2 := by
    simpa [RCLike.ofReal_pow] using congrArg RCLike.re he
  nlinarith [norm_nonneg (T (v i)),T.singularValues_nonneg i]

theorem truncate_frobenius_error (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (h : ∀ i,T.adjoint (T (v i))=(((T.singularValues i)^2 : ℝ) : 𝕜) • v i)
    (k : ℕ) :
    Pending.FrobeniusSq (T-truncateOperator T v k) v =
      ∑ i : Fin (Module.finrank 𝕜 E), if k ≤ i.val then T.singularValues i ^ 2 else 0 := by
  unfold Pending.FrobeniusSq
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.sub_apply,truncate_on_basis]
  by_cases hi : i.val < k
  · simp [hi,not_le_of_gt hi]
  · simp [hi,Nat.le_of_not_gt hi,singular_basis_vector_norm T v h i]

theorem truncate_exact_of_rank_le (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (h : ∀ i,T.adjoint (T (v i))=(((T.singularValues i)^2 : ℝ) : 𝕜) • v i)
    (k : ℕ) (hk : Module.finrank 𝕜 T.range ≤ k) :
    truncateOperator T v k=T := by
  apply v.toBasis.ext
  intro i
  change truncateOperator T v k (v i)=T (v i)
  rw [truncate_on_basis]
  split_ifs with hi
  · rfl
  · have hz := T.singularValues_eq_zero_iff_le_finrank_range.mpr (hk.trans (Nat.le_of_not_gt hi))
    have hn := singular_basis_vector_norm T v h i
    rw [hz] at hn
    exact (norm_eq_zero.mp hn).symm

-- Rank-nullity yields a nonzero kernel vector on any subspace whose
-- dimension exceeds the rank of the competing approximation.
omit [FiniteDimensional 𝕜 F] in
theorem low_rank_kernel_on_subspace (B : E →ₗ[𝕜] F)
    (U : Submodule 𝕜 E) (h : Module.finrank 𝕜 B.range < Module.finrank 𝕜 U) :
    ∃ x : U, (x:E) ≠ 0 ∧ B x=0 := by
  let L := B.comp U.subtype
  have hr : L.range ≤ B.range := by
    rintro y ⟨x,rfl⟩
    exact ⟨(x:E),rfl⟩
  have hd := Submodule.finrank_mono hr
  have he := L.finrank_range_add_finrank_ker
  have hp : 0 < Module.finrank 𝕜 L.ker := by omega
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  refine ⟨x.val,?_,x.property⟩
  intro hz
  apply hx
  apply Subtype.ext
  apply Subtype.ext
  exact hz

theorem prefix_subspace_dimension
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (k : ℕ) (hk : k ≤ Module.finrank 𝕜 E) :
    Module.finrank 𝕜 (Submodule.span 𝕜
      (Set.range (fun i : Fin k => v ⟨i.val,i.isLt.trans_le hk⟩)))=k := by
  have hi : Function.Injective (fun i : Fin k =>
      (⟨i.val,i.isLt.trans_le hk⟩ : Fin (Module.finrank 𝕜 E))) := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun z : Fin (Module.finrank 𝕜 E) => z.val) h
  have hli : LinearIndependent 𝕜 (fun i : Fin k => v ⟨i.val,i.isLt.trans_le hk⟩) :=
    v.toBasis.linearIndependent.comp _ hi
  simpa only [Fintype.card_fin] using finrank_span_eq_card hli

theorem prefix_subspace_support
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (k : ℕ) (hk : k ≤ Module.finrank 𝕜 E) (x : E)
    (hx : x ∈ Submodule.span 𝕜
      (Set.range (fun i : Fin k => v ⟨i.val,i.isLt.trans_le hk⟩)))
    (j : Fin (Module.finrank 𝕜 E)) (hj : k ≤ j.val) :
    inner 𝕜 (v j) x=0 := by
  have hle : Submodule.span 𝕜
      (Set.range (fun i : Fin k => v ⟨i.val,i.isLt.trans_le hk⟩)) ≤
        (v.toBasis.coord j).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change v.toBasis.coord j (v ⟨i.val,i.isLt.trans_le hk⟩)=0
    rw [Basis.coord_apply,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply]
    have hne : j ≠ (⟨i.val,i.isLt.trans_le hk⟩ : Fin (Module.finrank 𝕜 E)) := by
      intro he
      have he' : j.val=i.val := congrArg (fun z : Fin (Module.finrank 𝕜 E) => z.val) he
      exact (not_lt_of_ge hj) (he' ▸ i.isLt)
    exact v.orthonormal.inner_eq_zero hne
  have he : v.toBasis.coord j x=0 := hle hx
  simpa only [Basis.coord_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply] using he

-- Operator-norm lower bound for every rank-k competitor.
theorem eckart_young_operator_lower (T B : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (h : ∀ i,T.adjoint (T (v i))=(((T.singularValues i)^2 : ℝ) : 𝕜) • v i)
    (k : ℕ) (hk : k < Module.finrank 𝕜 T.range)
    (hB : Module.finrank 𝕜 B.range ≤ k) :
    T.singularValues k ≤ ‖(T-B).toContinuousLinearMap‖ := by
  have hkn : k+1 ≤ Module.finrank 𝕜 E := by
    by_contra! hh
    have hp := T.singularValues_pos_iff_lt_finrank_range.mpr hk
    rw [T.singularValues_of_finrank_le (by omega)] at hp
    exact (lt_irrefl 0) hp
  let U := Submodule.span 𝕜 (Set.range
    (fun i : Fin (k+1) => v ⟨i.val,i.isLt.trans_le hkn⟩))
  have hd : Module.finrank 𝕜 U=k+1 := prefix_subspace_dimension v (k+1) hkn
  obtain ⟨x,hx,hBx⟩ := low_rank_kernel_on_subspace B U (by omega)
  let y : E := (x:E)
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hx
  have hs : T.singularValues k ^ 2 * ‖y‖^2 ≤ ‖T y‖^2 := by
    rw [singular_weighted_norm T v h y,← v.sum_sq_norm_inner_right y,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i.val ≤ k
    · have hh := T.singularValues_antitone hi
      have hsq : T.singularValues k ^ 2 ≤ T.singularValues i ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hh)
          (add_nonneg (T.singularValues_nonneg i) (T.singularValues_nonneg k))]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    · have hz := prefix_subspace_support v (k+1) hkn y x.property i (by omega)
      simp [hz]
  have hl : T.singularValues k * ‖y‖ ≤ ‖T y‖ := by
    rw [← mul_pow] at hs
    nlinarith [norm_nonneg (T y),mul_nonneg (T.singularValues_nonneg k) (norm_nonneg y)]
  have hu := (T-B).toContinuousLinearMap.le_opNorm y
  change ‖T y-B y‖ ≤ ‖(T-B).toContinuousLinearMap‖ * ‖y‖ at hu
  rw [show B y=0 from hBx,sub_zero] at hu
  exact le_of_mul_le_mul_right (hl.trans hu) hny

end RankApproximation015


section RankApproximation016
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

-- The complementary coordinate projection removes the first k coordinates.
noncomputable def tailProjection
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) (k : ℕ) : E →ₗ[𝕜] E :=
  1-truncateOperator (1 : E →ₗ[𝕜] E) v k

theorem tail_projection_basis
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) (k : ℕ)
    (i : Fin (Module.finrank 𝕜 E)) :
    tailProjection v k (v i) = if i.val < k then 0 else v i := by
  unfold tailProjection
  rw [LinearMap.sub_apply,truncate_on_basis]
  split_ifs <;> simp

theorem tail_projection_coordinate
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) (k : ℕ)
    (i : Fin (Module.finrank 𝕜 E)) (x : E) :
    inner 𝕜 (v i) (tailProjection v k x) =
      if i.val < k then 0 else inner 𝕜 (v i) x := by
  classical
  let f := (v.toBasis.coord i).comp (tailProjection v k)
  let g : E →ₗ[𝕜] 𝕜 := if i.val < k then 0 else v.toBasis.coord i
  have he : f=g := by
    apply v.toBasis.ext
    intro j
    change v.toBasis.coord i (tailProjection v k (v j))=g (v j)
    rw [tail_projection_basis]
    by_cases hij : i=j
    · subst j
      by_cases hi : i.val < k
      · simp [g,hi]
      · simp [g,hi]
    · have hz : v.toBasis.coord i (v j)=0 := by
        rw [Basis.coord_apply,OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply]
        exact v.orthonormal.inner_eq_zero hij
      by_cases hj : j.val < k <;> by_cases hi : i.val < k <;> simp [g,hi,hj,hz]
  have hx := LinearMap.congr_fun he x
  change v.toBasis.coord i (tailProjection v k x)=g x at hx
  by_cases hi : i.val < k
  · simpa [g,hi,Basis.coord_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply] using hx
  · simpa [g,hi,Basis.coord_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply] using hx

theorem truncate_residual_factor (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) (k : ℕ) :
    T-truncateOperator T v k=T.comp (tailProjection v k) := by
  apply v.toBasis.ext
  intro i
  change T (v i)-truncateOperator T v k (v i)=T (tailProjection v k (v i))
  rw [truncate_on_basis,tail_projection_basis]
  split_ifs <;> simp

theorem truncate_operator_upper (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (h : ∀ i,T.adjoint (T (v i))=(((T.singularValues i)^2 : ℝ) : 𝕜) • v i)
    (k : ℕ) :
    ‖(T-truncateOperator T v k).toContinuousLinearMap‖ ≤ T.singularValues k := by
  apply (T-truncateOperator T v k).toContinuousLinearMap.opNorm_le_bound
    (T.singularValues_nonneg k)
  intro x
  change ‖(T-truncateOperator T v k) x‖ ≤ T.singularValues k * ‖x‖
  rw [truncate_residual_factor,LinearMap.comp_apply]
  have hs : ‖T (tailProjection v k x)‖^2 ≤ (T.singularValues k * ‖x‖)^2 := by
    rw [singular_weighted_norm T v h,mul_pow,← v.sum_sq_norm_inner_right x,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [tail_projection_coordinate]
    by_cases hi : i.val < k
    · simpa only [if_pos hi,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] using
        (mul_nonneg (sq_nonneg (T.singularValues k)) (sq_nonneg ‖inner 𝕜 (v i) x‖))
    · rw [if_neg hi]
      have hh := T.singularValues_antitone (Nat.le_of_not_gt hi)
      have hsq : T.singularValues i ^ 2 ≤ T.singularValues k ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hh)
          (add_nonneg (T.singularValues_nonneg k) (T.singularValues_nonneg i))]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  nlinarith [norm_nonneg (T (tailProjection v k x)),
    mul_nonneg (T.singularValues_nonneg k) (norm_nonneg x)]

theorem truncate_operator_error (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (h : ∀ i,T.adjoint (T (v i))=(((T.singularValues i)^2 : ℝ) : 𝕜) • v i)
    (k : ℕ) :
    ‖(T-truncateOperator T v k).toContinuousLinearMap‖ = T.singularValues k := by
  apply le_antisymm (truncate_operator_upper T v h k)
  by_cases hk : k < Module.finrank 𝕜 T.range
  · exact eckart_young_operator_lower T (truncateOperator T v k) v h k hk
      (truncate_rank_bound T v k)
  · rw [T.singularValues_eq_zero_iff_le_finrank_range.mpr (Nat.le_of_not_gt hk)]
    exact norm_nonneg _

theorem eckart_young_operator_optimal (T B : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (h : ∀ i,T.adjoint (T (v i))=(((T.singularValues i)^2 : ℝ) : 𝕜) • v i)
    (k : ℕ) (hB : Module.finrank 𝕜 B.range ≤ k) :
    ‖(T-truncateOperator T v k).toContinuousLinearMap‖ ≤ ‖(T-B).toContinuousLinearMap‖ := by
  rw [truncate_operator_error T v h k]
  by_cases hk : k < Module.finrank 𝕜 T.range
  · exact eckart_young_operator_lower T B v h k hk hB
  · rw [T.singularValues_eq_zero_iff_le_finrank_range.mpr (Nat.le_of_not_gt hk)]
    exact norm_nonneg _

end RankApproximation016

section RankApproximation017
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

-- Parseval weights of the first k vectors of a second orthonormal basis.
noncomputable def prefixWeight
    (v u : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (k : ℕ) (i : Fin (Module.finrank 𝕜 E)) : ℝ :=
  ∑ j : Fin (Module.finrank 𝕜 E), if j.val < k then ‖inner 𝕜 (v i) (u j)‖^2 else 0

theorem prefix_weight_bounds
    (v u : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (k : ℕ) (i : Fin (Module.finrank 𝕜 E)) :
    0 ≤ prefixWeight v u k i ∧ prefixWeight v u k i ≤ 1 := by
  unfold prefixWeight
  constructor
  · apply Finset.sum_nonneg
    intro j _
    split_ifs <;> first | exact le_rfl | positivity
  · calc
      _ ≤ ∑ j : Fin (Module.finrank 𝕜 E), ‖inner 𝕜 (v i) (u j)‖^2 := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs <;> first | exact le_rfl | positivity
      _ = 1 := by rw [u.sum_sq_norm_inner_left, v.orthonormal.norm_eq_one] <;> norm_num

theorem prefix_weight_sum
    (v u : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) (k : ℕ) :
    ∑ i : Fin (Module.finrank 𝕜 E), prefixWeight v u k i = ((min (Module.finrank 𝕜 E) k : ℕ) : ℝ) := by
  classical
  unfold prefixWeight
  rw [Finset.sum_comm, ← count_initial_segment (n := Module.finrank 𝕜 E) (k := k)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < k
  · simp only [if_pos hj]
    rw [v.sum_sq_norm_inner_right, u.orthonormal.norm_eq_one] <;> norm_num
  · simp [hj]

theorem prefix_singular_energy (T : E →ₗ[𝕜] F)
    (v u : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (h : ∀ i,T.adjoint (T (v i))=(((T.singularValues i)^2 : ℝ) : 𝕜) • v i)
    (k : ℕ) :
    (∑ j : Fin (Module.finrank 𝕜 E), if j.val < k then ‖T (u j)‖^2 else 0) ≤
      ∑ i : Fin (Module.finrank 𝕜 E), if i.val < k then T.singularValues i ^ 2 else 0 := by
  classical
  have he : (∑ j : Fin (Module.finrank 𝕜 E), if j.val < k then ‖T (u j)‖^2 else 0) =
      ∑ i : Fin (Module.finrank 𝕜 E), T.singularValues i ^ 2 * prefixWeight v u k i := by
    calc
      _ = ∑ j : Fin (Module.finrank 𝕜 E), ∑ i : Fin (Module.finrank 𝕜 E),
          if j.val < k then T.singularValues i ^ 2 * ‖inner 𝕜 (v i) (u j)‖^2 else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j.val < k
        · simp only [if_pos hj, singular_weighted_norm T v h (u j)]
        · simp [hj]
      _ = ∑ i : Fin (Module.finrank 𝕜 E), ∑ j : Fin (Module.finrank 𝕜 E),
          if j.val < k then T.singularValues i ^ 2 * ‖inner 𝕜 (v i) (u j)‖^2 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [prefixWeight, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j.val < k <;> simp [hj]
  rw [he]
  apply weighted_tail_bound (fun i : Fin (Module.finrank 𝕜 E) => T.singularValues i ^ 2)
    (prefixWeight v u k) k (T.singularValues k ^ 2) (sq_nonneg _)
    (prefix_weight_bounds v u k)
  · intro i
    by_cases hi : i.val < k
    · rw [if_pos hi]
      have hh := T.singularValues_antitone (Nat.le_of_lt hi)
      nlinarith [mul_nonneg (sub_nonneg.mpr hh)
        (add_nonneg (T.singularValues_nonneg i) (T.singularValues_nonneg k))]
    · rw [if_neg hi]
      have hh := T.singularValues_antitone (Nat.le_of_not_gt hi)
      nlinarith [mul_nonneg (sub_nonneg.mpr hh)
        (add_nonneg (T.singularValues_nonneg k) (T.singularValues_nonneg i))]
  · rw [prefix_weight_sum]
    exact_mod_cast min_le_right (Module.finrank 𝕜 E) k

-- A singular basis of the competitor is adapted to its kernel, so no
-- separate basis-extension or dimension argument is necessary.
theorem eckart_young_frobenius_lower (T B : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (h : ∀ i,T.adjoint (T (v i))=(((T.singularValues i)^2 : ℝ) : 𝕜) • v i)
    (k : ℕ) (hB : Module.finrank 𝕜 B.range ≤ k) :
    (∑ i : Fin (Module.finrank 𝕜 E), if k ≤ i.val then T.singularValues i ^ 2 else 0) ≤
      Pending.FrobeniusSq (T-B) v := by
  classical
  obtain ⟨u,hu⟩ := svd_right_basis B
  rw [frobenius_basis_independent (T-B) v u]
  have hprefix := prefix_singular_energy T v u h k
  have htail : (∑ j, if k ≤ j.val then ‖T (u j)‖^2 else 0) ≤
      Pending.FrobeniusSq (T-B) u := by
    unfold Pending.FrobeniusSq
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : k ≤ j.val
    · have hz := B.singularValues_eq_zero_iff_le_finrank_range.mpr (hB.trans hj)
      have hn := singular_basis_vector_norm B u hu j
      rw [hz] at hn
      have hb := norm_eq_zero.mp hn
      simp [hj,LinearMap.sub_apply,hb]
    · rw [if_neg hj]
      exact sq_nonneg _
  have htotal := frobenius_singular_values T u
  unfold Pending.FrobeniusSq at htotal
  have hsplit : (∑ j : Fin (Module.finrank 𝕜 E), if j.val < k then ‖T (u j)‖^2 else 0) +
      (∑ j, if k ≤ j.val then ‖T (u j)‖^2 else 0) = ∑ j : Fin (Module.finrank 𝕜 E), ‖T (u j)‖^2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val < k
    · simp [hj,not_le_of_gt hj]
    · simp [hj,Nat.le_of_not_gt hj]
  have hsplit' : (∑ i : Fin (Module.finrank 𝕜 E), if i.val < k then T.singularValues i ^ 2 else 0) +
      (∑ i : Fin (Module.finrank 𝕜 E), if k ≤ i.val then T.singularValues i ^ 2 else 0) =
      ∑ i : Fin (Module.finrank 𝕜 E), T.singularValues i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < k
    · simp [hi,not_le_of_gt hi]
    · simp [hi,Nat.le_of_not_gt hi]
  linarith only [hprefix,htail,htotal,hsplit,hsplit']

theorem eckart_young_frobenius_optimal (T B : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (h : ∀ i,T.adjoint (T (v i))=(((T.singularValues i)^2 : ℝ) : 𝕜) • v i)
    (k : ℕ) (hB : Module.finrank 𝕜 B.range ≤ k) :
    Pending.FrobeniusSq (T-truncateOperator T v k) v ≤ Pending.FrobeniusSq (T-B) v := by
  rw [truncate_frobenius_error T v h k]
  exact eckart_young_frobenius_lower T B v h k hB

theorem eckart_young_full (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) (k : ℕ) :
    Pending.EckartYoungGoal T v k := by
  intro h
  refine ⟨truncateOperator T v k, truncate_rank_bound T v k, truncate_formula T v k, ?_, ?_, ?_⟩
  · intro B hB
    exact ⟨eckart_young_operator_optimal T B v h k hB,
      eckart_young_frobenius_optimal T B v h k hB⟩
  · intro _
    exact ⟨truncate_operator_error T v h k, truncate_frobenius_error T v h k⟩
  · exact truncate_exact_of_rank_le T v h k

end RankApproximation017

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

#print axioms dual_coordinate_unique
#print axioms dual_coordinate_delta
#print axioms dual_basis_exists
#print axioms dual_transpose_entries
#print axioms dual_injective_of_surjective
#print axioms dual_surjective_of_injective
#print axioms polynomial_ring_laws
#print axioms polynomial_division
#print axioms polynomial_root_count
#print axioms polynomial_image_invariant
#print axioms minpoly_minimal
#print axioms eigenvalue_minpoly_root
#print axioms bezout_gcd
#print axioms coprime_kernel_sup
#print axioms generalized_eigenspaces_independent
#print axioms eigenvalue_characteristic_root
#print axioms minpoly_monic
#print axioms minpoly_degree_bound
#print axioms eigenvalue_exists_complex
#print axioms complex_nth_root
#print axioms complex_roots_count
#print axioms diagonal_charpoly
#print axioms upper_triangular_coordinate
#print axioms gram_adjoint_equation
#print axioms spectral_sum_on_components
#print axioms spectral_polynomial_on_components
#print axioms eigenbasis_spans_eigenspaces
#print axioms nilpotent_chain_power
#print axioms jordan_chain_eigenvector
#print axioms jordan_block_count_step
#print axioms pythagoras
#print axioms gram_schmidt_orthonormal
#print axioms gram_schmidt_prefix_span
#print axioms orthonormal_basis_exists
#print axioms orthonormal_expansion
#print axioms parseval
#print axioms projection_kernel
#print axioms projection_best
#print axioms riesz_representation_continuous
#print axioms adjoint_involutive
#print axioms adjoint_composition
#print axioms gram_positive
#print axioms selfadjoint_eigenvalues_real
#print axioms selfadjoint_eigenspaces_orthogonal
#print axioms positive_eigenvalues
#print axioms singular_values_nonnegative
#print axioms singular_values_sorted
#print axioms singular_values_rank
#print axioms singular_values_gram
#print axioms svd_right_basis
#print axioms normal_equation_iff
#print axioms normal_equation_exists
#print axioms positive_square_root_diagonal
#print axioms polar_isometry_on_range
#print axioms diagonal_operator_bound
#print axioms principal_axis_diagonal
#print axioms frobenius_diagonal
#print axioms low_rank_operator_lower_bound

#print axioms complex_polynomial_minimum
#print axioms complex_polynomial_splits
#print axioms complex_primary_decomposition
#print axioms diagonalization_minpoly_dvd
#print axioms cauchy_schwarz_equality
#print axioms gram_schmidt_normalized_prefix
#print axioms adjoint_matrix
#print axioms normal_norm
#print axioms isometry_adjoint
#print axioms normal_equation_minimizers
#print axioms singular_left_vector_norm_real
#print axioms weighted_tail_bound

#print axioms count_initial_segment

#print axioms dual_injectivity_equivalence
#print axioms dual_surjectivity_equivalence
#print axioms dual_basis_evaluation
#print axioms dual_transpose_matrix
#print axioms quotient_dual_natural_range
#print axioms bidual_evaluation_isomorphism
#print axioms coprime_kernel_isCompl_on_top
#print axioms complex_monic_factorization
#print axioms generalized_eigenspace_kernel
#print axioms projection_range_kernel
#print axioms projection_unique_minimizer
#print axioms projection_basis_formula
#print axioms adjoint_unique
#print axioms adjoint_conjugate_linear
#print axioms riesz_algebraic
#print axioms singular_right_zero
#print axioms svd_left_orthonormal_family
#print axioms svd_full_basis
#print axioms positive_matrix_square_root

#check FullSVDGoal
#check Pending.DivisionUniqueGoal
#check Pending.InvariantPolynomialGoal
#check Pending.MinimalPolynomialUniqueGoal
#check Pending.GeometricMultiplicityGoal
#check Pending.MonicGCDGoal
#check Pending.TriangularBasisGoal
#check Pending.InvariantFlagGoal
#check Pending.FlagEquivalenceGoal
#check Pending.DiagonalizableGoal
#check Pending.DiagonalizationCriterionGoal
#check Pending.SpectralProjectionGoal
#check Pending.PrimaryDecompositionGoal
#check Pending.NilpotentChainBasisGoal
#check Pending.JordanPolynomialGoal
#check Pending.ComplexJordanGoal
#check Pending.ComplexTriangularizationGoal
#check Pending.CSFullEqualityGoal
#check Pending.UnitaryCriterionGoal
#check Pending.NormalShiftGoal
#check Pending.GramMatrixGoal
#check Pending.RealSpectralConverseGoal
#check Pending.OrthogonalSpectralSumGoal
#check Pending.PositiveEigenvaluesGoal
#check Pending.PositiveRootGoal
#check Pending.OperatorNormGoal
#check Pending.PolarGoal
#check Pending.LeastSquaresMinNormGoal
#check Pending.FrobeniusGoal
#check Pending.EckartYoungGoal
#check Pending.ComplexNormalSpectralGoal
#check Pending.UnitaryBasisGoal
#check Pending.PolarUnitaryGoal
#check Pending.LeastSquaresSVDFormulaGoal
#check Pending.FrobeniusNormAxiomsGoal
#check Pending.PrincipalAxesGoal

#print axioms normal_solution_difference
#print axioms least_squares_unique_minimum_norm

#print axioms minimal_polynomial_unique
#print axioms invariant_polynomial_full
#print axioms selfadjoint_spectral_equivalence
#print axioms frobenius_adjoint_sum
#print axioms frobenius_basis_independent
#print axioms frobenius_singular_values
#print axioms frobenius_full

#print axioms polynomial_division_unique_full
#print axioms unitary_criterion_full
#print axioms singular_weighted_norm
#print axioms operator_norm_max_singular

#print axioms polar_unitary_full
#print axioms symmetric_quadratic_form
#print axioms positive_eigenvalues_equivalence

#print axioms polar_square_kernel
#print axioms polar_square_norm
#print axioms polar_decomposition_given_root

#print axioms positive_operator_square_root
#print axioms polar_decomposition_full
#print axioms polar_bijective_unitary

#print axioms normal_kernel_adjoint
#print axioms normal_shift_full
#print axioms normal_eigenvector_adjoint
#print axioms normal_distinct_eigenvectors_orthogonal

#print axioms normal_orthogonal_eigenspaces
#print axioms normal_orthogonal_complement_invariant
#print axioms complex_normal_eigenspaces_span
#print axioms complex_normal_eigenbasis_exists
#print axioms orthonormal_eigenbasis_adjoint
#print axioms orthonormal_eigenbasis_implies_normal
#print axioms complex_normal_spectral_full

#print axioms truncate_on_basis
#print axioms truncate_formula
#print axioms truncate_rank_bound
#print axioms singular_basis_vector_norm
#print axioms truncate_frobenius_error
#print axioms truncate_exact_of_rank_le
#print axioms low_rank_kernel_on_subspace
#print axioms prefix_subspace_dimension
#print axioms prefix_subspace_support
#print axioms eckart_young_operator_lower

#print axioms tail_projection_basis
#print axioms tail_projection_coordinate
#print axioms truncate_residual_factor
#print axioms truncate_operator_upper
#print axioms truncate_operator_error
#print axioms eckart_young_operator_optimal

#print axioms prefix_weight_bounds
#print axioms prefix_weight_sum
#print axioms prefix_singular_energy
#print axioms eckart_young_frobenius_lower
#print axioms eckart_young_frobenius_optimal
#print axioms eckart_young_full

-- Lecture 9: Jordan chains and recovery of the block lengths.
section Jordan018
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem jordan_shift_on_basis (T : Module.End K V) (J : Pending.JordanData T)
    (i : Fin J.r) (j : Fin (J.s i)) :
    (T - J.a i • (1 : Module.End K V)) (J.b ⟨i,j⟩) =
      if j.val = 0 then 0 else J.b ⟨i,⟨j.val-1,
        lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩⟩ := by
  rw [LinearMap.sub_apply, J.action]
  simp

theorem jordan_shift_power_on_basis (T : Module.End K V) (J : Pending.JordanData T)
    (i : Fin J.r) (j : Fin (J.s i)) (k : ℕ) :
    ((T - J.a i • (1 : Module.End K V))^k) (J.b ⟨i,j⟩) =
      if k ≤ j.val then J.b ⟨i,⟨j.val-k,
        lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩⟩ else 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    change ((T - J.a i • (1 : Module.End K V))^k)
      ((T - J.a i • (1 : Module.End K V)) (J.b ⟨i,j⟩)) = _
    rw [jordan_shift_on_basis T J]
    by_cases hj : j.val = 0
    · simp [hj]
    · rw [if_neg hj, ih]
      have hk : (k ≤ (⟨j.val - 1,
          lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin (J.s i)).val) ↔
          k + 1 ≤ j.val := by
        change (k ≤ j.val - 1) ↔ k + 1 ≤ j.val
        omega
      rw [if_congr hk rfl rfl]
      by_cases h : k + 1 ≤ j.val
      · simp only [if_pos h]
        have he : (⟨(⟨j.val - 1,
            lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin (J.s i)).val - k,
            lt_of_le_of_lt (Nat.sub_le _ _)
              (⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ :
                Fin (J.s i)).isLt⟩ : Fin (J.s i)) =
            ⟨j.val - (k + 1), lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
          apply Fin.ext
          change j.val - 1 - k = j.val - (k + 1)
          omega
        rw [he]
      · simp [h]

theorem jordan_shift_power_kills_iff (T : Module.End K V) (J : Pending.JordanData T)
    (i : Fin J.r) (j : Fin (J.s i)) (k : ℕ) :
    ((T - J.a i • (1 : Module.End K V))^k) (J.b ⟨i,j⟩) = 0 ↔
      j.val < k := by
  rw [jordan_shift_power_on_basis T J]
  split_ifs with h
  · exact iff_of_false (J.b.ne_zero _) (by omega)
  · exact iff_of_true rfl (by omega)

theorem jordan_shift_block_exponent (T : Module.End K V) (J : Pending.JordanData T)
    (i : Fin J.r) (k : ℕ) :
    (∀ j : Fin (J.s i),
      ((T - J.a i • (1 : Module.End K V))^k) (J.b ⟨i,j⟩) = 0) ↔
        J.s i ≤ k := by
  constructor
  · intro h
    let j : Fin (J.s i) := ⟨J.s i - 1, by have hp := J.positive i; omega⟩
    have hh := (jordan_shift_power_kills_iff T J i j k).mp (h j)
    change J.s i - 1 < k at hh
    have hp := J.positive i
    omega
  · intro h j
    exact (jordan_shift_power_kills_iff T J i j k).mpr (lt_of_lt_of_le j.isLt h)

-- The combinatorial part of the nullity formula, conditional on a block
-- decomposition and the individual block nullities.
theorem jordan_nullity_difference {r : ℕ} (s : Fin r → ℕ) (k : ℕ) :
    (∑ i, min k (s i)) +
      (∑ i : Fin r, if k < s i then (1 : ℕ) else 0) =
      ∑ i, min (k+1) (s i) := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega

theorem jordan_exact_length_count {r : ℕ} (s : Fin r → ℕ) (k : ℕ) :
    (∑ i : Fin r, if k+1 < s i then (1 : ℕ) else 0) +
      (∑ i : Fin r, if s i = k+1 then (1 : ℕ) else 0) =
      ∑ i : Fin r, if k < s i then (1 : ℕ) else 0 := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega

end Jordan018

#print axioms jordan_shift_on_basis
#print axioms jordan_shift_power_on_basis
#print axioms jordan_shift_power_kills_iff
#print axioms jordan_shift_block_exponent
#print axioms jordan_nullity_difference
#print axioms jordan_exact_length_count

-- Lecture 9: identify the kernel of a nilpotent Jordan decomposition.
section Jordan020
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem jordan_nilpotent_power_on_basis (N : Module.End K V)
    (J : Pending.JordanData N) (ha : ∀ i, J.a i = 0)
    (i : Fin J.r) (j : Fin (J.s i)) (k : ℕ) :
    (N^k) (J.b ⟨i,j⟩) =
      if k ≤ j.val then J.b ⟨i,⟨j.val-k,
        lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩⟩ else 0 := by
  simpa [ha i] using jordan_shift_power_on_basis N J i j k

abbrev jordanKernelIndex {r : ℕ} (s : Fin r → ℕ) (k : ℕ) :=
  Σ i : Fin r, Fin (min k (s i))

def jordanKernelEmbedding {r : ℕ} (s : Fin r → ℕ) (k : ℕ) :
    jordanKernelIndex s k → (Σ i : Fin r, Fin (s i)) :=
  fun z => ⟨z.1, ⟨z.2.val, z.2.isLt.trans_le (min_le_right _ _)⟩⟩

theorem jordan_kernel_embedding_injective {r : ℕ} (s : Fin r → ℕ) (k : ℕ) :
    Function.Injective (jordanKernelEmbedding s k) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  have hi : i = i' := congrArg Sigma.fst h
  subst i'
  have hj := congrArg (fun z : Σ i : Fin r, Fin (s i) => z.2.val) h
  have he : j = j' := Fin.ext hj
  subst j'
  rfl

theorem jordan_nilpotent_kernel_coordinate (N : Module.End K V)
    (J : Pending.JordanData N) (ha : ∀ i, J.a i = 0)
    (k : ℕ) (x : V) (hx : (N^k) x = 0)
    (i : Fin J.r) (j : Fin (J.s i)) (hj : k ≤ j.val) :
    J.b.coord ⟨i,j⟩ x = 0 := by
  classical
  let t : Fin (J.s i) := ⟨j.val-k,
    lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  have hm : (J.b.coord ⟨i,t⟩).comp (N^k) = J.b.coord ⟨i,j⟩ := by
    apply J.b.ext
    rintro ⟨l,m⟩
    change J.b.coord ⟨i,t⟩ ((N^k) (J.b ⟨l,m⟩)) =
      J.b.coord ⟨i,j⟩ (J.b ⟨l,m⟩)
    rw [jordan_nilpotent_power_on_basis N J ha]
    by_cases hl : l = i
    · subst l
      by_cases hk : k ≤ m.val
      · rw [if_pos hk, dual_coordinate_delta, dual_coordinate_delta]
        have he : (⟨i,t⟩ : Σ i : Fin J.r, Fin (J.s i)) =
            ⟨i,⟨m.val-k,lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩⟩ ↔
            (⟨i,j⟩ : Σ i : Fin J.r, Fin (J.s i)) = ⟨i,m⟩ := by
          constructor
          · intro h
            have hv := congrArg (fun z : Σ i : Fin J.r, Fin (J.s i) => z.2.val) h
            change j.val-k = m.val-k at hv
            have hjm : j = m := Fin.ext (by omega)
            subst m
            rfl
          · intro h
            have hv := congrArg (fun z : Σ i : Fin J.r, Fin (J.s i) => z.2.val) h
            change j.val = m.val at hv
            have hjm : j = m := Fin.ext hv
            subst m
            rfl
        rw [if_congr he rfl rfl]
      · rw [if_neg hk, map_zero, dual_coordinate_delta]
        have hne : (⟨i,j⟩ : Σ i : Fin J.r, Fin (J.s i)) ≠ ⟨i,m⟩ := by
          intro h
          have hv := congrArg (fun z : Σ i : Fin J.r, Fin (J.s i) => z.2.val) h
          change j.val = m.val at hv
          omega
        simp [hne]
    · have hne : (⟨i,j⟩ : Σ i : Fin J.r, Fin (J.s i)) ≠ ⟨l,m⟩ :=
        fun h => hl (congrArg Sigma.fst h).symm
      rw [dual_coordinate_delta, if_neg hne]
      split_ifs with hk
      · rw [dual_coordinate_delta, if_neg]
        intro h
        exact hl (congrArg Sigma.fst h).symm
      · simp
  have h := LinearMap.congr_fun hm x
  simpa [LinearMap.comp_apply,hx] using h.symm

theorem jordan_nilpotent_kernel_span (N : Module.End K V)
    (J : Pending.JordanData N) (ha : ∀ i, J.a i = 0) (k : ℕ) :
    LinearMap.ker (N^k) =
      Submodule.span K (Set.range (fun z : jordanKernelIndex J.s k =>
        J.b (jordanKernelEmbedding J.s k z))) := by
  classical
  apply le_antisymm
  · intro x hx
    have hx0 : (N^k) x = 0 := hx
    rw [← J.b.sum_repr x]
    apply Submodule.sum_mem
    rintro ⟨i,j⟩ _
    by_cases hj : j.val < k
    · let z : jordanKernelIndex J.s k := ⟨i,⟨j.val,lt_min hj j.isLt⟩⟩
      have he : jordanKernelEmbedding J.s k z = ⟨i,j⟩ := by
        congr
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨z, congrArg J.b he⟩
    · have hz := jordan_nilpotent_kernel_coordinate N J ha k x hx0 i j (Nat.le_of_not_gt hj)
      rw [Basis.coord_apply] at hz
      simp [hz]
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change (N^k) (J.b ⟨i,⟨j.val,j.isLt.trans_le (min_le_right _ _)⟩⟩) = 0
    rw [jordan_nilpotent_power_on_basis N J ha]
    have hj : j.val < k := j.isLt.trans_le (min_le_left _ _)
    simp [not_le_of_gt hj]

theorem jordan_nilpotent_kernel_dimension (N : Module.End K V)
    (J : Pending.JordanData N) (ha : ∀ i, J.a i = 0) (k : ℕ) :
    Module.finrank K (LinearMap.ker (N^k)) = ∑ i : Fin J.r, min k (J.s i) := by
  classical
  rw [jordan_nilpotent_kernel_span N J ha k]
  have hli : LinearIndependent K (fun z : jordanKernelIndex J.s k =>
      J.b (jordanKernelEmbedding J.s k z)) :=
    J.b.linearIndependent.comp _ (jordan_kernel_embedding_injective J.s k)
  calc
    _ = Fintype.card (jordanKernelIndex J.s k) := finrank_span_eq_card hli
    _ = _ := by simp [jordanKernelIndex,Fintype.card_sigma]

theorem jordan_nilpotent_block_count_unique (N : Module.End K V)
    (J J' : Pending.JordanData N) (ha : ∀ i, J.a i = 0)
    (ha' : ∀ i, J'.a i = 0) (k : ℕ) :
    (∑ i : Fin J.r, if J.s i = k+1 then (1 : ℕ) else 0) =
    (∑ i : Fin J'.r, if J'.s i = k+1 then (1 : ℕ) else 0) := by
  have h (l : ℕ) : (∑ i : Fin J.r, min l (J.s i)) =
      ∑ i : Fin J'.r, min l (J'.s i) := by
    rw [← jordan_nilpotent_kernel_dimension N J ha l,
      ← jordan_nilpotent_kernel_dimension N J' ha' l]
  have hcount (l : ℕ) : (∑ i : Fin J.r, if l < J.s i then (1 : ℕ) else 0) =
      ∑ i : Fin J'.r, if l < J'.s i then (1 : ℕ) else 0 := by
    have h1 := jordan_nullity_difference J.s l
    have h2 := jordan_nullity_difference J'.s l
    have h3 := h l
    have h4 := h (l+1)
    omega
  have h1 := jordan_exact_length_count J.s k
  have h2 := jordan_exact_length_count J'.s k
  have h3 := hcount k
  have h4 := hcount (k+1)
  omega

end Jordan020

#print axioms jordan_nilpotent_power_on_basis
#print axioms jordan_kernel_embedding_injective
#print axioms jordan_nilpotent_kernel_coordinate
#print axioms jordan_nilpotent_kernel_span
#print axioms jordan_nilpotent_kernel_dimension
#print axioms jordan_nilpotent_block_count_unique


/-
Jordan-chain existence proof adapted from Deicyde/atlas-lean, revision 035e1808,
MathlibExt/LinearAlgebra/Matrix/JordanNormalForm.lean (blob dca741e6db467a7da519185110ba157d94d56aeb).
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
Modifications: namespace isolation, omit the matrix corollaries, adapt the
chain representation to Pending.JordanData. The original proof follows the
range-induction argument in lecture 9. This is a work-in-progress, not a
verified result for the pinned Mathlib environment.
Original LICENSE follows (applies to the adapted portion).

Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
namespace JordanExistence021
universe v
variable {K : Type*} [Field K]

private def jordanRangeMap
    {V : Type*} [AddCommGroup V] [Module K V] (f : Module.End K V) :
    V →ₗ[K] f.range :=
  f.codRestrict f.range fun x => ⟨x, rfl⟩

private noncomputable def jordanRangePreimage
    {V : Type*} [AddCommGroup V] [Module K V] (f : Module.End K V) (x : f.range) : V :=
  Classical.choose x.property

private theorem jordanRangePreimage_spec
    {V : Type*} [AddCommGroup V] [Module K V] (f : Module.End K V) (x : f.range) :
    f (jordanRangePreimage f x) = x :=
  Classical.choose_spec x.property

private noncomputable def jordanLiftedChains
    {V ι : Type*} [AddCommGroup V] [Module K V] (f : Module.End K V)
    (d : ι → ℕ) (b : Basis (Σ i, Fin (d i + 1)) K f.range) :
    (Σ i, Fin (d i + 1 + 1)) → V :=
  fun p => Fin.lastCases
    (jordanRangePreimage f (b ⟨p.1, Fin.last (d p.1)⟩))
    (fun q => (b ⟨p.1, q⟩ : f.range).1) p.2

private def jordanAugmentEquiv {ι J : Type*} (d : ι → ℕ) :
    ((Σ i, Fin (d i + 1 + 1)) ⊕ J) ≃
      (Σ q : ι ⊕ J, Fin (Sum.elim (fun i => d i + 1) (fun _ => 0) q + 1)) where
  toFun
    | Sum.inl p => ⟨Sum.inl p.1, p.2⟩
    | Sum.inr j => ⟨Sum.inr j, 0⟩
  invFun
    | ⟨Sum.inl i, j⟩ => Sum.inl ⟨i, j⟩
    | ⟨Sum.inr j, _⟩ => Sum.inr j
  left_inv x := by cases x <;> rfl
  right_inv x := by
    obtain ⟨i, j⟩ := x
    cases i with
    | inl i => rfl
    | inr i =>
      change (⟨Sum.inr i, (0 : Fin 1)⟩ :
        Σ q : ι ⊕ J, Fin (Sum.elim (fun i => d i + 1) (fun _ => 0) q + 1)) =
          ⟨Sum.inr i, j⟩
      congr
      apply Fin.ext
      omega

private theorem jordan_sumExtend_inl
    {V ι : Type*} [AddCommGroup V] [Module K V]
    (c : ι → V) (hc : LinearIndependent K c) (i : ι) :
    Basis.sumExtend hc (Sum.inl i) = c i := by
  simp [Basis.sumExtend]
  rfl

private theorem jordan_liftedChains_linearIndependent
    {V W ι : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Finite ι] (d : ι → ℕ) (b : Basis (Σ i, Fin (d i + 1)) K W)
    (F : V →ₗ[K] W) (E : W →ₗ[K] V) (hE : E.ker = ⊥)
    (c : (Σ i, Fin (d i + 1 + 1)) → V)
    (hc0 : ∀ i, F (c ⟨i, 0⟩) = 0)
    (hcs : ∀ i (j : Fin (d i + 1)), F (c ⟨i, j.succ⟩) = b ⟨i, j⟩)
    (hc0' : ∀ i, c ⟨i, 0⟩ = E (b ⟨i, 0⟩)) :
    LinearIndependent K c := by
  let _ := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hFa : ∑ p, a p • F (c p) = 0 := calc
    _ = F (∑ p, a p • c p) := by simp
    _ = 0 := by rw [ha, map_zero]
  have himage : ∑ p : Σ i, Fin (d i + 1), a ⟨p.1, p.2.succ⟩ • b p = 0 := by
    rw [Fintype.sum_sigma] at hFa ⊢
    simpa only [Fin.sum_univ_succ, hc0, hcs, smul_zero, zero_add] using hFa
  have hsucc := (Fintype.linearIndependent_iff.mp b.linearIndependent)
    (fun p => a ⟨p.1, p.2.succ⟩) himage
  have hsucc' : ∀ i (j : Fin (d i + 1)), a ⟨i, j.succ⟩ = 0 :=
    fun i j => hsucc ⟨i, j⟩
  have hbottom : ∑ i, a ⟨i, 0⟩ • E (b ⟨i, 0⟩) = 0 := by
    rw [Fintype.sum_sigma] at ha
    calc
      _ = ∑ i, ∑ j, a ⟨i, j⟩ • c ⟨i, j⟩ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.sum_univ_succ, hc0']
        simp [hsucc']
      _ = 0 := ha
  have hbottomLI : LinearIndependent K (fun i => E (b ⟨i, 0⟩)) :=
    (b.linearIndependent.comp (fun i => ⟨i, 0⟩) (by
      intro i j h
      exact (Sigma.ext_iff.mp h).1)).map' E hE
  have hzero := (Fintype.linearIndependent_iff.mp hbottomLI)
    (fun i => a ⟨i, 0⟩) hbottom
  rintro ⟨i, j⟩
  refine Fin.cases (hzero i) (fun q => ?_) j
  simpa using hsucc' i q

private theorem jordan_nilpotentRangeStep
    {V ι : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite ι]
    (f : Module.End K V) (d : ι → ℕ)
    (b : Basis (Σ i, Fin (d i + 1)) K f.range)
    (hmap : Set.MapsTo f f.range f.range)
    (hz : ∀ i, (f.restrict hmap) (b ⟨i, 0⟩) = 0)
    (hs : ∀ i (j : Fin (d i)),
      (f.restrict hmap) (b ⟨i, j.succ⟩) = b ⟨i, j.castSucc⟩) :
    ∃ (ι' : Type v) (_ : Fintype ι') (d' : ι' → ℕ)
      (b' : Basis (Σ i, Fin (d' i + 1)) K V),
      (∀ i, f (b' ⟨i, 0⟩) = 0) ∧
        ∀ i (j : Fin (d' i)), f (b' ⟨i, j.succ⟩) = b' ⟨i, j.castSucc⟩ := by
  let _ := Fintype.ofFinite ι
  let c := jordanLiftedChains f d b
  have hc0 : ∀ i, jordanRangeMap f (c ⟨i, 0⟩) = 0 := by
    intro i
    have h0 : (0 : Fin (d i + 1 + 1)) = (0 : Fin (d i + 1)).castSucc := by rfl
    rw [h0]
    simp only [c, jordanLiftedChains, Fin.lastCases_castSucc]
    exact hz i
  have hcs : ∀ i (j : Fin (d i + 1)),
      jordanRangeMap f (c ⟨i, j.succ⟩) = b ⟨i, j⟩ := by
    intro i j
    refine Fin.lastCases ?_ (fun q => ?_) j
    · rw [Fin.succ_last]
      simp only [Nat.succ_eq_add_one, c, jordanLiftedChains, Fin.lastCases_last]
      apply Subtype.ext
      exact jordanRangePreimage_spec f (b ⟨i, Fin.last (d i)⟩)
    · rw [Fin.succ_castSucc]
      simp only [c, jordanLiftedChains, Fin.lastCases_castSucc]
      exact hs i q
  have hc0' : ∀ i, c ⟨i, 0⟩ = f.range.subtype (b ⟨i, 0⟩) := by
    intro i
    have h0 : (0 : Fin (d i + 1 + 1)) = (0 : Fin (d i + 1)).castSucc := by rfl
    rw [h0]
    simp only [c, jordanLiftedChains, Fin.lastCases_castSucc]
    rfl
  have hc : LinearIndependent K c :=
    jordan_liftedChains_linearIndependent d b (jordanRangeMap f) f.range.subtype
      (by simp) c hc0 hcs hc0'
  let B := Basis.sumExtend hc
  let J := Basis.sumExtendIndex hc
  let g : f.range →ₗ[K] V := b.constr K fun p => c ⟨p.1, p.2.succ⟩
  have hFg : jordanRangeMap f ∘ₗ g = LinearMap.id := by
    apply b.ext
    intro p
    rw [LinearMap.comp_apply]
    change jordanRangeMap f ((b.constr K fun p => c ⟨p.1, p.2.succ⟩) (b p)) = _
    rw [Basis.constr_basis]
    exact hcs p.1 p.2
  let w : ((Σ i, Fin (d i + 1 + 1)) ⊕ J) → V := fun q =>
    match q with
    | Sum.inl p => c p
    | Sum.inr j => B (Sum.inr j) - g (jordanRangeMap f (B (Sum.inr j)))
  have hgmem (x : f.range) : g x ∈ Submodule.span K (Set.range c) := by
    rw [← b.sum_repr x]
    simp only [map_sum, map_smul, g, Basis.constr_basis]
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_range_self (⟨p.1, p.2.succ⟩ : Σ i, Fin (d i + 1 + 1))))
  have hcspan : Submodule.span K (Set.range c) ≤ Submodule.span K (Set.range w) :=
    Submodule.span_mono <| by
      rintro _ ⟨p, rfl⟩
      exact Set.mem_range_self (Sum.inl p)
  have hwspan : ⊤ ≤ Submodule.span K (Set.range w) := by
    rw [← B.span_eq]
    apply Submodule.span_le.2
    rintro _ ⟨q, rfl⟩
    cases q with
    | inl p =>
      rw [jordan_sumExtend_inl c hc p]
      exact Submodule.subset_span (Set.mem_range_self (Sum.inl p))
    | inr j =>
      rw [show B (Sum.inr j) =
        w (Sum.inr j) + g (jordanRangeMap f (B (Sum.inr j))) by simp [w]]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self (Sum.inr j)))
        (hcspan (hgmem _))
  let _ : Finite ((Σ i, Fin (d i + 1 + 1)) ⊕ J) := Module.Finite.finite_basis B
  let _ : Finite J := Finite.of_injective
    (fun j : J => (Sum.inr j : (Σ i, Fin (d i + 1 + 1)) ⊕ J)) Sum.inr_injective
  let _ := Fintype.ofFinite J
  let D := basisOfTopLeSpanOfCardEqFinrank w hwspan
    (Module.finrank_eq_card_basis B).symm
  have hwker (j : J) : f (w (Sum.inr j)) = 0 := by
    change f (B (Sum.inr j) - g (jordanRangeMap f (B (Sum.inr j)))) = 0
    have hh := DFunLike.congr_fun hFg (jordanRangeMap f (B (Sum.inr j)))
    have hh' : f (g (jordanRangeMap f (B (Sum.inr j)))) = f (B (Sum.inr j)) := by
      have hh' := congrArg Subtype.val hh
      change f (g (jordanRangeMap f (B (Sum.inr j)))) = f (B (Sum.inr j)) at hh'
      exact hh'
    rw [map_sub, hh']
    simp
  let d' : ι ⊕ J → ℕ := Sum.elim (fun i => d i + 1) (fun _ => 0)
  let e := jordanAugmentEquiv (J := J) d
  let b' := D.reindex e
  have hc0V : ∀ i, f (c ⟨i, 0⟩) = 0 := by
    intro i
    have hi := congrArg Subtype.val (hc0 i)
    change f (c ⟨i, 0⟩) = 0 at hi
    exact hi
  have hcsV : ∀ i (q : Fin (d i + 1)), f (c ⟨i, q.succ⟩) = c ⟨i, q.castSucc⟩ := by
    intro i q
    have hi := congrArg Subtype.val (hcs i q)
    change f (c ⟨i, q.succ⟩) = (b ⟨i, q⟩ : f.range).1 at hi
    simpa only [c, jordanLiftedChains, Fin.lastCases_castSucc] using hi
  refine ⟨ι ⊕ J, inferInstance, d', b', ?_, ?_⟩
  · rintro (i | j)
    · simp only [b', d', e, D, w, Basis.reindex_apply, jordanAugmentEquiv,
        coe_basisOfTopLeSpanOfCardEqFinrank]
      convert hc0V i using 1
      rfl
    · simpa [b', d', e, D, w, Basis.reindex_apply, jordanAugmentEquiv] using hwker j
  · rintro (i | j) q
    · simpa [b', d', e, D, w, Basis.reindex_apply, jordanAugmentEquiv] using hcsV i q
    · exact Fin.elim0 q

private theorem jordan_exists_chainBasis_of_isNilpotent_aux
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (hf : IsNilpotent f) :
    ∃ (ι : Type v) (_ : Fintype ι) (d : ι → ℕ)
      (b : Basis (Σ i, Fin (d i + 1)) K V),
      (∀ i, f (b ⟨i, 0⟩) = 0) ∧
        ∀ i (j : Fin (d i)), f (b ⟨i, j.succ⟩) = b ⟨i, j.castSucc⟩ := by
  induction hn : finrank K V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
      by_cases hn0 : n = 0
      · have hzero : finrank K V = 0 := hn.trans hn0
        have _ : Subsingleton V := Module.finrank_zero_iff.mp hzero
        let ι := PEmpty
        let d : ι → ℕ := PEmpty.elim
        let b : Basis (Σ i, Fin (d i + 1)) K V := Basis.empty V
        refine ⟨ι, inferInstance, d, b, ?_, ?_⟩
        · intro i
          exact i.elim
        · intro i
          exact i.elim
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        let _ : Nontrivial V := Module.nontrivial_of_finrank_pos (hn.symm ▸ hnpos)
        have hmap : Set.MapsTo f f.range f.range := by
          rintro _ ⟨x, rfl⟩
          exact ⟨f x, rfl⟩
        have hrange : f.range ≠ ⊤ := by
          intro htop
          exact hf.not_isUnit ((LinearMap.isUnit_iff_range_eq_top f).2 htop)
        have hrank : finrank K f.range < n := by
          rw [← hn]
          exact Submodule.finrank_lt hrange
        have hfr : IsNilpotent (f.restrict hmap) :=
          Module.End.isNilpotent.restrict hmap hf
        obtain ⟨ι, hι, d, b, hz, hs⟩ :=
          ih (finrank K f.range) hrank (f.restrict hmap) hfr rfl
        let _ : Fintype ι := hι
        exact jordan_nilpotentRangeStep f d b hmap hz hs


/-- A nilpotent endomorphism has a basis made of Jordan chains. -/
theorem exists_jordanBasis_of_isNilpotent
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (hf : IsNilpotent f) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (b : Basis (Σ i, Fin (d i + 1)) K V),
      (∀ i, f (b ⟨i, 0⟩) = 0) ∧
      (∀ i (j : Fin (d i)), f (b ⟨i, j.succ⟩) = b ⟨i, j.castSucc⟩) := by
  classical
  obtain ⟨ι, hι, d, b, hzero, hsucc⟩ := jordan_exists_chainBasis_of_isNilpotent_aux f hf
  let _ : Fintype ι := hι
  let eι := Fintype.equivFin ι
  let d' : Fin (Fintype.card ι) → ℕ := fun i ↦ d (eι.symm i)
  let eσ : (Σ i, Fin (d i + 1)) ≃ (Σ i, Fin (d' i + 1)) :=
    Equiv.sigmaCongrLeft' eι
  let b' := b.reindex eσ
  have hzero' : ∀ i, f (b' ⟨i, 0⟩) = 0 := by
    intro i
    simpa [b', eσ, d', eι, Basis.reindex_apply, Equiv.sigmaCongrLeft'] using
      hzero (eι.symm i)
  have hsucc' : ∀ i (j : Fin (d' i)),
      f (b' ⟨i, j.succ⟩) = b' ⟨i, j.castSucc⟩ := by
    intro i j
    simpa [b', eσ, d', eι, Basis.reindex_apply, Equiv.sigmaCongrLeft'] using
      hsucc (eι.symm i) j
  exact ⟨Fintype.card ι, d', b', hzero', hsucc'⟩

private theorem jordan_isInternal_maxGenEigenspace_roots
    {V : Type v} [DecidableEq K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (hf : f.charpoly.Splits) :
    DirectSum.IsInternal
      (fun μ : f.charpoly.roots.toFinset ↦ f.maxGenEigenspace (μ : K)) := by
  classical
  let S := f.charpoly.roots.toFinset
  let A : S → Submodule K V := fun μ ↦ f.maxGenEigenspace (μ : K)
  have hind : iSupIndep A :=
    f.independent_maxGenEigenspace.comp Subtype.coe_injective
  have hfinrank : finrank K (↑(⨆ μ, A μ)) = ∑ μ, finrank K (A μ) := by
    calc
      finrank K (↑(⨆ μ, A μ)) =
          finrank K (LinearMap.range (DirectSum.coeLinearMap A)) := by
            rw [DirectSum.range_coeLinearMap]
      _ = finrank K (DirectSum S fun μ ↦ A μ) :=
        LinearMap.finrank_range_of_inj hind.dfinsupp_lsum_injective
      _ = ∑ μ, finrank K (A μ) := Module.finrank_directSum K (fun μ : S ↦ A μ)
  have hsum : ∑ μ : S, f.charpoly.rootMultiplicity (μ : K) = finrank K V := by
    calc
      ∑ μ : S, f.charpoly.rootMultiplicity (μ : K) =
          ∑ μ ∈ f.charpoly.roots.toFinset, f.charpoly.roots.count μ := by
            simpa only [S, Polynomial.count_roots] using
              (Finset.sum_subtype f.charpoly.roots.toFinset (fun _ ↦ Iff.rfl)
                (fun μ ↦ f.charpoly.rootMultiplicity μ)).symm
      _ = f.charpoly.roots.card := Multiset.toFinset_sum_count_eq _
      _ = f.charpoly.natDegree := hf.natDegree_eq_card_roots.symm
      _ = finrank K V := f.charpoly_natDegree
  have htop : ⨆ μ, A μ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hfinrank]
    simpa only [A, LinearMap.finrank_maxGenEigenspace_eq] using hsum
  simpa only [A, S] using
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop

/-- An endomorphism with split characteristic polynomial has a Jordan-chain basis. -/
theorem exists_jordanBasis_of_charpoly_splits
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (hf : f.charpoly.Splits) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (μ : Fin k → K)
      (b : Basis (Σ i, Fin (d i + 1)) K V),
      (∀ i, f (b ⟨i, 0⟩) = μ i • b ⟨i, 0⟩) ∧
      (∀ i (j : Fin (d i)),
        f (b ⟨i, j.succ⟩) = μ i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩) := by
  classical
  let S := f.charpoly.roots.toFinset
  let E : S → Submodule K V := fun a ↦ f.maxGenEigenspace (a : K)
  let hsub (a : S) : Set.MapsTo (f - algebraMap K (Module.End K V) (a : K)) (E a) (E a) :=
    f.mapsTo_maxGenEigenspace_of_comm
      (Algebra.mul_sub_algebraMap_commutes f (a : K)) (a : K)
  let N (a : S) : Module.End K (E a) :=
    (f - algebraMap K (Module.End K V) (a : K)).restrict (hsub a)
  have hnil (a : S) : IsNilpotent (N a) := by
    simpa only [N, E, hsub] using
      f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (a : K) (hsub a)
  have hex (a : S) := exists_jordanBasis_of_isNilpotent (N a) (hnil a)
  choose k d b hb using hex
  have hzeroN (a : S) := (hb a).1
  have hsuccN (a : S) := (hb a).2
  have hzeroV (a : S) (i : Fin (k a)) :
      f (b a ⟨i, 0⟩ : E a) = (a : K) • (b a ⟨i, 0⟩ : E a) := by
    have h := congrArg Subtype.val (hzeroN a i)
    change f (b a ⟨i, 0⟩ : E a) - (a : K) • (b a ⟨i, 0⟩ : E a) = 0 at h
    exact sub_eq_zero.mp h
  have hsuccV (a : S) (i : Fin (k a)) (j : Fin (d a i)) :
      f (b a ⟨i, j.succ⟩ : E a) =
        (a : K) • (b a ⟨i, j.succ⟩ : E a) + (b a ⟨i, j.castSucc⟩ : E a) := by
    have h := congrArg Subtype.val (hsuccN a i j)
    change f (b a ⟨i, j.succ⟩ : E a) - (a : K) • (b a ⟨i, j.succ⟩ : E a) =
      (b a ⟨i, j.castSucc⟩ : E a) at h
    rw [sub_eq_iff_eq_add] at h
    simpa only [add_comm] using h
  let hinter : DirectSum.IsInternal E := by
    simpa only [E, S] using jordan_isInternal_maxGenEigenspace_roots f hf
  let B := hinter.collectedBasis b
  let I := Σ a : S, Fin (k a)
  let dI : I → ℕ := fun q ↦ d q.1 q.2
  let μI : I → K := fun q ↦ (q.1 : K)
  let eassoc : (Σ a : S, Σ i : Fin (k a), Fin (d a i + 1)) ≃
      (Σ q : I, Fin (dI q + 1)) :=
    (Equiv.sigmaAssoc (fun a (i : Fin (k a)) ↦ Fin (d a i + 1))).symm
  let BI := B.reindex eassoc
  have hzeroI : ∀ q, f (BI ⟨q, 0⟩) = μI q • BI ⟨q, 0⟩ := by
    rintro ⟨a, i⟩
    simpa [BI, B, eassoc, dI, μI, Basis.reindex_apply, Equiv.sigmaAssoc,
      DirectSum.IsInternal.collectedBasis_coe] using hzeroV a i
  have hsuccI : ∀ q (j : Fin (dI q)),
      f (BI ⟨q, j.succ⟩) = μI q • BI ⟨q, j.succ⟩ + BI ⟨q, j.castSucc⟩ := by
    rintro ⟨a, i⟩ j
    simpa [BI, B, eassoc, dI, μI, Basis.reindex_apply, Equiv.sigmaAssoc,
      DirectSum.IsInternal.collectedBasis_coe] using hsuccV a i j
  let eI := Fintype.equivFin I
  let d' : Fin (Fintype.card I) → ℕ := fun i ↦ dI (eI.symm i)
  let μ' : Fin (Fintype.card I) → K := fun i ↦ μI (eI.symm i)
  let eσ : (Σ q, Fin (dI q + 1)) ≃ (Σ i, Fin (d' i + 1)) :=
    Equiv.sigmaCongrLeft' eI
  let b' := BI.reindex eσ
  have hzero' : ∀ i, f (b' ⟨i, 0⟩) = μ' i • b' ⟨i, 0⟩ := by
    intro i
    simpa [b', eσ, d', μ', eI, Basis.reindex_apply, Equiv.sigmaCongrLeft'] using
      hzeroI (eI.symm i)
  have hsucc' : ∀ i (j : Fin (d' i)),
      f (b' ⟨i, j.succ⟩) = μ' i • b' ⟨i, j.succ⟩ + b' ⟨i, j.castSucc⟩ := by
    intro i j
    simpa [b', eσ, d', μ', eI, Basis.reindex_apply, Equiv.sigmaCongrLeft'] using
      hsuccI (eI.symm i) j
  exact ⟨Fintype.card I, d', μ', b', hzero', hsucc'⟩


end JordanExistence021

-- Convert the zero/successor description of each chain into the course's
-- JordanData representation without changing the statement to be proved.
noncomputable def jordanDataOfChains {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) {r : ℕ} (d : Fin r → ℕ) (μ : Fin r → K)
    (b : Basis (Σ i : Fin r, Fin (d i + 1)) K V)
    (hz : ∀ i, T (b ⟨i,0⟩) = μ i • b ⟨i,0⟩)
    (hs : ∀ i (j : Fin (d i)), T (b ⟨i,j.succ⟩) =
      μ i • b ⟨i,j.succ⟩ + b ⟨i,j.castSucc⟩) : Pending.JordanData T := by
  refine ⟨r,fun i => d i+1,μ,fun i => Nat.succ_pos _,b,?_⟩
  intro i j
  refine Fin.cases ?_ (fun q => ?_) j
  · simpa using hz i
  · rw [if_neg (by simp : q.succ.val ≠ 0)]
    have he : (⟨q.succ.val-1,lt_of_le_of_lt (Nat.sub_le _ _) q.succ.isLt⟩ :
        Fin (d i+1)) = q.castSucc := by
      apply Fin.ext
      simp
    rw [he]
    exact hs i q

theorem nilpotent_chain_basis_full {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (N : Module.End K V) :
    Pending.NilpotentChainBasisGoal N := by
  intro hN
  obtain ⟨r,d,b,hz,hs⟩ := JordanExistence021.exists_jordanBasis_of_isNilpotent N hN
  let J := jordanDataOfChains N d (fun _ => 0) b (by simpa using hz) (by simpa using hs)
  exact ⟨J,fun i => rfl⟩

theorem jordan_exists_of_splits {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (T : Module.End K V)
    (hT : T.charpoly.Splits) : Nonempty (Pending.JordanData T) := by
  obtain ⟨r,d,μ,b,hz,hs⟩ := JordanExistence021.exists_jordanBasis_of_charpoly_splits T hT
  exact ⟨jordanDataOfChains T d μ b hz hs⟩

theorem complex_jordan_exists {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) : Nonempty (Pending.JordanData T) :=
  jordan_exists_of_splits T (complex_polynomial_splits T.charpoly)

#print axioms nilpotent_chain_basis_full
#print axioms jordan_exists_of_splits
#print axioms complex_jordan_exists



-- Lecture 9: blockwise coordinate recurrence for an arbitrary eigenvalue.
section Jordan022
variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]

theorem jordan_coord_shift (T : Module.End K V) (J : Pending.JordanData T)
    (a : K) (i : Fin J.r) (j : Fin (J.s i)) (x : V) :
    J.b.coord ⟨i,j⟩ ((T-a • (1 : Module.End K V)) x) =
      (J.a i-a) * J.b.coord ⟨i,j⟩ x +
      (if h : j.val+1 < J.s i then J.b.coord ⟨i,⟨j.val+1,h⟩⟩ x else 0) := by
  classical
  let c := J.b.coord ⟨i,j⟩
  let d : V →ₗ[K] K := if h : j.val+1 < J.s i then
    J.b.coord ⟨i,⟨j.val+1,h⟩⟩ else 0
  have he : c.comp (T-a • (1 : Module.End K V)) = (J.a i-a) • c+d := by
    apply J.b.ext
    rintro ⟨l,m⟩
    change c ((T-a • (1 : Module.End K V)) (J.b ⟨l,m⟩)) =
      (J.a i-a) * c (J.b ⟨l,m⟩)+d (J.b ⟨l,m⟩)
    rw [LinearMap.sub_apply, J.action]
    rw [LinearMap.smul_apply, show (1 : Module.End K V) (J.b ⟨l,m⟩) = J.b ⟨l,m⟩ from rfl]
    simp only [map_sub, map_add, map_smul, smul_eq_mul]
    by_cases hli : l = i
    · subst l
      by_cases hm : m.val=0
      · rw [if_pos hm, map_zero]
        have hd : d (J.b ⟨i,m⟩)=0 := by
          dsimp [d]
          split_ifs with h
          · rw [dual_coordinate_delta, if_neg]
            intro hh
            have hv := congrArg (fun z : Σ i : Fin J.r, Fin (J.s i) => z.2.val) hh
            change j.val+1=m.val at hv
            omega
          · simp
        rw [hd]
        ring
      · rw [if_neg hm]
        have hd : c (J.b ⟨i,⟨m.val-1,
            lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩⟩) = d (J.b ⟨i,m⟩) := by
          dsimp only [c,d]
          by_cases h : j.val+1 < J.s i
          · rw [dif_pos h, dual_coordinate_delta, dual_coordinate_delta]
            have he : (⟨i,j⟩ : Σ i : Fin J.r, Fin (J.s i)) =
                ⟨i,⟨m.val-1,lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩⟩ ↔
                (⟨i,⟨j.val+1,h⟩⟩ : Σ i : Fin J.r, Fin (J.s i)) = ⟨i,m⟩ := by
              constructor
              · intro he
                have hv := congrArg (fun z : Σ i : Fin J.r, Fin (J.s i) => z.2.val) he
                change j.val=m.val-1 at hv
                have hm' : (⟨j.val+1,h⟩ : Fin (J.s i)) = m := by
                  apply Fin.ext
                  change j.val+1=m.val
                  omega
                rw [hm']
              · intro he
                have hv := congrArg (fun z : Σ i : Fin J.r, Fin (J.s i) => z.2.val) he
                change j.val+1=m.val at hv
                have hj' : j = (⟨m.val-1,
                    lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ : Fin (J.s i)) :=
                  by
                    apply Fin.ext
                    change j.val=m.val-1
                    omega
                rw [hj']
            rw [if_congr he rfl rfl]
          · rw [dif_neg h, LinearMap.zero_apply, dual_coordinate_delta]
            have hn : (⟨i,j⟩ : Σ i : Fin J.r, Fin (J.s i)) ≠
                ⟨i,⟨m.val-1,lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩⟩ := by
              intro he
              have hv := congrArg (fun z : Σ i : Fin J.r, Fin (J.s i) => z.2.val) he
              change j.val=m.val-1 at hv
              have hlt := m.isLt
              omega
            rw [if_neg hn]
        rw [hd]
        ring
    · have hz : c (J.b ⟨l,m⟩)=0 := by
        dsimp [c]
        rw [dual_coordinate_delta, if_neg]
        intro h
        exact hli (congrArg Sigma.fst h).symm
      have hd : d (J.b ⟨l,m⟩)=0 := by
        dsimp [d]
        split_ifs
        · rw [dual_coordinate_delta, if_neg]
          intro h
          exact hli (congrArg Sigma.fst h).symm
        · simp
      rw [hz,hd]
      simp only [mul_zero,zero_add,sub_zero]
      split_ifs with hm
      · simp
      · dsimp only [c]
        rw [dual_coordinate_delta,if_neg]
        intro h
        exact hli (congrArg Sigma.fst h).symm
  have hx := LinearMap.congr_fun he x
  change c ((T-a • (1 : Module.End K V)) x) = (J.a i-a)*c x+d x at hx
  by_cases h : j.val+1<J.s i
  · simpa [c,d,h] using hx
  · simpa [c,d,h] using hx

-- On a block with the wrong eigenvalue, the shifted operator is injective
-- on its coordinates: descend from the final coordinate to the first.
theorem jordan_wrong_block_injective (T : Module.End K V) (J : Pending.JordanData T)
    (a : K) (i : Fin J.r) (ha : J.a i ≠ a) (x : V)
    (hx : ∀ j : Fin (J.s i),
      J.b.coord ⟨i,j⟩ ((T-a • (1 : Module.End K V)) x)=0) :
    ∀ j : Fin (J.s i), J.b.coord ⟨i,j⟩ x=0 := by
  classical
  have h : ∀ n : ℕ, ∀ j : Fin (J.s i), J.s i-j.val=n →
      J.b.coord ⟨i,j⟩ x=0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro j hj
      have he := jordan_coord_shift T J a i j x
      rw [hx j] at he
      by_cases hs : j.val+1<J.s i
      · rw [dif_pos hs] at he
        have hlt : J.s i-(j.val+1)<n := by
          have hlt := j.isLt
          omega
        have hz := ih _ hlt ⟨j.val+1,hs⟩ rfl
        rw [hz,add_zero] at he
        exact (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr ha)
      · rw [dif_neg hs,add_zero] at he
        exact (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr ha)
  intro j
  exact h _ j rfl

theorem jordan_general_kernel_coordinate (T : Module.End K V) (J : Pending.JordanData T)
    (a : K) (k : ℕ) (x : V) (hx : ((T-a • (1 : Module.End K V))^k) x=0)
    (i : Fin J.r) (j : Fin (J.s i)) (hj : J.a i≠a ∨ k≤j.val) :
    J.b.coord ⟨i,j⟩ x=0 := by
  classical
  induction k generalizing x j with
  | zero =>
    have hx0 : x=0 := by simpa using hx
    simp [hx0]
  | succ k ih =>
    let A := T-a • (1 : Module.End K V)
    have hx' : (A^k) (A x)=0 := by
      change (A^(k+1)) x=0 at hx
      rw [pow_succ] at hx
      exact hx
    by_cases ha : J.a i=a
    · have hj' : k+1≤j.val := hj.resolve_left (not_not_intro ha)
      let p : Fin (J.s i) := ⟨j.val-1,lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      have hp : k≤p.val := by
        change k≤j.val-1
        omega
      have hz := ih (A x) hx' p (Or.inr hp)
      have he := jordan_coord_shift T J a i p x
      change J.b.coord ⟨i,p⟩ (A x)=_ at he
      rw [hz,ha,sub_self,zero_mul,zero_add] at he
      have hs : p.val+1<J.s i := by
        change j.val-1+1<J.s i
        have hlt := j.isLt
        omega
      rw [dif_pos hs] at he
      have hjp : (⟨p.val+1,hs⟩ : Fin (J.s i))=j := by
        apply Fin.ext
        change j.val-1+1=j.val
        omega
      rw [hjp] at he
      exact he.symm
    · apply jordan_wrong_block_injective T J a i ha x
      intro m
      exact ih (A x) hx' m (Or.inl ha)

noncomputable def jordanGeneralLength (T : Module.End K V) (J : Pending.JordanData T)
    (a : K) (k : ℕ) (i : Fin J.r) : ℕ :=
  if J.a i=a then min k (J.s i) else 0

theorem jordan_general_length_le (T : Module.End K V) (J : Pending.JordanData T)
    (a : K) (k : ℕ) (i : Fin J.r) :
    jordanGeneralLength T J a k i ≤ J.s i := by
  classical
  unfold jordanGeneralLength
  split_ifs
  · exact min_le_right _ _
  · omega

noncomputable def jordanGeneralEmbedding (T : Module.End K V) (J : Pending.JordanData T)
    (a : K) (k : ℕ) : (Σ i : Fin J.r, Fin (jordanGeneralLength T J a k i)) →
      (Σ i : Fin J.r, Fin (J.s i)) :=
  fun z => ⟨z.1,⟨z.2.val,z.2.isLt.trans_le (jordan_general_length_le T J a k z.1)⟩⟩

theorem jordan_general_embedding_injective (T : Module.End K V) (J : Pending.JordanData T)
    (a : K) (k : ℕ) : Function.Injective (jordanGeneralEmbedding T J a k) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  have hi : i=i' := congrArg Sigma.fst h
  subst i'
  have hv := congrArg (fun z : Σ i : Fin J.r, Fin (J.s i) => z.2.val) h
  have he : j=j' := Fin.ext hv
  subst j'
  rfl

theorem jordan_general_kernel_span (T : Module.End K V) (J : Pending.JordanData T)
    (a : K) (k : ℕ) :
    LinearMap.ker ((T-a • (1 : Module.End K V))^k) =
      Submodule.span K (Set.range (fun z => J.b (jordanGeneralEmbedding T J a k z))) := by
  classical
  apply le_antisymm
  · intro x hx
    have hx0 : ((T-a • (1 : Module.End K V))^k) x=0 := hx
    rw [← J.b.sum_repr x]
    apply Submodule.sum_mem
    rintro ⟨i,j⟩ _
    by_cases hj : J.a i=a ∧ j.val<k
    · let z : Σ i : Fin J.r, Fin (jordanGeneralLength T J a k i) :=
        ⟨i,⟨j.val,by simpa [jordanGeneralLength,hj.1] using lt_min hj.2 j.isLt⟩⟩
      have he : jordanGeneralEmbedding T J a k z = ⟨i,j⟩ := by
        congr
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨z,congrArg J.b he⟩
    · have hc : J.a i≠a ∨ k≤j.val := by
        by_cases ha : J.a i=a
        · exact Or.inr (Nat.le_of_not_gt fun h => hj ⟨ha,h⟩)
        · exact Or.inl ha
      have hz := jordan_general_kernel_coordinate T J a k x hx0 i j hc
      rw [Basis.coord_apply] at hz
      simp [hz]
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    have hj := j.isLt
    by_cases ha : J.a i=a
    · have hlen : jordanGeneralLength T J a k i = min k (J.s i) := by
        simp [jordanGeneralLength,ha]
      have hk : j.val<k := by
        calc
          j.val < jordanGeneralLength T J a k i := j.isLt
          _ = min k (J.s i) := hlen
          _ ≤ k := min_le_left _ _
      change ((T-a • (1 : Module.End K V))^k)
        (J.b ⟨i,⟨j.val,j.isLt.trans_le (jordan_general_length_le T J a k i)⟩⟩)=0
      have hA : T-a • (1 : Module.End K V) = T-J.a i • (1 : Module.End K V) := by
        rw [ha]
      rw [hA]
      exact (jordan_shift_power_kills_iff T J i _ k).mpr hk
    · simp [jordanGeneralLength,ha] at hj

theorem jordan_general_kernel_dimension (T : Module.End K V) (J : Pending.JordanData T)
    (a : K) (k : ℕ) :
    Module.finrank K (LinearMap.ker ((T-a • (1 : Module.End K V))^k)) =
      ∑ i : Fin J.r, if J.a i=a then min k (J.s i) else 0 := by
  classical
  rw [jordan_general_kernel_span T J a k]
  have hli : LinearIndependent K (fun z : Σ i : Fin J.r, Fin (jordanGeneralLength T J a k i) =>
      J.b (jordanGeneralEmbedding T J a k z)) :=
    J.b.linearIndependent.comp _ (jordan_general_embedding_injective T J a k)
  calc
    _ = Fintype.card (Σ i : Fin J.r, Fin (jordanGeneralLength T J a k i)) :=
      finrank_span_eq_card hli
    _ = _ := by
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro i _
      change Fintype.card (Fin (jordanGeneralLength T J a k i)) =
        jordanGeneralLength T J a k i
      first
      | exact Fintype.card_fin _
      | rw [← Nat.card_eq_fintype_card]
        exact Nat.card_fin _
      | convert Fintype.card_fin (jordanGeneralLength T J a k i) using 1

-- The nullity differences identify the multiplicity of each pair (eigenvalue,length).
theorem jordan_block_multiplicity_unique (T : Module.End K V)
    (J J' : Pending.JordanData T) (a : K) (k : ℕ) :
    (∑ i : Fin J.r, if J.a i=a ∧ J.s i=k then (1 : ℕ) else 0) =
    (∑ i : Fin J'.r, if J'.a i=a ∧ J'.s i=k then (1 : ℕ) else 0) := by
  classical
  let s : Fin J.r → ℕ := fun i => if J.a i=a then J.s i else 0
  let s' : Fin J'.r → ℕ := fun i => if J'.a i=a then J'.s i else 0
  have h (l : ℕ) : (∑ i : Fin J.r,min l (s i))=∑ i : Fin J'.r,min l (s' i) := by
    have h1 := jordan_general_kernel_dimension T J a l
    have h2 := jordan_general_kernel_dimension T J' a l
    have hs : (∑ i : Fin J.r,min l (s i)) =
        ∑ i : Fin J.r,if J.a i=a then min l (J.s i) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : J.a i=a <;> simp [s,hi]
    have hs' : (∑ i : Fin J'.r,min l (s' i)) =
        ∑ i : Fin J'.r,if J'.a i=a then min l (J'.s i) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : J'.a i=a <;> simp [s',hi]
    rw [hs,hs',← h1,← h2]
  have hc (l : ℕ) : (∑ i : Fin J.r,if l<s i then (1 : ℕ) else 0)=
      ∑ i : Fin J'.r,if l<s' i then (1 : ℕ) else 0 := by
    have h1 := jordan_nullity_difference s l
    have h2 := jordan_nullity_difference s' l
    have h3 := h l
    have h4 := h (l+1)
    omega
  cases k with
  | zero =>
    have h0 : ∀ i : Fin J.r, J.s i ≠ 0 := fun i => Nat.ne_of_gt (J.positive i)
    have h0' : ∀ i : Fin J'.r, J'.s i ≠ 0 := fun i => Nat.ne_of_gt (J'.positive i)
    simp [h0,h0']
  | succ k =>
    have h1 := jordan_exact_length_count s k
    have h2 := jordan_exact_length_count s' k
    have h3 := hc k
    have h4 := hc (k+1)
    have he : (∑ i : Fin J.r,if s i=k+1 then (1 : ℕ) else 0)=
        ∑ i : Fin J'.r,if s' i=k+1 then (1 : ℕ) else 0 := by omega
    have hs : (∑ i : Fin J.r,if s i=k+1 then (1 : ℕ) else 0)=
        ∑ i : Fin J.r,if J.a i=a ∧ J.s i=k+1 then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : J.a i=a <;> simp [s,hi]
    have hs' : (∑ i : Fin J'.r,if s' i=k+1 then (1 : ℕ) else 0)=
        ∑ i : Fin J'.r,if J'.a i=a ∧ J'.s i=k+1 then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : J'.a i=a <;> simp [s',hi]
    exact hs.symm.trans (he.trans hs')

theorem jordan_block_permutation (T : Module.End K V) (J J' : Pending.JordanData T) :
    ∃ e : Fin J.r ≃ Fin J'.r, ∀ i, J.s i=J'.s (e i) ∧ J.a i=J'.a (e i) := by
  classical
  let f : Fin J.r → K × ℕ := fun i => (J.a i,J.s i)
  let g : Fin J'.r → K × ℕ := fun i => (J'.a i,J'.s i)
  have hc (p : K × ℕ) : Fintype.card {i // f i=p} = Fintype.card {i // g i=p} := by
    rcases p with ⟨a,k⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have he := jordan_block_multiplicity_unique T J J' a k
    simpa [f,g,Finset.sum_ite,Finset.sum_const,Prod.mk.injEq] using he
  let E (p : K × ℕ) : {i // f i=p} ≃ {i // g i=p} :=
    Fintype.equivOfCardEq (hc p)
  let e := Equiv.ofFiberEquiv E
  refine ⟨e,?_⟩
  intro i
  have h := Equiv.ofFiberEquiv_map E i
  change (J'.a (e i),J'.s (e i))=(J.a i,J.s i) at h
  exact ⟨(congrArg Prod.snd h).symm,(congrArg Prod.fst h).symm⟩

end Jordan022

theorem complex_jordan_full {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) : Pending.ComplexJordanGoal T := by
  classical
  exact ⟨complex_jordan_exists T,jordan_block_permutation T⟩

#print axioms jordan_coord_shift
#print axioms jordan_wrong_block_injective
#print axioms jordan_general_kernel_coordinate
#print axioms jordan_general_length_le
#print axioms jordan_general_embedding_injective
#print axioms jordan_general_kernel_span
#print axioms jordan_general_kernel_dimension
#print axioms jordan_block_multiplicity_unique
#print axioms jordan_block_permutation
#print axioms complex_jordan_full


section Algebra023
variable {K : Type*} [Field K]

-- Lecture 8, Bezout identity: normalize the Euclidean gcd, retaining its
-- explicit Bezout coefficients.
theorem monic_gcd_full (p q : K[X]) : Pending.MonicGCDGoal p q := by
  classical
  intro hpq
  let g := EuclideanDomain.gcd p q
  have hg : g≠0 := by
    intro h
    have hp := EuclideanDomain.gcd_dvd_left p q
    have hq := EuclideanDomain.gcd_dvd_right p q
    change g ∣ p at hp
    change g ∣ q at hq
    rw [h,zero_dvd_iff] at hp hq
    exact hpq.elim (fun h => h hp) (fun h => h hq)
  let d := normalize g
  have hd : d.Monic := Polynomial.monic_normalize hg
  have hdp : d ∣ p := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left p q)
  have hdq : d ∣ q := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right p q)
  have hgreat : ∀ t : K[X], t ∣ p → t ∣ q → t ∣ d := by
    intro t hp hq
    exact dvd_normalize_iff.mpr (EuclideanDomain.dvd_gcd hp hq)
  obtain ⟨a,b,hab⟩ := bezout_gcd p q
  have hbez : ∃ a b : K[X], d=a*p+b*q := by
    refine ⟨(normUnit g : K[X])*a,(normUnit g : K[X])*b,?_⟩
    change normalize g=_
    rw [normalize_apply,show g=a*p+b*q from hab.symm]
    ring
  refine ⟨d,⟨hd,hdp,hdq,hgreat,hbez⟩,?_⟩
  intro d' h
  exact dvd_antisymm_of_normalize_eq h.1.normalize_eq_self hd.normalize_eq_self
    (hgreat d' h.2.1 h.2.2.1) (h.2.2.2.1 d hdp hdq)

end Algebra023

section Inner023
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

-- The Frobenius norm is exactly the product L2 norm of the basis images.
noncomputable def frobeniusImage
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) (T : E →ₗ[𝕜] F) :
    PiLp 2 (fun _ : Fin (Module.finrank 𝕜 E) => F) :=
  WithLp.toLp 2 (fun i => T (v i))

theorem frobenius_image_norm
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) (T : E →ₗ[𝕜] F) :
    ‖frobeniusImage v T‖ = Real.sqrt (Pending.FrobeniusSq T v) := by
  rw [PiLp.norm_eq_of_L2]
  rfl

theorem frobenius_norm_axioms_full
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) :
    Pending.FrobeniusNormAxiomsGoal (F := F) v := by
  change (∀ T : E →ₗ[𝕜] F, 0≤Real.sqrt (Pending.FrobeniusSq T v)) ∧
    (∀ T : E →ₗ[𝕜] F, Real.sqrt (Pending.FrobeniusSq T v)=0 ↔ T=0) ∧
    (∀ (a : 𝕜) (T : E →ₗ[𝕜] F), Real.sqrt (Pending.FrobeniusSq (a • T) v)=
      ‖a‖*Real.sqrt (Pending.FrobeniusSq T v)) ∧
    (∀ T R : E →ₗ[𝕜] F, Real.sqrt (Pending.FrobeniusSq (T+R) v)≤
      Real.sqrt (Pending.FrobeniusSq T v)+Real.sqrt (Pending.FrobeniusSq R v))
  simp_rw [← frobenius_image_norm]
  refine ⟨fun T => norm_nonneg _,?_,?_,?_⟩
  · intro T
    rw [norm_eq_zero]
    constructor
    · intro h
      apply v.toBasis.ext
      intro i
      have he := congrArg (fun z : PiLp 2 (fun _ : Fin (Module.finrank 𝕜 E) => F) => z i) h
      simpa [frobeniusImage] using he
    · intro h
      subst T
      ext i
      simp [frobeniusImage]
  · intro a T
    have h : frobeniusImage v (a • T)=a • frobeniusImage v T := by
      ext i
      rfl
    rw [h,norm_smul]
  · intro T R
    have h : frobeniusImage v (T+R)=frobeniusImage v T+frobeniusImage v R := by
      ext i
      rfl
    rw [h]
    exact norm_add_le _ _

-- Lecture 14: coefficients of a map expressed in its singular bases.
theorem svd_image_coordinate (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (u : OrthonormalBasis (Fin (Module.finrank 𝕜 F)) 𝕜 F)
    (hv : ∀ i j, (i : Fin (Module.finrank 𝕜 E)).val=(j : Fin (Module.finrank 𝕜 F)).val →
      i.val < Module.finrank 𝕜 T.range → T (v i)=(T.singularValues i : 𝕜) • u j)
    (hz : ∀ i, Module.finrank 𝕜 T.range≤(i : Fin (Module.finrank 𝕜 E)).val → T (v i)=0)
    (hr : Module.finrank 𝕜 T.range≤Module.finrank 𝕜 F)
    (i : Fin (Module.finrank 𝕜 E)) (hi : i.val<Module.finrank 𝕜 T.range) (x : E) :
    inner 𝕜 (u ⟨i.val,hi.trans_le hr⟩) (T x) =
      (T.singularValues i : 𝕜)*inner 𝕜 (v i) x := by
  classical
  let j : Fin (Module.finrank 𝕜 F) := ⟨i.val,hi.trans_le hr⟩
  change inner 𝕜 (u j) (T x)=_
  have hTx : T x=∑ l : Fin (Module.finrank 𝕜 E),inner 𝕜 (v l) x • T (v l) := by
    calc
      T x=T (∑ l : Fin (Module.finrank 𝕜 E),inner 𝕜 (v l) x • v l) :=
        congrArg T (v.sum_repr' x).symm
      _=_ := by simp only [map_sum,map_smul]
  rw [hTx,inner_sum]
  simp only [inner_smul_right]
  rw [Finset.sum_eq_single i]
  · rw [hv i j rfl hi,inner_smul_right,orthonormal_iff_ite.mp u.orthonormal j j]
    simp <;> ring
  · intro l _ hli
    by_cases hl : l.val<Module.finrank 𝕜 T.range
    · let m : Fin (Module.finrank 𝕜 F) := ⟨l.val,hl.trans_le hr⟩
      have hjm : j≠m := by
        intro he
        have hval := congrArg Fin.val he
        exact hli (Fin.ext hval.symm)
      rw [hv l m rfl hl,inner_smul_right,u.orthonormal.inner_eq_zero hjm]
      simp
    · rw [hz l (Nat.le_of_not_gt hl),inner_zero_right,mul_zero]
  · simp

theorem svd_synthesis_coordinate
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (c : Fin (Module.finrank 𝕜 E) → 𝕜) (i : Fin (Module.finrank 𝕜 E)) :
    inner 𝕜 (v i) (∑ l, c l • v l) = c i := by
  classical
  rw [inner_sum]
  simp only [inner_smul_right]
  rw [Finset.sum_eq_single i]
  · simp [orthonormal_iff_ite.mp v.orthonormal]
  · intro l _ hli
    rw [v.orthonormal.inner_eq_zero hli.symm,mul_zero]
  · simp

theorem least_squares_svd_formula_full (T : E →ₗ[𝕜] F) (b : F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (u : OrthonormalBasis (Fin (Module.finrank 𝕜 F)) 𝕜 F) :
    Pending.LeastSquaresSVDFormulaGoal T b v u := by
  classical
  intro hv hz hr
  let c : Fin (Module.finrank 𝕜 E) → 𝕜 := fun i =>
    if hi : i.val<Module.finrank 𝕜 T.range then
      inner 𝕜 (u ⟨i.val,hi.trans_le hr⟩) b / (T.singularValues i : 𝕜) else 0
  let x : E := ∑ i : Fin (Module.finrank 𝕜 E),
    if hi : i.val<Module.finrank 𝕜 T.range then
      (inner 𝕜 (u ⟨i.val,hi.trans_le hr⟩) b / (T.singularValues i : 𝕜)) • v i else 0
  change T.adjoint (T x)=T.adjoint b ∧
    ∀ y, T.adjoint (T y)=T.adjoint b → ‖x‖≤‖y‖
  have hx : x = ∑ i, c i • v i := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val<Module.finrank 𝕜 T.range <;> simp [c,hi]
  have hc (i : Fin (Module.finrank 𝕜 E)) : inner 𝕜 (v i) x=c i := by
    rw [hx]
    exact svd_synthesis_coordinate v c i
  have hs (i : Fin (Module.finrank 𝕜 E)) (hi : i.val<Module.finrank 𝕜 T.range) :
      (T.singularValues i : 𝕜)≠0 := by
    exact_mod_cast (ne_of_gt (T.singularValues_pos_iff_lt_finrank_range.mpr hi))
  have hTx (i : Fin (Module.finrank 𝕜 E)) (hi : i.val<Module.finrank 𝕜 T.range) :
      inner 𝕜 (u ⟨i.val,hi.trans_le hr⟩) (T x)=
        inner 𝕜 (u ⟨i.val,hi.trans_le hr⟩) b := by
    rw [svd_image_coordinate T v u hv hz hr i hi x,hc]
    simp only [c,dif_pos hi]
    field_simp [hs i hi]
  have hn : T.adjoint (T x)=T.adjoint b := by
    have h (i : Fin (Module.finrank 𝕜 E)) :
        inner 𝕜 (v i) (T.adjoint (T x))=inner 𝕜 (v i) (T.adjoint b) := by
      rw [← adjoint_relation T (v i) (T x),← adjoint_relation T (v i) b]
      by_cases hi : i.val<Module.finrank 𝕜 T.range
      · rw [hv i ⟨i.val,hi.trans_le hr⟩ rfl hi,inner_smul_left,inner_smul_left,hTx i hi]
      · rw [hz i (Nat.le_of_not_gt hi),inner_zero_left,inner_zero_left]
    rw [← v.sum_repr' (T.adjoint (T x)),← v.sum_repr' (T.adjoint b)]
    simp_rw [h]
  refine ⟨hn,?_⟩
  intro y hy
  have hTy : T y=T x := by
    have h := (normal_solution_difference T b x y hn).mp hy
    change T (y-x)=0 at h
    rw [map_sub,sub_eq_zero] at h
    exact h
  have he (i : Fin (Module.finrank 𝕜 E)) (hi : i.val<Module.finrank 𝕜 T.range) :
      inner 𝕜 (v i) y=inner 𝕜 (v i) x := by
    apply mul_left_cancel₀ (hs i hi)
    rw [← svd_image_coordinate T v u hv hz hr i hi y,
      ← svd_image_coordinate T v u hv hz hr i hi x,hTy]
  have hsq : ‖x‖^2≤‖y‖^2 := by
    rw [← parseval v x,← parseval v y]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i.val<Module.finrank 𝕜 T.range
    · rw [he i hi]
    · rw [hc]
      simp only [c,dif_neg hi,norm_zero,zero_pow (by decide : 2≠0)]
      positivity
  nlinarith [norm_nonneg x,norm_nonneg y]

end Inner023

#print axioms monic_gcd_full
#print axioms frobenius_image_norm
#print axioms frobenius_norm_axioms_full
#print axioms svd_image_coordinate
#print axioms svd_synthesis_coordinate
#print axioms least_squares_svd_formula_full


section Multiplicity024
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

-- Lecture 4, geometric multiplicity. This uses the library theorem;
-- it does not claim to formalize the particular printed determinant proof.
theorem geometric_multiplicity_full (T : Module.End K V) (a : K) :
    Pending.GeometricMultiplicityGoal T a :=
  LinearMap.finrank_eigenspace_le T a

theorem jordan_block_size_le_finrank (T : Module.End K V)
    (J : Pending.JordanData T) (i : Fin J.r) :
    J.s i ≤ Module.finrank K V := by
  classical
  let f : Fin (J.s i) → (Σ j : Fin J.r, Fin (J.s j)) := fun j => ⟨i,j⟩
  have hf : Function.Injective f := by
    intro j j' h
    apply Fin.ext
    exact congrArg (fun z : Σ j : Fin J.r, Fin (J.s j) => z.2.val) h
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin,← Module.finrank_eq_card_basis J.b] at hc
  exact hc

-- Lecture 9, first half of the polynomial corollary: the algebraic
-- multiplicity is the dimension of the maximal generalized eigenspace.
theorem jordan_charpoly_multiplicity [DecidableEq K] (T : Module.End K V)
    (J : Pending.JordanData T) (a : K) :
    Polynomial.rootMultiplicity a T.charpoly =
      ∑ i : Fin J.r, if J.a i=a then J.s i else 0 := by
  classical
  rw [← LinearMap.finrank_maxGenEigenspace_eq T a, generalized_eigenspace_kernel]
  rw [jordan_general_kernel_dimension T J a (Module.finrank K V)]
  apply Finset.sum_congr rfl
  intro i _
  rw [min_eq_right (jordan_block_size_le_finrank T J i)]

end Multiplicity024

#print axioms geometric_multiplicity_full
#print axioms jordan_block_size_le_finrank
#print axioms jordan_charpoly_multiplicity


section Algebra025
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

-- Lecture 7: the direct-sum characterization of an eigenbasis, over any field.
theorem diagonalizable_iff_eigenspaces_span (T : Module.End K V) :
    Pending.DiagonalizableGoal T ↔ (⨆ a, T.eigenspace a)=⊤ := by
  classical
  constructor
  · rintro ⟨b,d,hd⟩
    exact eigenbasis_spans_eigenspaces T b d hd
  · intro h
    let A : K → Submodule K V := T.eigenspace
    have hA : DirectSum.IsInternal A :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top T.eigenspaces_iSupIndep h
    let I := Σ a : K, Fin (Module.finrank K (A a))
    let b : Basis I K V := hA.collectedBasis (fun a => Module.finBasis K (A a))
    letI : Finite I := Module.Finite.finite_basis b
    letI : Fintype I := Fintype.ofFinite I
    let e : I ≃ Fin (Module.finrank K V) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin,Module.finrank_eq_card_basis b])
    refine ⟨b.reindex e,fun i => (e.symm i).1,?_⟩
    intro i
    rw [Basis.reindex_apply]
    apply Module.End.mem_eigenspace_iff.mp
    change b (e.symm i) ∈ A (e.symm i).1
    exact hA.collectedBasis_mem (fun a => Module.finBasis K (A a)) (e.symm i)

end Algebra025

section Inner025
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

-- Lecture 10: equality in Cauchy--Schwarz, including zero vectors.
theorem cauchy_schwarz_equality_full (x y : E) :
    Pending.CSFullEqualityGoal (𝕜 := 𝕜) x y := by
  classical
  change (‖inner 𝕜 x y‖=‖x‖*‖y‖) ↔ ¬ LinearIndependent 𝕜 (![x,y] : Fin 2 → E)
  by_cases hx : x=0
  · subst x
    have hdep : ¬ LinearIndependent 𝕜 (![0,y] : Fin 2 → E) := by
      intro h
      exact h.ne_zero (0 : Fin 2) (by simp)
    simp [hdep]
  · by_cases hy : y=0
    · subst y
      have hdep : ¬ LinearIndependent 𝕜 (![x,0] : Fin 2 → E) := by
        intro h
        exact h.ne_zero (1 : Fin 2) (by simp)
      simp [hdep]
    · rw [cauchy_schwarz_equality x y hx hy, LinearIndependent.pair_iff' hx]
      constructor
      · rintro ⟨a,ha,he⟩ h
        exact h a he.symm
      · intro h
        push_neg at h
        obtain ⟨a,he⟩ := h
        refine ⟨a,?_,he.symm⟩
        intro ha
        exact hy (by simpa [ha] using he.symm)

-- Lecture 12: unitary operators are exactly the maps carrying an
-- orthonormal basis to an orthonormal basis.
theorem unitary_basis_full (T : E →ₗ[𝕜] E) : Pending.UnitaryBasisGoal T := by
  classical
  constructor
  · intro h
    have hi := (unitary_criterion_full T).mp h
    have hl : Function.LeftInverse T.adjoint T := fun x => LinearMap.congr_fun h.1 x
    have hr : Function.RightInverse T.adjoint T := fun x => LinearMap.congr_fun h.2 x
    let e : E ≃ₗ[𝕜] E := LinearEquiv.ofBijective T ⟨hl.injective,hr.surjective⟩
    let L : E ≃ₗᵢ[𝕜] E := e.isometryOfInner (by
      intro x y
      exact hi x y)
    let b := stdOrthonormalBasis 𝕜 E
    refine ⟨b,b.map L,?_⟩
    intro i
    change T (b i)=(b.map L) i
    rw [OrthonormalBasis.map_apply]
    rfl
  · rintro ⟨b,c,h⟩
    have ha : T.adjoint.comp T=1 := by
      apply b.toBasis.ext
      intro i
      change T.adjoint (T (b i))=b i
      apply b.toBasis.repr.injective
      ext j
      simp only [OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply]
      rw [LinearMap.adjoint_inner_right,h i,h j]
      rw [orthonormal_iff_ite.mp c.orthonormal,orthonormal_iff_ite.mp b.orthonormal]
    have hl : Function.LeftInverse T.adjoint T := fun x => LinearMap.congr_fun ha x
    have hs := (LinearMap.injective_iff_surjective (f := T)).mp hl.injective
    refine ⟨ha,?_⟩
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hs y
    change T (T.adjoint (T x))=T x
    rw [hl x]

end Inner025

#print axioms diagonalizable_iff_eigenspaces_span
#print axioms cauchy_schwarz_equality_full
#print axioms unitary_basis_full


-- Lectures 11, 12 and 15. The Gram convention here is linear in the
-- second argument, as in Mathlib, rather than the printed convention.
set_option maxRecDepth 2048

section Gram030
open scoped ComplexOrder
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem gram_matrix_adjoint_full {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (b : Basis ι 𝕜 E) (c : Basis κ 𝕜 F) (T : E →ₗ[𝕜] F) :
    Pending.GramMatrixGoal b c T := by
  classical
  let G : Matrix ι ι 𝕜 := Matrix.gram 𝕜 b
  let H : Matrix κ κ 𝕜 := Matrix.gram 𝕜 c
  let A := LinearMap.toMatrix b c T
  let B := LinearMap.toMatrix c b T.adjoint
  change IsUnit G ∧ B=G⁻¹*A.conjTranspose*H
  have hG : IsUnit G := (Matrix.posDef_gram_of_linearIndependent b.linearIndependent).isUnit
  have he : G*B=A.conjTranspose*H := by
    ext i j
    have hB : T.adjoint (c j) = ∑ l : ι, B l j • b l := by
      simpa only [B,LinearMap.toMatrix_apply] using (b.sum_repr (T.adjoint (c j))).symm
    have hA : T (b i) = ∑ l : κ, A l i • c l := by
      simpa only [A,LinearMap.toMatrix_apply] using (c.sum_repr (T (b i))).symm
    calc
      (G*B) i j = inner 𝕜 (b i) (T.adjoint (c j)) := by
        rw [hB,inner_sum,Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro l _
        change inner 𝕜 (b i) (b l)*B l j=inner 𝕜 (b i) (B l j • b l)
        rw [inner_smul_right,mul_comm]
      _ = inner 𝕜 (T (b i)) (c j) := (adjoint_relation T (b i) (c j)).symm
      _ = (A.conjTranspose*H) i j := by
        rw [hA,sum_inner,Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro l _
        rw [inner_smul_left]
        rfl
  refine ⟨hG,?_⟩
  calc
    B = (G⁻¹ * G) * B := by rw [Matrix.nonsing_inv_mul G ((G.isUnit_iff_isUnit_det).mp hG),Matrix.one_mul]
    _ = G⁻¹ * (G * B) := Matrix.mul_assoc _ _ _
    _ = G⁻¹ * (A.conjTranspose * H) := by rw [he]
    _ = G⁻¹ * A.conjTranspose * H := (Matrix.mul_assoc _ _ _).symm

end Gram030

section Orthogonal030
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

theorem orthogonal_spectral_sum_full (T : E →ₗ[𝕜] E) :
    Pending.OrthogonalSpectralSumGoal T := by
  classical
  intro h
  have hn := orthonormal_eigenbasis_implies_normal T h
  obtain ⟨b,d,hd⟩ := h
  let S : Finset 𝕜 := Finset.univ.image d
  let e : ↥S ≃ Fin (Fintype.card ↥S) := Fintype.equivFin _
  let a : Fin (Fintype.card ↥S) → 𝕜 := fun i => (e.symm i).val
  have ha : Function.Injective a := Subtype.coe_injective.comp e.symm.injective
  have hmem (i : Fin (Fintype.card ↥S)) : ∃ j, d j=a i := by
    have hi : a i ∈ S := (e.symm i).property
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    exact ⟨j,hj⟩
  have hidx (j : Fin (Module.finrank 𝕜 E)) :
      ∃ i, a i=d j := by
    let z : ↥S := ⟨d j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
    exact ⟨e z,by simp [a,z]⟩
  refine ⟨Fintype.card ↥S,a,ha,?_,?_,normal_orthogonal_eigenspaces T hn⟩
  · intro i
    obtain ⟨j,hj⟩ := hmem i
    rw [← hj]
    intro hbot
    change Module.End.eigenspace T (d j)=⊥ at hbot
    have hb : b j ∈ Module.End.eigenspace T (d j) := Module.End.mem_eigenspace_iff.mpr (hd j)
    rw [hbot,Submodule.mem_bot] at hb
    exact b.orthonormal.ne_zero j hb
  · have hp (i : Fin (Fintype.card ↥S)) (j : Fin (Module.finrank 𝕜 E)) :
        (Module.End.eigenspace T (a i)).starProjection (b j) =
          if a i=d j then b j else 0 := by
      by_cases hij : a i=d j
      · rw [if_pos hij,hij]
        exact Submodule.starProjection_eq_self_iff.mpr (Module.End.mem_eigenspace_iff.mpr (hd j))
      · rw [if_neg hij]
        have hj : b j ∈ (Module.End.eigenspace T (a i))ᗮ := by
          intro y hy
          exact normal_distinct_eigenvectors_orthogonal T hn _ _ hij y (b j)
            (Module.End.mem_eigenspace_iff.mp hy) (hd j)
        have hz : b j ∈ (Module.End.eigenspace T (a i)).starProjection.ker := by
          rw [Submodule.ker_starProjection]
          exact hj
        exact hz
    let P : Fin (Fintype.card ↥S) → (E →ₗ[𝕜] E) :=
      fun i => (Module.End.eigenspace T (a i)).starProjection.toLinearMap
    have he : T=∑ i,a i • P i := by
      apply b.toBasis.ext
      intro j
      change T (b j) = (∑ i,a i • P i) (b j)
      rw [hd j,LinearMap.sum_apply]
      simp only [LinearMap.smul_apply]
      obtain ⟨i,hi⟩ := hidx j
      rw [Finset.sum_eq_single i]
      · change d j • b j = a i • (Module.End.eigenspace T (a i)).starProjection (b j)
        rw [hp,if_pos hi,hi]
      · intro l _ hl
        change a l • (Module.End.eigenspace T (a l)).starProjection (b j)=0
        rw [hp,if_neg]
        · simp
        · intro heq
          exact hl (ha (heq.trans hi.symm))
      · simp
    intro x
    have hx := LinearMap.congr_fun he x
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,P,
      ContinuousLinearMap.coe_coe] using hx

end Orthogonal030

section Principal030
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem principal_axes_full (A : Matrix n n ℝ) : Pending.PrincipalAxesGoal A := by
  classical
  intro hA
  have hH : A.IsHermitian := by
    change A.conjTranspose=A
    simpa using hA
  let Q : Matrix n n ℝ := hH.eigenvectorUnitary
  let d : n → ℝ := hH.eigenvalues
  have hQtQ : Q.transpose*Q=1 := by
    simpa only [Q,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hQQt : Q*Q.transpose=1 := by
    simpa only [Q,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hD : Q.transpose*A*Q=Matrix.diagonal d := by
    have he := hH.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Q,d,Unitary.conjStarAlgAut_apply,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using he
  have hq (y : n → ℝ) :
      dotProduct (Matrix.mulVec Q y) (Matrix.mulVec A (Matrix.mulVec Q y)) =
        ∑ i,d i*(y i)^2 := by
    calc
      _ = dotProduct y (Matrix.mulVec Q.transpose (Matrix.mulVec A (Matrix.mulVec Q y))) := by
        symm
        rw [Matrix.dotProduct_transpose_mulVec Q y _,dotProduct_comm]
      _ = dotProduct y (Matrix.mulVec (Q.transpose*A*Q) y) := by
        rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
      _ = _ := by rw [hD,principal_axis_diagonal]
  have hleft (y : n → ℝ) : Matrix.mulVec Q.transpose (Matrix.mulVec Q y)=y := by
    rw [Matrix.mulVec_mulVec,hQtQ,Matrix.one_mulVec]
  have hright (x : n → ℝ) : Matrix.mulVec Q (Matrix.mulVec Q.transpose x)=x := by
    rw [Matrix.mulVec_mulVec,hQQt,Matrix.one_mulVec]
  refine ⟨Q,d,hQtQ,hQQt,hD,hq,?_⟩
  constructor
  · intro h i
    let y : n → ℝ := Pi.single i 1
    have hy : y≠0 := by
      intro hz
      have he := congrFun hz i
      simp [y] at he
    have hQy : Matrix.mulVec Q y≠0 := by
      intro hz
      apply hy
      rw [← hleft y,hz,Matrix.mulVec_zero]
    have hp := h (Matrix.mulVec Q y) hQy
    rw [hq] at hp
    have he : (∑ j,d j*(y j)^2)=d i := by
      rw [Finset.sum_eq_single i]
      · simp [y]
      · intro j _ hj
        simp [y,Pi.single_apply,hj]
      · simp
    rwa [he] at hp
  · intro h x hx
    let y := Matrix.mulVec Q.transpose x
    have hy : y≠0 := by
      intro hz
      apply hx
      rw [← hright x,show Matrix.mulVec Q.transpose x=0 from hz,Matrix.mulVec_zero]
    have hxy : Matrix.mulVec Q y=x := hright x
    rw [← hxy,hq]
    obtain ⟨i,hi⟩ : ∃ i,y i≠0 := by
      by_contra! hzero
      apply hy
      funext j
      exact hzero j
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (le_of_lt (h j)) (sq_nonneg _)
    · exact ⟨i,Finset.mem_univ _,mul_pos (h i) (sq_pos_of_ne_zero hi)⟩

end Principal030

#print axioms gram_matrix_adjoint_full
#print axioms orthogonal_spectral_sum_full
#print axioms principal_axes_full


-- Lectures 7 and 8: pairwise coprime primary factors and polynomial
-- spectral projections. No algebraic-closure hypothesis is added.
section Primary031
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem coprime_linear_factors (a b : K) (h : a≠b) :
    IsCoprime (X-C a) (X-C b) :=
  Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit

theorem kernel_product_le_iSup {ι : Type*} (T : Module.End K V)
    (p : ι → K[X]) (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (S : Finset ι) :
    LinearMap.ker (aeval T (∏ i ∈ S,p i)) ≤ ⨆ i,LinearMap.ker (aeval T (p i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,map_one]
    have hz : LinearMap.ker (1 : Module.End K V)=⊥ := by
      change LinearMap.ker (LinearMap.id : V →ₗ[K] V)=⊥
      simp
    rw [hz]
    exact bot_le
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,coprime_kernel_sup T _ _]
    · exact sup_le (le_iSup (fun j => LinearMap.ker (aeval T (p j))) i) ih
    · exact IsCoprime.prod_right (fun j hj => hp (by intro h; subst j; exact hi hj))

theorem aeval_linear_power (T : Module.End K V) (a : K) (s : ℕ) :
    aeval T ((X-C a)^s)=(T-a • (1 : Module.End K V))^s := by
  rw [map_pow,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]

theorem primary_decomposition_full [FiniteDimensional K V] (T : Module.End K V)
    {r : ℕ} (a : Fin r → K) (s : Fin r → ℕ) :
    Pending.PrimaryDecompositionGoal T a s := by
  classical
  intro ha hs hm
  let p : Fin r → K[X] := fun i => (X-C (a i))^(s i)
  let G : Fin r → Submodule K V := fun i => LinearMap.ker ((T-a i • 1)^(s i))
  have hp : Pairwise (fun i j => IsCoprime (p i) (p j)) := by
    intro i j hij
    exact (coprime_linear_factors (a i) (a j) (ha.ne hij)).pow
  have hG (i : Fin r) : LinearMap.ker (aeval T (p i))=G i := by
    rw [show p i=(X-C (a i))^(s i) from rfl,aeval_linear_power]
  have htop : (⨆ i,G i)=⊤ := by
    have h := kernel_product_le_iSup T p hp Finset.univ
    have hm' : (∏ i ∈ Finset.univ,p i)=minpoly K T := hm.symm
    rw [hm',minpoly.aeval,LinearMap.ker_zero] at h
    simp_rw [hG] at h
    exact top_unique h
  have hind : iSupIndep G := by
    apply (T.independent_maxGenEigenspace.comp ha).mono
    intro i
    change LinearMap.ker ((T-a i • 1)^(s i)) ≤ T.maxGenEigenspace (a i)
    rw [← Module.End.genEigenspace_nat]
    exact T.genEigenspace_le_maximal (a i) (s i)
  refine ⟨htop,hind,?_,?_⟩
  · intro i x hx
    change x ∈ G i at hx
    change T x ∈ G i
    rw [← hG i] at hx ⊢
    exact polynomial_kernel_invariant T (p i) x hx
  · intro i x hx
    exact hx

theorem eigenspace_kernel_shift (T : Module.End K V) (a : K) :
    Module.End.eigenspace T a=LinearMap.ker (T-a • (1 : Module.End K V)) := by
  ext x
  rw [Module.End.mem_eigenspace_iff,LinearMap.mem_ker,LinearMap.sub_apply]
  change T x=a • x ↔ T x-a • x=0
  exact sub_eq_zero.symm

theorem split_distinct_eigenspaces_span [FiniteDimensional K V] (T : Module.End K V)
    {r : ℕ} (a : Fin r → K) (ha : Function.Injective a)
    (hm : minpoly K T=∏ i,(X-C (a i))) :
    (⨆ i,Module.End.eigenspace T (a i))=⊤ := by
  classical
  by_cases hr : r=0
  · subst r
    have hm1 : minpoly K T=1 := by simpa using hm
    have h1 : (1 : Module.End K V)=0 := by
      simpa [hm1] using minpoly.aeval K T
    apply top_unique
    intro x _
    have hx : x=0 := LinearMap.congr_fun h1 x
    rw [hx]
    exact Submodule.zero_mem _
  · let e : Fin r → K[X] := fun i => Lagrange.basis Finset.univ a i
    have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
      ⟨⟨0,Nat.pos_of_ne_zero hr⟩,Finset.mem_univ _⟩
    have hs : (∑ i,e i)=1 := Lagrange.sum_basis ha.injOn hne
    have hmemb (i : Fin r) (x : V) : aeval T (e i) x ∈ Module.End.eigenspace T (a i) := by
      let c : K[X] := ∏ j ∈ Finset.univ.erase i,C ((a i-a j)⁻¹)
      have hp : (X-C (a i))*e i=minpoly K T*c := by
        dsimp [e,Lagrange.basis,Lagrange.basisDivisor,c]
        rw [Finset.prod_mul_distrib,hm,
          ← Finset.mul_prod_erase Finset.univ (fun j => X-C (a j)) (Finset.mem_univ i)]
        ring
      have hz : aeval T ((X-C (a i))*e i)=0 := by
        rw [hp,map_mul,minpoly.aeval,zero_mul]
      rw [eigenspace_kernel_shift,LinearMap.mem_ker]
      rw [map_mul,show aeval T (X-C (a i))=T-a i • (1 : Module.End K V) by
        simp [Algebra.algebraMap_eq_smul_one]] at hz
      exact LinearMap.congr_fun hz x
    have hsum : (∑ i,aeval T (e i))=1 := by
      rw [← map_sum,hs,map_one]
    apply top_unique
    intro x _
    have hx : (∑ i,aeval T (e i) x)=x := by
      have hh := LinearMap.congr_fun hsum x
      change (∑ i,aeval T (e i)) x=x at hh
      simpa only [LinearMap.sum_apply] using hh
    rw [← hx]
    apply Submodule.sum_mem
    intro i _
    exact le_iSup (fun j => Module.End.eigenspace T (a j)) i (hmemb i x)

theorem diagonalization_criterion_full [FiniteDimensional K V] (T : Module.End K V) :
    Pending.DiagonalizationCriterionGoal T := by
  classical
  refine ⟨diagonalizable_iff_eigenspaces_span T,?_⟩
  constructor
  · rintro ⟨b,d,hd⟩
    let S : Finset K := Finset.univ.image d
    let e : ↥S ≃ Fin (Fintype.card ↥S) := Fintype.equivFin _
    let a : Fin (Fintype.card ↥S) → K := fun i => (e.symm i).val
    have ha : Function.Injective a := Subtype.coe_injective.comp e.symm.injective
    let p : K[X] := ∏ i,(X-C (a i))
    have hpa : aeval T p=0 := by
      apply b.ext
      intro j
      rw [eigenvector_polynomial T p (d j) (b j) (hd j)]
      let z : ↥S := ⟨d j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
      have h : a (e z)=d j := by simp [a,z]
      have hz : p.eval (d j)=0 := by
        dsimp [p]
        rw [Polynomial.eval_prod]
        apply Finset.prod_eq_zero (Finset.mem_univ (e z))
        simp [h]
      rw [hz,zero_smul,LinearMap.zero_apply]
    have hdvd : minpoly K T ∣ p := (minpoly_divisibility T p).mp hpa
    have hpdvd : p ∣ minpoly K T := by
      apply Fintype.prod_dvd_of_coprime
      · intro i j hij
        exact coprime_linear_factors _ _ (ha.ne hij)
      · intro i
        apply Polynomial.dvd_iff_isRoot.mpr
        have hi : a i ∈ S := (e.symm i).property
        obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
        rw [← hj]
        exact eigenvalue_minpoly_root T (d j) (b j) (b.ne_zero j) (hd j)
    have hmonic : p.Monic := Polynomial.monic_prod_X_sub_C a Finset.univ
    refine ⟨Fintype.card ↥S,a,ha,?_⟩
    exact dvd_antisymm_of_normalize_eq (minpoly_monic T).normalize_eq_self
      hmonic.normalize_eq_self hdvd hpdvd
  · rintro ⟨r,a,ha,hm⟩
    apply (diagonalizable_iff_eigenspaces_span T).mpr
    apply top_unique
    rw [← split_distinct_eigenspaces_span T a ha hm]
    exact iSup_le (fun i => le_iSup (Module.End.eigenspace T) (a i))

-- Equality of two operators is tested on the eigenspaces in a spanning
-- family; this is the comparison of actions used in the printed proof.
theorem linear_map_eq_on_spanning_eigenspaces {r : ℕ} (T : Module.End K V)
    (a : Fin r → K) (ht : (⨆ i,Module.End.eigenspace T (a i))=⊤)
    (A B : Module.End K V)
    (h : ∀ i x, T x=a i • x → A x=B x) : A=B := by
  have hk : (⨆ i,Module.End.eigenspace T (a i)) ≤ LinearMap.ker (A-B) := by
    apply iSup_le
    intro i x hx
    change A x-B x=0
    exact sub_eq_zero.mpr (h i x (Module.End.mem_eigenspace_iff.mp hx))
  rw [ht] at hk
  ext x
  have hx : x ∈ LinearMap.ker (A-B) := hk (Submodule.mem_top)
  change A x-B x=0 at hx
  exact sub_eq_zero.mp hx

theorem lagrange_eval_delta {r : ℕ} (a : Fin r → K) (ha : Function.Injective a)
    (i j : Fin r) :
    (Lagrange.basis Finset.univ a i).eval (a j)=if i=j then 1 else 0 := by
  classical
  by_cases h : i=j
  · subst j
    rw [if_pos rfl]
    exact Lagrange.eval_basis_self ha.injOn (Finset.mem_univ i)
  · rw [if_neg h]
    exact Lagrange.eval_basis_of_ne h (Finset.mem_univ j)

theorem spectral_projection_full [FiniteDimensional K V] (T : Module.End K V)
    {r : ℕ} (a : Fin r → K) : Pending.SpectralProjectionGoal T a := by
  classical
  intro ha hm
  have ht := split_distinct_eigenspaces_span T a ha hm
  let P : Fin r → Module.End K V := fun i => aeval T (Lagrange.basis Finset.univ a i)
  have hP (i j : Fin r) (x : V) (hx : T x=a j • x) :
      P i x=if i=j then x else 0 := by
    change aeval T (Lagrange.basis Finset.univ a i) x=_
    rw [eigenvector_polynomial T _ _ _ hx,lagrange_eval_delta a ha]
    split_ifs <;> simp
  refine ⟨P,fun i => rfl,?_,?_,?_,?_⟩
  · intro i
    have hc : T*P i=a i • P i := by
      apply linear_map_eq_on_spanning_eigenspaces T a ht
      intro j x hx
      change T (P i x)=a i • P i x
      rw [hP i j x hx]
      split_ifs with h
      · simpa [h] using hx
      · simp
    apply le_antisymm
    · rintro y ⟨x,rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      exact LinearMap.congr_fun hc x
    · intro x hx
      exact ⟨x,by simpa using hP i i x (Module.End.mem_eigenspace_iff.mp hx)⟩
  · intro i j
    apply linear_map_eq_on_spanning_eigenspaces T a ht
    intro l x hx
    change P i (P j x)=(if i=j then P i else 0) x
    rw [hP j l x hx]
    by_cases hj : j=l
    · subst l
      rw [if_pos rfl,hP i j x hx]
      by_cases hij : i=j
      · subst i
        simpa using (hP j j x hx).symm
      · simp [hij]
    · rw [if_neg hj,map_zero]
      by_cases hij : i=j
      · subst i
        simp [hP j l x hx,hj]
      · simp [hij]
  · apply linear_map_eq_on_spanning_eigenspaces T a ht
    intro j x hx
    rw [LinearMap.sum_apply]
    change (∑ i,P i x)=x
    simp_rw [hP _ j x hx]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  · intro p
    apply linear_map_eq_on_spanning_eigenspaces T a ht
    intro j x hx
    rw [eigenvector_polynomial T p _ _ hx,LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    simp_rw [hP _ j x hx]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp

end Primary031

#print axioms coprime_linear_factors
#print axioms kernel_product_le_iSup
#print axioms aeval_linear_power
#print axioms primary_decomposition_full
#print axioms eigenspace_kernel_shift
#print axioms split_distinct_eigenspaces_span
#print axioms diagonalization_criterion_full
#print axioms linear_map_eq_on_spanning_eigenspaces
#print axioms lagrange_eval_delta
#print axioms spectral_projection_full


-- Lecture 6. Prefixes of a basis and complete invariant flags.
section Flags032
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ}

noncomputable def basisPrefix (b : Basis (Fin n) K V) (j : Fin (n+1)) : Submodule K V :=
  Submodule.span K (Set.range (fun i : Fin j.val => b (Fin.castLE (by omega : j.val ≤ n) i)))

theorem basis_prefix_monotone (b : Basis (Fin n) K V) : Monotone (basisPrefix b) := by
  intro j k hjk
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply Submodule.subset_span
  let l : Fin k.val := ⟨i.val,i.isLt.trans_le hjk⟩
  exact ⟨l,by congr⟩

theorem basis_prefix_finrank (b : Basis (Fin n) K V) (j : Fin (n+1)) :
    Module.finrank K (basisPrefix b j)=j.val := by
  have hinj : Function.Injective (Fin.castLE (by omega : j.val ≤ n)) := by
    intro i l h
    apply Fin.ext
    exact congrArg (fun z : Fin n => z.val) h
  have hli : LinearIndependent K
      (fun i : Fin j.val => b (Fin.castLE (by omega : j.val ≤ n) i)) :=
    b.linearIndependent.comp _ hinj
  change Module.finrank K (Submodule.span K (Set.range (fun i : Fin j.val => b (Fin.castLE (by omega : j.val ≤ n) i))))=j.val
  rw [finrank_span_eq_card hli,Fintype.card_fin]

theorem basis_mem_prefix_iff (b : Basis (Fin n) K V) (j : Fin (n+1)) (i : Fin n) :
    b i ∈ basisPrefix b j ↔ i.val < j.val := by
  classical
  constructor
  · intro h
    by_contra! hi
    have hk : basisPrefix b j ≤ LinearMap.ker (b.coord i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      change b.coord i (b (Fin.castLE (by omega : j.val ≤ n) l))=0
      rw [dual_coordinate_delta,if_neg]
      intro he
      have he' := congrArg Fin.val he
      change i.val=l.val at he'
      have hl := l.isLt
      omega
    have hz := hk h
    change b.coord i (b i)=0 at hz
    rw [dual_coordinate_delta,if_pos rfl] at hz
    exact one_ne_zero hz
  · intro h
    apply Submodule.subset_span
    exact ⟨⟨i.val,h⟩,by congr⟩

theorem basis_prefix_coordinate_zero (b : Basis (Fin n) K V) (j : Fin (n+1))
    (x : V) (hx : x ∈ basisPrefix b j) (i : Fin n) (hi : j.val ≤ i.val) :
    b.repr x i=0 := by
  classical
  have hk : basisPrefix b j ≤ LinearMap.ker (b.coord i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    change b.coord i (b (Fin.castLE (by omega : j.val ≤ n) l))=0
    rw [dual_coordinate_delta,if_neg]
    intro he
    have he' := congrArg Fin.val he
    change i.val=l.val at he'
    have hl := l.isLt
    omega
  have hz := hk hx
  change b.coord i x=0 at hz
  simpa only [Basis.coord_apply] using hz

theorem triangular_basis_gives_flag [FiniteDimensional K V] (T : Module.End K V) :
    Pending.TriangularBasisGoal T → Pending.InvariantFlagGoal T := by
  classical
  rintro ⟨b,hb⟩
  refine ⟨basisPrefix b,basis_prefix_monotone b,fun j => ⟨basis_prefix_finrank b j,?_⟩⟩
  have hgen (i : Fin (Module.finrank K V)) (hi : i.val < j.val) :
      T (b i) ∈ basisPrefix b j := by
    rw [← b.sum_repr (T (b i))]
    apply Submodule.sum_mem
    intro l _
    by_cases hl : l.val < j.val
    · exact Submodule.smul_mem _ _ ((basis_mem_prefix_iff b j l).mpr hl)
    · have hlt : i < l := by
        change i.val < l.val
        omega
      have hz := hb l i hlt
      rw [LinearMap.toMatrix_apply] at hz
      simp [hz]
  have hmap : basisPrefix b j ≤ (basisPrefix b j).comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply hgen
    exact i.isLt
  intro x hx
  exact hmap hx

-- Choose one vector at each strict step, and prove independence of all
-- initial segments. Equal dimensions then identify their spans with the flag.
theorem flag_gives_triangular_basis [FiniteDimensional K V] (T : Module.End K V) :
    Pending.InvariantFlagGoal T → Pending.TriangularBasisGoal T := by
  classical
  rintro ⟨U,hU,h⟩
  let n := Module.finrank K V
  have hstep (i : Fin n) : ∃ x : V, x ∈ U i.succ ∧ x ∉ U i.castSucc := by
    have hle : U i.castSucc ≤ U i.succ := hU (by
      change i.val ≤ i.val+1
      omega)
    have hne : U i.castSucc≠U i.succ := by
      intro he
      have he' := congrArg (fun S : Submodule K V => Module.finrank K S) he
      rw [(h i.castSucc).1,(h i.succ).1] at he'
      change i.val=i.val+1 at he'
      omega
    exact SetLike.exists_of_lt (lt_of_le_of_ne hle hne)
  choose v hv hvnot using hstep
  have hprefix (k : ℕ) (hk : k ≤ n) :
      Submodule.span K (Set.range (fun i : Fin k => v (Fin.castLE hk i))) ≤
        U ⟨k,by omega⟩ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply hU (show (Fin.castLE hk i).succ ≤ (⟨k,by omega⟩ : Fin (n+1)) by
      change i.val+1 ≤ k
      have hi := i.isLt
      omega)
    exact hv _
  have hli (k : ℕ) (hk : k ≤ n) :
      LinearIndependent K (fun i : Fin k => v (Fin.castLE hk i)) := by
    induction k with
    | zero => exact linearIndependent_empty_type
    | succ k ih =>
      rw [linearIndependent_finSucc']
      constructor
      · have hle : k ≤ n := by omega
        have he : Fin.init (fun i : Fin (k+1) => v (Fin.castLE hk i)) =
            (fun i : Fin k => v (Fin.castLE hle i)) := by
          funext i
          congr
        rw [he]
        exact ih hle
      · intro hbad
        let i : Fin n := Fin.castLE hk (Fin.last k)
        have hle : k ≤ n := by omega
        have he : Fin.init (fun i : Fin (k+1) => v (Fin.castLE hk i)) =
            (fun i : Fin k => v (Fin.castLE hle i)) := by
          funext j
          congr
        rw [he] at hbad
        have hmem := hprefix k hle hbad
        exact hvnot i hmem
  have hvli : LinearIndependent K v := by
    simpa using hli n le_rfl
  have hspan : Submodule.span K (Set.range v)=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa only [Fintype.card_fin] using finrank_span_eq_card hvli
  let b : Basis (Fin n) K V := Basis.mk hvli (by rw [hspan])
  have hb : ∀ i,b i=v i := fun i => Basis.mk_apply _ _ _
  have hUeq (j : Fin (n+1)) : basisPrefix b j=U j := by
    apply Submodule.eq_of_le_of_finrank_le
    · have hp := hprefix j.val (by omega : j.val ≤ n)
      simpa only [basisPrefix,hb] using hp
    · rw [basis_prefix_finrank,(h j).1]
  refine ⟨b,?_⟩
  intro i j hij
  rw [LinearMap.toMatrix_apply]
  apply basis_prefix_coordinate_zero b j.succ
  · rw [hUeq]
    apply (h j.succ).2
    rw [hb]
    exact hv j
  · change j.val+1 ≤ i.val
    exact Nat.succ_le_of_lt hij

theorem flag_equivalence_full [FiniteDimensional K V] (T : Module.End K V) :
    Pending.FlagEquivalenceGoal T :=
  ⟨triangular_basis_gives_flag T,flag_gives_triangular_basis T⟩

-- The already constructed Jordan basis can be ordered by consecutive blocks.
-- This gives a second proof of complex triangularization, rather than the
-- quotient-space induction printed in lecture 6.
theorem jordan_basis_triangular [FiniteDimensional K V] (T : Module.End K V)
    (J : Pending.JordanData T) : Pending.TriangularBasisGoal T := by
  classical
  have hs : (∑ i : Fin J.r,J.s i)=Module.finrank K V := by
    rw [Module.finrank_eq_card_basis J.b]
    simp [Fintype.card_sigma]
  let e : (Σ i : Fin J.r,Fin (J.s i)) ≃ Fin (Module.finrank K V) :=
    finSigmaFinEquiv.trans (finCongr hs)
  let b := J.b.reindex e
  have heval (i : Fin J.r) (j : Fin (J.s i)) :
      (e ⟨i,j⟩).val = (∑ l : Fin i, J.s (Fin.castLE i.isLt.le l))+j.val := by
    simpa [e] using (finSigmaFinEquiv_apply (n := J.s) ⟨i,j⟩)
  refine ⟨b,?_⟩
  intro i j hij
  obtain ⟨⟨l,m⟩,hej⟩ := e.surjective j
  have hb (z : Σ i : Fin J.r,Fin (J.s i)) : b (e z)=J.b z := by
    simp [b,Basis.reindex_apply]
  rw [LinearMap.toMatrix_apply,← hej,hb,J.action]
  rw [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply]
  have hne : e ⟨l,m⟩≠i := by
    rw [hej]
    exact ne_of_lt hij
  have hz : b.repr (J.b ⟨l,m⟩) i=0 := by
    rw [← hb ⟨l,m⟩,Basis.repr_self,Finsupp.single_apply]
    simp [hne]
  rw [hz,smul_zero,zero_add]
  by_cases hm : m.val=0
  · simp [hm]
  · rw [if_neg hm]
    let p : Fin (J.s l) := ⟨m.val-1,lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩
    change b.repr (J.b ⟨l,p⟩) i=0
    have hlt : e ⟨l,p⟩ < e ⟨l,m⟩ := by
      change (e ⟨l,p⟩).val < (e ⟨l,m⟩).val
      rw [heval,heval]
      change _+(m.val-1)<_+m.val
      omega
    rw [← hb ⟨l,p⟩,Basis.repr_self,Finsupp.single_apply]
    have hij' : e ⟨l,m⟩ < i := by simpa only [hej] using hij
    have hne' : e ⟨l,p⟩≠i := ne_of_lt (hlt.trans hij')
    simp [hne']

theorem complex_triangularization_full {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) : Pending.ComplexTriangularizationGoal T := by
  obtain ⟨J⟩ := complex_jordan_exists T
  exact jordan_basis_triangular T J

end Flags032

#print axioms basis_prefix_monotone
#print axioms basis_prefix_finrank
#print axioms basis_mem_prefix_iff
#print axioms basis_prefix_coordinate_zero
#print axioms triangular_basis_gives_flag
#print axioms flag_gives_triangular_basis
#print axioms flag_equivalence_full
#print axioms jordan_basis_triangular
#print axioms complex_triangularization_full


-- Lecture 9: the exponent of a linear factor in the minimal polynomial
-- equals the largest length of a Jordan chain with that eigenvalue.
section JordanPolynomial033
variable {K V : Type*} [Field K] [DecidableEq K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem coprime_linear_factor_of_eval_ne_zero (a : K) (q : K[X])
    (hq : q.eval a≠0) : IsCoprime (X-C a) q := by
  have hd : (X-C a) ∣ q-C (q.eval a) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [Polynomial.IsRoot]
  obtain ⟨u,hu⟩ := hd
  have hq' : q=(X-C a)*u+C (q.eval a) := by
    rw [← hu]
    ring
  refine ⟨-(C (q.eval a)⁻¹)*u,C (q.eval a)⁻¹,?_⟩
  calc
    _ = -(C (q.eval a)⁻¹)*u*(X-C a) +
        C (q.eval a)⁻¹*((X-C a)*u+C (q.eval a)) := by rw [← hq']
    _ = C (q.eval a)⁻¹ * C (q.eval a) := by ring
    _ = 1 := by rw [← C_mul,inv_mul_cancel₀ hq,C_1]

theorem jordan_kernel_stable_at_max_length (T : Module.End K V)
    (J : Pending.JordanData T) (a : K) (k l : ℕ)
    (hk : ∀ i, J.a i=a → J.s i ≤ k)
    (hl : ∀ i, J.a i=a → J.s i ≤ l)
    (hkl : k ≤ l) :
    LinearMap.ker ((T-a • (1 : Module.End K V))^k) =
      LinearMap.ker ((T-a • (1 : Module.End K V))^l) := by
  classical
  apply Submodule.eq_of_le_of_finrank_le
  · rw [← Module.End.genEigenspace_nat,← Module.End.genEigenspace_nat]
    exact (T.genEigenspace a).monotone (by exact_mod_cast hkl)
  · rw [jordan_general_kernel_dimension T J a l,
      jordan_general_kernel_dimension T J a k]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : J.a i=a
    · simp [hi,min_eq_right (hk i hi),min_eq_right (hl i hi)]
    · simp [hi]

theorem jordan_minpoly_multiplicity (T : Module.End K V)
    (J : Pending.JordanData T) (a : K) :
    Polynomial.rootMultiplicity a (minpoly K T) =
      Finset.univ.sup (fun i : Fin J.r => if J.a i=a then J.s i else 0) := by
  classical
  let m := minpoly K T
  let k := Polynomial.rootMultiplicity a m
  let M := Finset.univ.sup (fun i : Fin J.r => if J.a i=a then J.s i else 0)
  let p : K[X] := X-C a
  have hm0 : m≠0 := (minpoly_monic T).ne_zero
  obtain ⟨q,hq,hn⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd m hm0 a
  change m=p^k*q at hq
  change ¬ p ∣ q at hn
  have hq0 : q≠0 := by
    intro h
    apply hm0
    rw [hq,h,mul_zero]
  have hqe : q.eval a≠0 := fun h => hn (Polynomial.dvd_iff_isRoot.mpr h)
  have hc : IsCoprime p q := coprime_linear_factor_of_eval_ne_zero a q hqe
  have ha : aeval T (p^k*q)=0 := by
    rw [← hq]
    exact minpoly.aeval K T
  -- All generalized vectors for a are already killed by the k-th power.
  have hkill (l : ℕ) (x : V) (hx : aeval T (p^l) x=0) :
      aeval T (p^k) x=0 := by
    let w := aeval T (p^k) x
    have hwq : aeval T q w=0 := by
      change (aeval T q * aeval T (p^k)) x=0
      rw [← map_mul,mul_comm q (p^k),ha,LinearMap.zero_apply]
    have hwp : aeval T (p^l) w=0 := by
      change (aeval T (p^l)*aeval T (p^k)) x=0
      rw [polynomial_evaluation_commutes T (p^l) (p^k)]
      change aeval T (p^k) (aeval T (p^l) x)=0
      rw [hx,map_zero]
    obtain ⟨u,v,huv⟩ := (hc.pow_left : IsCoprime (p^l) q)
    exact coprime_kernel_disjoint T _ _ u v huv w hwp hwq
  have hMk : M ≤ k := by
    apply Finset.sup_le
    intro i _
    by_cases hi : J.a i=a
    · rw [if_pos hi]
      apply (jordan_shift_block_exponent T J i k).mp
      intro j
      have h0 : aeval T (p^(J.s i)) (J.b ⟨i,j⟩)=0 := by
        change aeval T ((X-C a)^(J.s i)) (J.b ⟨i,j⟩)=0
        rw [aeval_linear_power,← hi]
        exact (jordan_shift_power_kills_iff T J i j (J.s i)).mpr j.isLt
      have hz := hkill (J.s i) (J.b ⟨i,j⟩) h0
      change aeval T ((X-C a)^k) (J.b ⟨i,j⟩)=0 at hz
      rw [aeval_linear_power,← hi] at hz
      exact hz
    · simp [hi]
  have hM (i : Fin J.r) (hi : J.a i=a) : J.s i ≤ M := by
    have h := Finset.le_sup (f := fun i : Fin J.r => if J.a i=a then J.s i else 0)
      (Finset.mem_univ i)
    simpa [M,hi] using h
  have he : LinearMap.ker (aeval T (p^M))=LinearMap.ker (aeval T (p^k)) := by
    change LinearMap.ker (aeval T ((X-C a)^M))=
      LinearMap.ker (aeval T ((X-C a)^k))
    rw [aeval_linear_power,aeval_linear_power]
    exact jordan_kernel_stable_at_max_length T J a M k hM
      (fun i hi => (hM i hi).trans hMk) hMk
  have hsmall : aeval T (p^M*q)=0 := by
    have hh : LinearMap.ker (aeval T (p^M*q))=⊤ := by
      rw [coprime_kernel_sup T _ _ hc.pow_left,he,
        ← coprime_kernel_sup T _ _ hc.pow_left,ha,LinearMap.ker_zero]
    exact LinearMap.ker_eq_top.mp hh
  have hdvd : m ∣ p^M*q := (minpoly_divisibility T _).mp hsmall
  have hrootq : q.rootMultiplicity a=0 :=
    Polynomial.rootMultiplicity_eq_zero (fun h => hqe h)
  have hnonzero : p^M*q≠0 := mul_ne_zero
    (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a)) hq0
  have hle := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hnonzero hdvd a
  change k ≤ Polynomial.rootMultiplicity a (p^M*q) at hle
  rw [mul_comm,show p=X-C a from rfl,
    Polynomial.rootMultiplicity_mul_X_sub_C_pow hq0,hrootq,zero_add] at hle
  exact le_antisymm hle hMk

theorem jordan_polynomial_full (T : Module.End K V) : Pending.JordanPolynomialGoal T := by
  intro J a
  exact ⟨jordan_charpoly_multiplicity T J a,jordan_minpoly_multiplicity T J a⟩

end JordanPolynomial033

#print axioms coprime_linear_factor_of_eval_ne_zero
#print axioms jordan_kernel_stable_at_max_length
#print axioms jordan_minpoly_multiplicity
#print axioms jordan_polynomial_full


-- Additional bridges for the exact printed corollaries and matrix formulas.
section PrimaryCorollary034
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem primary_factor_kernel_stabilization (T : Module.End K V)
    {r : ℕ} (a : Fin r → K) (s : Fin r → ℕ) (ha : Function.Injective a)
    (hm : minpoly K T=∏ i,(X-C (a i))^(s i)) (i : Fin r) :
    LinearMap.ker ((T-a i • (1 : Module.End K V))^(s i)) =
      LinearMap.ker ((T-a i • (1 : Module.End K V))^(Module.finrank K V)) := by
  classical
  let p : K[X] := X-C (a i)
  let q : K[X] := ∏ j ∈ Finset.univ.erase i,(X-C (a j))^(s j)
  have hmul : p^(s i)*q=minpoly K T := by
    rw [hm]
    exact Finset.mul_prod_erase _ (fun j => (X-C (a j))^(s j)) (Finset.mem_univ i)
  have hc : IsCoprime p q := by
    apply IsCoprime.prod_right
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    exact (coprime_linear_factors (a i) (a j) (ha.ne hji.symm)).pow_right
  have hz : aeval T (p^(s i)*q)=0 := by
    rw [hmul,minpoly.aeval]
  have hk (k : ℕ) (x : V) (hx : aeval T (p^k) x=0) :
      aeval T (p^(s i)) x=0 := by
    let w := aeval T (p^(s i)) x
    have h1 : aeval T q w=0 := by
      change (aeval T q*aeval T (p^(s i))) x=0
      rw [← map_mul,mul_comm q (p^(s i)),hz,LinearMap.zero_apply]
    have h2 : aeval T (p^k) w=0 := by
      change (aeval T (p^k)*aeval T (p^(s i))) x=0
      rw [polynomial_evaluation_commutes T (p^k) (p^(s i))]
      change aeval T (p^(s i)) (aeval T (p^k) x)=0
      rw [hx,map_zero]
    obtain ⟨u,v,huv⟩ := (hc.pow_left : IsCoprime (p^k) q)
    exact coprime_kernel_disjoint T _ _ u v huv w h2 h1
  apply le_antisymm
  · rw [← generalized_eigenspace_kernel]
    rw [← Module.End.genEigenspace_nat]
    exact T.genEigenspace_le_maximal (a i) (s i)
  · intro x hx
    have h0 : aeval T (p^(Module.finrank K V)) x=0 := by
      change aeval T ((X-C (a i))^(Module.finrank K V)) x=0
      rw [aeval_linear_power]
      exact hx
    have h1 := hk (Module.finrank K V) x h0
    change aeval T ((X-C (a i))^(s i)) x=0 at h1
    rw [aeval_linear_power] at h1
    exact h1

end PrimaryCorollary034

section SpectralCorollary034
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem orthogonal_projection_eq_lagrange (T : E →ₗ[𝕜] E) (hn : IsStarNormal T)
    {r : ℕ} (a : Fin r → 𝕜) (ha : Function.Injective a)
    (hm : minpoly 𝕜 T=∏ i,(X-C (a i))) (i : Fin r) :
    (Module.End.eigenspace T (a i)).starProjection.toLinearMap =
      aeval T (Lagrange.basis Finset.univ a i) := by
  classical
  apply linear_map_eq_on_spanning_eigenspaces T a (split_distinct_eigenspaces_span T a ha hm)
  intro j x hx
  change (Module.End.eigenspace T (a i)).starProjection x =
    aeval T (Lagrange.basis Finset.univ a i) x
  rw [eigenvector_polynomial T _ _ _ hx,lagrange_eval_delta a ha]
  by_cases hij : i=j
  · subst j
    simpa using (Submodule.starProjection_eq_self_iff.mpr (Module.End.mem_eigenspace_iff.mpr hx) : (Module.End.eigenspace T (a i)).starProjection x=x)
  · rw [if_neg hij,zero_smul]
    have horth : x ∈ (Module.End.eigenspace T (a i))ᗮ := by
      intro y hy
      exact normal_distinct_eigenvectors_orthogonal T hn _ _ (ha.ne hij) y x
        (Module.End.mem_eigenspace_iff.mp hy) hx
    have hk : x ∈ (Module.End.eigenspace T (a i)).starProjection.ker := by
      rw [Submodule.ker_starProjection]
      exact horth
    exact hk

-- The rectangular matrix in singular bases has exactly the singular
-- values on its leading diagonal, and zero elsewhere.
theorem svd_rectangular_matrix (T : E →ₗ[𝕜] F) :
    ∃ v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
      ∃ u : OrthonormalBasis (Fin (Module.finrank 𝕜 F)) 𝕜 F,
        ∀ i j, LinearMap.toMatrix v.toBasis u.toBasis T i j =
          if i.val=j.val ∧ j.val < Module.finrank 𝕜 T.range then
            (T.singularValues j : 𝕜) else 0 := by
  classical
  obtain ⟨v,u,hv,hz⟩ := svd_full_basis T
  refine ⟨v,u,?_⟩
  intro i j
  rw [LinearMap.toMatrix_apply]
  change u.toBasis.repr (T (v j)) i= _
  by_cases hj : j.val < Module.finrank 𝕜 T.range
  · have hr : Module.finrank 𝕜 T.range ≤ Module.finrank 𝕜 F := Submodule.finrank_le _
    let l : Fin (Module.finrank 𝕜 F) := ⟨j.val,hj.trans_le hr⟩
    rw [hv j l rfl hj,map_smul,Finsupp.smul_apply]
    change (T.singularValues j : 𝕜) * u.toBasis.repr (u.toBasis l) i = _
    rw [Basis.repr_self,Finsupp.single_apply]
    by_cases hi : i.val=j.val
    · have hil : l=i := Fin.ext hi.symm
      simp [hi,hj,hil]
    · have hil : l≠i := by
        intro he
        exact hi (congrArg Fin.val he).symm
      simp [hi,hj,hil]
  · rw [hz j (Nat.le_of_not_gt hj),map_zero]
    simp [hj]

-- Frobenius norm squared equals the sum of the squared absolute values
-- of every matrix entry in orthonormal bases.
theorem frobenius_matrix_entries (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (u : OrthonormalBasis (Fin (Module.finrank 𝕜 F)) 𝕜 F) :
    Pending.FrobeniusSq T v =
      ∑ j,∑ i, ‖LinearMap.toMatrix v.toBasis u.toBasis T i j‖^2 := by
  unfold Pending.FrobeniusSq
  apply Finset.sum_congr rfl
  intro j _
  simp only [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  exact (parseval u (T (v j))).symm

end SpectralCorollary034

#print axioms primary_factor_kernel_stabilization
#print axioms orthogonal_projection_eq_lagrange
#print axioms svd_rectangular_matrix
#print axioms frobenius_matrix_entries


-- Supplementary statements required by the printed conclusions.
section PrimaryRestriction035
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem primary_restriction_nilpotent (T : Module.End K V) (a : K) (s : ℕ) :
    let G := T.genEigenspace a (s : ℕ∞)
    ∃ hT : ∀ x ∈ G, T x ∈ G,
      ∃ N : Module.End K G, IsNilpotent N ∧ T.restrict hT=a • 1+N := by
  let G := T.genEigenspace a (s : ℕ∞)
  have hT : ∀ x ∈ G,T x ∈ G := by
    intro x hx
    exact Module.End.mapsTo_genEigenspace_of_comm (Commute.refl T) a _ hx
  have hN : ∀ x ∈ G,(T-a • (1 : Module.End K V)) x ∈ G := by
    intro x hx
    change T x-a • x ∈ G
    exact G.sub_mem (hT x hx) (G.smul_mem a hx)
  refine ⟨hT,(T-a • (1 : Module.End K V)).restrict hN,?_,?_⟩
  · exact Module.End.isNilpotent_restrict_genEigenspace_nat T a s hN
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change T (x : V)=a • (x : V)+(T (x : V)-a • (x : V))
    abel

end PrimaryRestriction035

section InnerBridges035
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

noncomputable def algebraicRiesz (y : E) : Module.Dual 𝕜 E :=
  (InnerProductSpace.toDualMap 𝕜 E y).toLinearMap

theorem algebraic_riesz_conjugate_bijection :
    Function.Bijective (algebraicRiesz (𝕜 := 𝕜) (E := E)) ∧
      (∀ y x : E, algebraicRiesz (𝕜 := 𝕜) y x=inner 𝕜 y x) ∧
      (∀ y z : E, algebraicRiesz (𝕜 := 𝕜) (y+z)=algebraicRiesz y+algebraicRiesz z) ∧
      (∀ (a : 𝕜) (y : E), algebraicRiesz (𝕜 := 𝕜) (a • y)=star a • algebraicRiesz y) := by
  refine ⟨⟨?_,?_⟩,fun y x => rfl,?_,?_⟩
  · intro y z h
    have hz : ∀ x : E,inner 𝕜 y x=inner 𝕜 z x := by
      intro x
      exact LinearMap.congr_fun h x
    have h0 : inner 𝕜 (y-z) (y-z)=0 := by
      rw [inner_sub_left,hz,sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  · intro f
    obtain ⟨y,hy,_⟩ := riesz_algebraic f
    refine ⟨y,?_⟩
    ext x
    exact (hy x).symm
  · intro y z
    ext x
    change inner 𝕜 (y+z) x=inner 𝕜 y x+inner 𝕜 z x
    exact inner_add_left _ _ _
  · intro a y
    ext x
    change inner 𝕜 (a • y) x=star a*inner 𝕜 y x
    exact inner_smul_left _ _ _

-- The change-of-orthonormal-basis matrix and its reverse are
-- conjugate transposes; both products are identity matrices.
theorem orthonormal_change_matrix_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b c : OrthonormalBasis ι 𝕜 E) :
    let U := LinearMap.toMatrix c.toBasis b.toBasis (LinearMap.id : E →ₗ[𝕜] E)
    U.conjTranspose*U=1 ∧ U*U.conjTranspose=1 := by
  let I : E →ₗ[𝕜] E := LinearMap.id
  let U := LinearMap.toMatrix c.toBasis b.toBasis I
  have hI : I.adjoint=I := by
    symm
    apply (LinearMap.eq_adjoint_iff I I).mpr
    intro y x
    rfl
  have hU : U.conjTranspose=LinearMap.toMatrix b.toBasis c.toBasis I := by
    rw [← adjoint_matrix c b I,hI]
  refine ⟨?_,?_⟩
  · rw [hU,← LinearMap.toMatrix_comp c.toBasis b.toBasis c.toBasis]
    rw [show I.comp (LinearMap.id : E →ₗ[𝕜] E)=LinearMap.id by simp [I]]
    exact LinearMap.toMatrix_id c.toBasis
  · rw [hU,← LinearMap.toMatrix_comp b.toBasis c.toBasis b.toBasis]
    rw [show (LinearMap.id : E →ₗ[𝕜] E).comp I=LinearMap.id by simp [I]]
    exact LinearMap.toMatrix_id b.toBasis

theorem svd_in_fixed_orthonormal_coordinates (T : E →ₗ[𝕜] F)
    (b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
    (c : OrthonormalBasis (Fin (Module.finrank 𝕜 F)) 𝕜 F) :
    ∃ (U : Matrix (Fin (Module.finrank 𝕜 F)) (Fin (Module.finrank 𝕜 F)) 𝕜)
      (V : Matrix (Fin (Module.finrank 𝕜 E)) (Fin (Module.finrank 𝕜 E)) 𝕜),
      U.conjTranspose*U=1 ∧ U*U.conjTranspose=1 ∧
      V.conjTranspose*V=1 ∧ V*V.conjTranspose=1 ∧
      LinearMap.toMatrix b.toBasis c.toBasis T =
        U * (Matrix.of (fun (i : Fin (Module.finrank 𝕜 F)) (j : Fin (Module.finrank 𝕜 E)) => if i.val=j.val ∧ j.val < Module.finrank 𝕜 T.range then
          (T.singularValues j : 𝕜) else 0)) * V.conjTranspose := by
  classical
  obtain ⟨v,u,h⟩ := svd_rectangular_matrix T
  let I : E →ₗ[𝕜] E := LinearMap.id
  let J : F →ₗ[𝕜] F := LinearMap.id
  let U := LinearMap.toMatrix u.toBasis c.toBasis J
  let V := LinearMap.toMatrix v.toBasis b.toBasis I
  have hU := orthonormal_change_matrix_unitary c u
  have hV := orthonormal_change_matrix_unitary b v
  have hI : I.adjoint=I := by
    symm
    apply (LinearMap.eq_adjoint_iff I I).mpr
    intro y x
    rfl
  have hV' : V.conjTranspose=LinearMap.toMatrix b.toBasis v.toBasis I := by
    rw [← adjoint_matrix v b I,hI]
  have hD : LinearMap.toMatrix v.toBasis u.toBasis T =
      Matrix.of (fun (i : Fin (Module.finrank 𝕜 F)) (j : Fin (Module.finrank 𝕜 E)) => if i.val=j.val ∧ j.val < Module.finrank 𝕜 T.range then
        (T.singularValues j : 𝕜) else 0) := Matrix.ext h
  refine ⟨U,V,hU.1,hU.2,hV.1,hV.2,?_⟩
  rw [← hD,hV']
  change _ = (LinearMap.toMatrix u.toBasis c.toBasis J *
    LinearMap.toMatrix v.toBasis u.toBasis T) *
    LinearMap.toMatrix b.toBasis v.toBasis I
  rw [← LinearMap.toMatrix_comp v.toBasis u.toBasis c.toBasis,
    ← LinearMap.toMatrix_comp b.toBasis v.toBasis c.toBasis]
  simp [I,J]

theorem eckart_young_exists (T : E →ₗ[𝕜] F) (k : ℕ) :
    ∃ v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
      (∀ i, T.adjoint (T (v i))=(((T.singularValues i)^2 : ℝ) : 𝕜) • v i) ∧
        Pending.EckartYoungGoal T v k := by
  obtain ⟨v,hv⟩ := svd_right_basis T
  exact ⟨v,hv,eckart_young_full T v k⟩

-- Explicitly connect the spectral decomposition with its polynomial
-- projection formula, with the same family of distinct eigenvalues.
theorem orthogonal_spectral_polynomial_full (T : E →ₗ[𝕜] E)
    (h : Pending.OrthogonalEigenbasis T) :
    ∃ (r : ℕ) (a : Fin r → 𝕜), Function.Injective a ∧
      minpoly 𝕜 T=∏ i,(X-C (a i)) ∧
      (∀ i, (Module.End.eigenspace T (a i)).starProjection.toLinearMap =
        aeval T (Lagrange.basis Finset.univ a i)) ∧
      (∀ x, T x=∑ i,a i • (Module.End.eigenspace T (a i)).starProjection x) ∧
      OrthogonalFamily 𝕜 (fun a => Module.End.eigenspace T a) (fun a => (Module.End.eigenspace T a).subtypeₗᵢ) := by
  classical
  have hn := orthonormal_eigenbasis_implies_normal T h
  obtain ⟨b,d,hd⟩ := h
  have hdiag : Pending.DiagonalizableGoal T := ⟨b.toBasis,d,hd⟩
  obtain ⟨r,a,ha,hm⟩ := (diagonalization_criterion_full T).2.mp hdiag
  have hp := orthogonal_projection_eq_lagrange T hn a ha hm
  obtain ⟨P,hP,_,_,_,hpoly⟩ := spectral_projection_full T a ha hm
  have hPeq (i : Fin r) : P i=(Module.End.eigenspace T (a i)).starProjection.toLinearMap := by
    rw [hp i,hP i]
    rfl
  refine ⟨r,a,ha,hm,hp,?_,normal_orthogonal_eigenspaces T hn⟩
  have he := hpoly X
  rw [aeval_X] at he
  simp only [Polynomial.eval_X] at he
  simp_rw [hPeq] at he
  intro x
  have hx := LinearMap.congr_fun he x
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,ContinuousLinearMap.coe_coe] using hx

end InnerBridges035

#print axioms primary_restriction_nilpotent
#print axioms algebraic_riesz_conjugate_bijection
#print axioms orthonormal_change_matrix_unitary
#print axioms svd_in_fixed_orthonormal_coordinates
#print axioms eckart_young_exists
#print axioms orthogonal_spectral_polynomial_full


-- Lecture 6: the printed induction through a one-dimensional
-- invariant subspace and its quotient, independently of Jordan theory.
section QuotientFlag036
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

theorem quotient_preimage_finrank (U : Submodule K V) (P : Submodule K (V ⧸ U)) :
    Module.finrank K (P.comap U.mkQ)=Module.finrank K U+Module.finrank K P := by
  let S := P.comap U.mkQ
  let f : S →ₗ[K] P := (U.mkQ.comp S.subtype).codRestrict P (fun x => x.property)
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := U.mkQ_surjective (y : V ⧸ U)
    have hxS : x ∈ S := by
      change U.mkQ x ∈ P
      rw [hx]
      exact y.property
    refine ⟨⟨x,hxS⟩,?_⟩
    apply Subtype.ext
    exact hx
  have hker : f.ker.map S.subtype=U := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hf : f y=0 := hy
      have he : U.mkQ (y : V)=0 :=
        congrArg (fun z : P => (z : V ⧸ U)) hf
      rw [← U.ker_mkQ]
      exact he
    · intro hx
      have he : U.mkQ x=0 := by
        rw [← U.ker_mkQ] at hx
        exact hx
      have hxS : x ∈ S := by
        change U.mkQ x ∈ P
        rw [he]
        exact P.zero_mem
      refine ⟨⟨x,hxS⟩,?_,rfl⟩
      change f ⟨x,hxS⟩=0
      apply Subtype.ext
      exact he
  have hdim := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top] at hdim
  have hkerdim : Module.finrank K f.ker=Module.finrank K U := by
    calc
      Module.finrank K f.ker=Module.finrank K (f.ker.map S.subtype) := (Submodule.finrank_map_subtype_eq _ _).symm
      _=Module.finrank K U := congrArg (fun P : Submodule K V => Module.finrank K P) hker
  rw [hkerdim] at hdim
  change Module.finrank K S=Module.finrank K U+Module.finrank K P
  omega

end QuotientFlag036

universe u

theorem complex_flag_by_quotient_induction (n : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V=n → ∀ T : Module.End ℂ V, Pending.InvariantFlagGoal T := by
  classical
  induction n with
  | zero =>
    intro V _ _ _ hd T
    refine ⟨fun _ => ⊥,fun _ _ _ => le_rfl,?_⟩
    intro j
    have hj : j.val=0 := by
      have h := j.isLt
      omega
    refine ⟨by simp [hj],?_⟩
    intro x hx
    have hx0 : x=0 := hx
    simp [hx0]
  | succ n ih =>
    intro V _ _ _ hd T
    letI : Nontrivial V := (Module.finrank_pos_iff (R := ℂ) (M := V)).mp (by omega)
    obtain ⟨a,ha⟩ := T.exists_eigenvalue
    obtain ⟨v,hv,hv0⟩ := ha.exists_hasEigenvector
    have he := Module.End.mem_eigenspace_iff.mp hv
    let U : Submodule ℂ V := Submodule.span ℂ {v}
    have hU : U ≤ U.comap T := by
      apply Submodule.span_le.mpr
      intro x hx
      have hxv : x=v := Set.mem_singleton_iff.mp hx
      subst x
      change T v∈U
      rw [he]
      exact U.smul_mem a (Submodule.subset_span (Set.mem_singleton v))
    let Tq : Module.End ℂ (V ⧸ U) := U.mapQ U T hU
    have hUdim : Module.finrank ℂ U=1 := finrank_span_singleton hv0
    have hQ : Module.finrank ℂ (V ⧸ U)=n := by
      have hh := U.finrank_quotient_add_finrank
      omega
    obtain ⟨P,hP,hPd⟩ := ih (V ⧸ U) hQ Tq
    let idx (j : Fin (Module.finrank ℂ V+1)) :
        Fin (Module.finrank ℂ (V ⧸ U)+1) :=
      ⟨j.val-1,by have hj:=j.isLt; omega⟩
    let F : Fin (Module.finrank ℂ V+1) → Submodule ℂ V :=
      fun j => if j.val=0 then ⊥ else (P (idx j)).comap U.mkQ
    refine ⟨F,?_,?_⟩
    · intro i j hij
      by_cases hi : i.val=0
      · change (if i.val=0 then ⊥ else (P (idx i)).comap U.mkQ) ≤ F j
        rw [if_pos hi]
        exact bot_le
      · have hj : j.val≠0 := by
          change i.val ≤ j.val at hij
          omega
        simp only [F,if_neg hi,if_neg hj]
        apply Submodule.comap_mono
        apply hP
        change i.val-1 ≤ j.val-1
        exact Nat.sub_le_sub_right hij _
    · intro j
      by_cases hj : j.val=0
      · simp only [F,if_pos hj]
        refine ⟨by simp [hj],?_⟩
        intro x hx
        have hx0 : x=0 := hx
        simp [hx0]
      · simp only [F,if_neg hj]
        refine ⟨?_,?_⟩
        · have he : F j = (P (idx j)).comap U.mkQ := by
            change (if j.val=0 then (⊥ : Submodule ℂ V) else (P (idx j)).comap U.mkQ) = (P (idx j)).comap U.mkQ
            exact if_neg hj
          change Module.finrank ℂ (F j)=j.val
          calc
            Module.finrank ℂ (F j) =
                Module.finrank ℂ ((P (idx j)).comap U.mkQ) :=
              congrArg (fun S : Submodule ℂ V => Module.finrank ℂ S) he
            _ = j.val := by
              rw [quotient_preimage_finrank,hUdim,(hPd (idx j)).1]
              change 1+(j.val-1)=j.val
              omega
        · intro x hx
          change U.mkQ (T x) ∈ P (idx j)
          exact (hPd (idx j)).2 (U.mkQ x) hx

theorem complex_triangularization_printed_proof {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : Module.End ℂ V) :
    Pending.TriangularBasisGoal T :=
  flag_gives_triangular_basis T
    (complex_flag_by_quotient_induction (Module.finrank ℂ V) V rfl T)

section SVDWitness036
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem svd_with_gram_basis (T : E →ₗ[𝕜] F) :
    ∃ v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
      ∃ u : OrthonormalBasis (Fin (Module.finrank 𝕜 F)) 𝕜 F,
        (∀ i, T.adjoint (T (v i)) = (((T.singularValues i)^2 : ℝ) : 𝕜) • v i) ∧
        (∀ i j, (i : Fin (Module.finrank 𝕜 E)).val=(j : Fin (Module.finrank 𝕜 F)).val →
          i.val < Module.finrank 𝕜 T.range → T (v i)=(T.singularValues i : 𝕜) • u j) ∧
        (∀ i, Module.finrank 𝕜 T.range ≤ (i : Fin (Module.finrank 𝕜 E)).val → T (v i)=0) := by
  classical
  obtain ⟨v,hv⟩ := svd_right_basis T
  let r := Module.finrank 𝕜 T.range
  let n := Module.finrank 𝕜 E
  let m := Module.finrank 𝕜 F
  have hrn : r ≤ n := by
    by_contra! hh
    have hp := T.singularValues_pos_iff_lt_finrank_range.mpr hh
    rw [T.singularValues_of_finrank_le (le_refl n)] at hp
    exact (lt_irrefl 0) hp
  let S : Set (Fin m) := {j | j.val < r}
  let w : Fin m → F := fun j => if hj : j.val < r then
    (↑(T.singularValues j) : 𝕜)⁻¹ • T (v ⟨j.val,hj.trans_le hrn⟩) else 0
  have hw : Orthonormal 𝕜 (S.domRestrict w) := by
    let e : S → {i : Fin n // i.val < r} := fun j =>
      ⟨⟨j.val.val,j.property.trans_le hrn⟩,j.property⟩
    have he : Function.Injective e := by
      intro a b hab
      apply Subtype.ext
      apply Fin.ext
      exact congrArg (fun z : {i : Fin n // i.val < r} => z.val.val) hab
    have h := (svd_left_orthonormal_family T v hv).comp e he
    convert h using 1
    funext j
    have hj : j.val.val < r := j.property
    simp [w,e,Set.domRestrict,hj]
  obtain ⟨u,hu⟩ := hw.exists_orthonormalBasis_extension_of_card_eq
    (by simp [m])
  refine ⟨v,u,hv,?_,?_⟩
  · intro i j hij hi
    have hj : j.val < r := by omega
    rw [hu j hj]
    simp only [w,dite_eq_left hj,← hij]
    have hs : (T.singularValues i : 𝕜) ≠ 0 := by
      exact_mod_cast (ne_of_gt (T.singularValues_pos_iff_lt_finrank_range.mpr hi))
    rw [smul_smul,mul_inv_cancel₀ hs,one_smul]
  · intro i hi
    apply singular_right_zero T
    rw [hv i,T.singularValues_eq_zero_iff_le_finrank_range.mpr hi]
    simp

theorem eckart_young_in_singular_bases (T : E →ₗ[𝕜] F) (k : ℕ) :
    ∃ (v : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
      (u : OrthonormalBasis (Fin (Module.finrank 𝕜 F)) 𝕜 F),
      (∀ i j, (i : Fin (Module.finrank 𝕜 E)).val=(j : Fin (Module.finrank 𝕜 F)).val →
        i.val < Module.finrank 𝕜 T.range → T (v i)=(T.singularValues i : 𝕜) • u j) ∧
      (∀ i, Module.finrank 𝕜 T.range ≤ (i : Fin (Module.finrank 𝕜 E)).val → T (v i)=0) ∧
      (∀ hr : Module.finrank 𝕜 T.range ≤ Module.finrank 𝕜 F, ∀ x,
        truncateOperator T v k x=∑ i : Fin (Module.finrank 𝕜 E),
          if h : i.val < k ∧ i.val < Module.finrank 𝕜 T.range then
            ((T.singularValues i : 𝕜)*inner 𝕜 (v i) x) • u ⟨i.val,h.2.trans_le hr⟩
          else 0) ∧
      Module.finrank 𝕜 (truncateOperator T v k).range ≤ k ∧
      (∀ B : E →ₗ[𝕜] F, Module.finrank 𝕜 B.range ≤ k →
        T.singularValues k≤‖(T-B).toContinuousLinearMap‖ ∧
        (∑ i : Fin (Module.finrank 𝕜 E), if k ≤ i.val then T.singularValues i^2 else 0)≤
          Pending.FrobeniusSq (T-B) v) ∧
      ‖(T-truncateOperator T v k).toContinuousLinearMap‖=T.singularValues k ∧
      Pending.FrobeniusSq (T-truncateOperator T v k) v=
        (∑ i : Fin (Module.finrank 𝕜 E), if k ≤ i.val then T.singularValues i^2 else 0) ∧
      (Module.finrank 𝕜 T.range ≤ k → truncateOperator T v k=T) := by
  classical
  obtain ⟨v,u,hg,hv,hz⟩ := svd_with_gram_basis T
  have hop := truncate_operator_error T v hg k
  have hf := truncate_frobenius_error T v hg k
  refine ⟨v,u,hv,hz,?_,truncate_rank_bound T v k,?_,hop,hf,
    truncate_exact_of_rank_le T v hg k⟩
  · intro hr x
    rw [truncate_formula]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < k
    · by_cases hj : i.val < Module.finrank 𝕜 T.range
      · rw [if_pos hi, dif_pos (show i.val < k ∧ i.val < Module.finrank 𝕜 T.range from ⟨hi,hj⟩)]
        rw [hv i ⟨i.val,hj.trans_le hr⟩ rfl hj,smul_smul,mul_comm]
      · simp [hi,hj,hz i (Nat.le_of_not_gt hj)]
    · simp [hi]
  · intro B hB
    exact ⟨hop ▸ eckart_young_operator_optimal T B v hg k hB,
      hf ▸ eckart_young_frobenius_optimal T B v hg k hB⟩

end SVDWitness036

#print axioms quotient_preimage_finrank
#print axioms complex_flag_by_quotient_induction
#print axioms complex_triangularization_printed_proof
#print axioms svd_with_gram_basis
#print axioms eckart_young_in_singular_bases


-- Definition-level bridges and independent versions of selected printed
-- proofs. The earlier Mathlib-based declarations remain available.
section DefinitionBridges037
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem diagonalizable_matrix_iff (T : Module.End K V) :
    Pending.DiagonalizableGoal T ↔
      ∃ (b : Basis (Fin (Module.finrank K V)) K V) (d : Fin (Module.finrank K V) → K),
        LinearMap.toMatrix b b T=Matrix.diagonal d := by
  classical
  constructor
  · rintro ⟨b,d,hd⟩
    refine ⟨b,d,?_⟩
    ext i j
    rw [LinearMap.toMatrix_apply,hd j,map_smul,Finsupp.smul_apply,
      Basis.repr_self,Finsupp.single_apply,Matrix.diagonal_apply]
    by_cases hij : i=j
    · subst j
      simp
    · simp [hij,Ne.symm hij]
  · rintro ⟨b,d,hd⟩
    refine ⟨b,d,?_⟩
    intro j
    apply b.repr.injective
    ext i
    have he := congrArg (fun A : Matrix (Fin (Module.finrank K V))
      (Fin (Module.finrank K V)) K => A i j) hd
    rw [LinearMap.toMatrix_apply,Matrix.diagonal_apply] at he
    rw [map_smul,Finsupp.smul_apply,Basis.repr_self,Finsupp.single_apply]
    by_cases hij : i=j
    · subst j
      simpa using he
    · simpa [hij,Ne.symm hij] using he

theorem complete_flag_endpoints (T : Module.End K V)
    (U : Fin (Module.finrank K V+1) → Submodule K V)
    (hm : Monotone U) (hd : ∀ j,Module.finrank K (U j)=j.val) :
    U 0=⊥ ∧ U (Fin.last (Module.finrank K V))=⊤ ∧
      ∀ i : Fin (Module.finrank K V),U i.castSucc < U i.succ := by
  refine ⟨?_,?_,?_⟩
  · apply Submodule.finrank_eq_zero.mp
    simpa using hd 0
  · apply Submodule.eq_top_of_finrank_eq
    exact hd _
  · intro i
    have hle : U i.castSucc ≤ U i.succ := hm (by
      change i.val ≤ i.val+1
      omega)
    apply lt_of_le_of_ne hle
    intro he
    have h := congrArg (fun P : Submodule K V => Module.finrank K P) he
    rw [hd,hd] at h
    change i.val=i.val+1 at h
    omega

theorem coprime_kernel_direct_sum (T : Module.End K V) (p q : K[X])
    (h : IsCoprime p q) :
    LinearMap.ker (aeval T (p*q)) =
      LinearMap.ker (aeval T p) ⊔ LinearMap.ker (aeval T q) ∧
      Disjoint (LinearMap.ker (aeval T p)) (LinearMap.ker (aeval T q)) := by
  refine ⟨coprime_kernel_sup T p q h,?_⟩
  obtain ⟨a,b,hab⟩ := h
  rw [disjoint_iff_inf_le]
  intro x hx
  have h0 := coprime_kernel_disjoint T p q a b hab x hx.1 hx.2
  simp [h0]

-- The chain at the top of a nilpotent Jordan block has exactly its
-- declared length, including blocks of size one.
theorem jordan_chain_exact_length (N : Module.End K V)
    (J : Pending.JordanData N) (ha : ∀ i,J.a i=0) (i : Fin J.r) :
    ∃ v : V, (N^(J.s i)) v=0 ∧ (N^(J.s i-1)) v≠0 := by
  let j : Fin (J.s i) := ⟨J.s i-1,by have h := J.positive i; omega⟩
  refine ⟨J.b ⟨i,j⟩,?_,?_⟩
  · have h := (jordan_shift_power_kills_iff N J i j (J.s i)).mpr j.isLt
    simpa [ha i] using h
  · intro h
    have h' : ((N-J.a i • (1 : Module.End K V))^(J.s i-1)) (J.b ⟨i,j⟩)=0 := by
      simpa [ha i] using h
    have hc := (jordan_shift_power_kills_iff N J i j (J.s i-1)).mp h'
    change J.s i-1 < J.s i-1 at hc
    exact (lt_irrefl _) hc

end DefinitionBridges037

-- Lecture 5. Attainment of a minimum follows from growth at infinity
-- and compactness, not from the fundamental theorem of algebra.
theorem complex_polynomial_minimum_from_growth (p : ℂ[X]) (h : 0 < p.degree) :
    ∃ z : ℂ, ∀ w : ℂ, ‖p.eval z‖≤‖p.eval w‖ := by
  have ht : Filter.Tendsto (fun z : ℂ => ‖p.eval z‖)
      (Bornology.cobounded ℂ) Filter.atTop :=
    p.tendsto_norm_atTop h tendsto_norm_cobounded_atTop
  have hev := ht.eventually_ge_atTop (‖p.eval 0‖+1)
  obtain ⟨R,_,hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp hev
  let S := Metric.closedBall (0 : ℂ) (max R 0)
  have h0 : (0 : ℂ)∈S := by
    change (0 : ℂ)∈Metric.closedBall 0 (max R 0)
    simp
  have hc : IsCompact S := isCompact_closedBall _ _
  have hf : Continuous (fun z : ℂ => ‖p.eval z‖) := p.continuous.norm
  obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn ⟨0,h0⟩ hf.continuousOn
  refine ⟨z,?_⟩
  intro w
  by_cases hw : w∈S
  · exact hm hw
  · have hw' : w∉Metric.closedBall (0 : ℂ) R := by
      intro h'
      apply hw
      exact Metric.closedBall_subset_closedBall (le_max_left _ _) h'
    have hw'' := hR hw'
    have hz0 : ‖p.eval z‖≤‖p.eval 0‖ := hm h0
    linarith

section RieszPrinted037
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

theorem riesz_basis_formula {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (f : Module.Dual 𝕜 E) :
    ∀ x : E, f x=inner 𝕜 (∑ i,star (f (b i)) • b i) x := by
  classical
  let y : E := ∑ i,star (f (b i)) • b i
  have h (j : ι) : f (b j)=inner 𝕜 y (b j) := by
    dsimp [y]
    rw [sum_inner]
    simp only [inner_smul_left,star_star]
    rw [Finset.sum_eq_single j]
    · simp [orthonormal_iff_ite.mp b.orthonormal]
    · intro i _ hij
      simp [b.orthonormal.inner_eq_zero hij]
    · simp
  intro x
  have he : f=algebraicRiesz (𝕜 := 𝕜) y := by
    apply b.toBasis.ext
    exact h
  exact LinearMap.congr_fun he x

end RieszPrinted037

#print axioms diagonalizable_matrix_iff
#print axioms complete_flag_endpoints
#print axioms coprime_kernel_direct_sum
#print axioms jordan_chain_exact_length
#print axioms complex_polynomial_minimum_from_growth
#print axioms riesz_basis_formula


-- Existence of complex roots of a number without assuming algebraic
-- closure: the exponential/logarithm formulation of polar coordinates.
theorem complex_nth_root_from_log (z : ℂ) (k : ℕ) (hk : 0 < k) :
    ∃ w : ℂ,w^k=z := by
  by_cases hz : z=0
  · exact ⟨0,by simp [hz,ne_of_gt hk]⟩
  · refine ⟨Complex.exp (Complex.log z/(k : ℂ)),?_⟩
    rw [← Complex.exp_mul_natCast]
    have hk' : (k : ℂ)≠0 := by exact_mod_cast (ne_of_gt hk)
    rw [div_mul_cancel₀ _ hk',Complex.exp_log hz]

#print axioms complex_nth_root_from_log


-- Lectures 3 and 8: choose an element of least degree, as in the notes,
-- rather than use Cayley--Hamilton or the Euclidean gcd for existence.
section LeastDegree039
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem annihilator_exists_from_dependent_powers (T : Module.End K V) :
    ∃ p : K[X], p≠0 ∧ aeval T p=0 := by
  classical
  let n := Module.finrank K (Module.End K V)
  let v : Fin (n+1) → Module.End K V := fun i => T^i.val
  have hdep : ¬ LinearIndependent K v := by
    intro h
    have hc := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at hc
    change n+1 ≤ n at hc
    omega
  rw [linearIndependent_iff'] at hdep
  push_neg at hdep
  obtain ⟨S,c,hzero,i,hi,hci⟩ := hdep
  let p : K[X] := ∑ j ∈ S, monomial j.val (c j)
  have hp : p.coeff i.val=c i := by
    dsimp [p]
    rw [show (∑ j ∈ S, monomial j.val (c j)).coeff i.val = ∑ j ∈ S, (monomial j.val (c j)).coeff i.val by
      exact map_sum (Polynomial.lcoeff K i.val) _ _,Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Polynomial.coeff_monomial_apply,if_neg (fun he => hji (Fin.ext he))]
    · exact fun h => False.elim (h hi)
  refine ⟨p,?_,?_⟩
  · intro h
    rw [h,Polynomial.coeff_zero] at hp
    exact hci hp.symm
  · dsimp [p]
    simp only [map_sum,Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul]
    exact hzero

theorem monic_annihilator_from_dependent_powers (T : Module.End K V) :
    ∃ p : K[X], p.Monic ∧ aeval T p=0 := by
  classical
  obtain ⟨p,hp,hz⟩ := annihilator_exists_from_dependent_powers T
  refine ⟨C p.leadingCoeff⁻¹*p,?_,?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
      (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp))
  · rw [map_mul,hz,mul_zero]

theorem minimal_polynomial_by_least_degree (T : Module.End K V) :
    ∃! m : K[X], m.Monic ∧ aeval T m=0 ∧
      (∀ p : K[X], aeval T p=0 ↔ m ∣ p) := by
  classical
  let P : ℕ → Prop := fun n => ∃ p : K[X], p.Monic ∧ aeval T p=0 ∧ p.natDegree=n
  have hex : ∃ n,P n := by
    obtain ⟨p,hp,hz⟩ := monic_annihilator_from_dependent_powers T
    exact ⟨p.natDegree,p,hp,hz,rfl⟩
  obtain ⟨m,hm,hma,hmn⟩ := Nat.find_spec hex
  have hmin (p : K[X]) (hp : p.Monic) (ha : aeval T p=0) :
      m.natDegree ≤ p.natDegree := by
    rw [hmn]
    exact Nat.find_min' hex ⟨p,hp,ha,rfl⟩
  have hdiv (p : K[X]) : aeval T p=0 ↔ m ∣ p := by
    constructor
    · intro hp
      obtain ⟨q,r,hqr,hr⟩ := polynomial_division p m hm.ne_zero
      have hra : aeval T r=0 := by
        rw [hqr,map_add,map_mul,hma,mul_zero,zero_add] at hp
        exact hp
      have hr0 : r=0 := by
        rcases hr with hr|hr
        · exact hr
        · by_contra hne
          let r' := normalize r
          have hmon : r'.Monic := Polynomial.monic_normalize hne
          have ha' : aeval T r'=0 := by
            change aeval T (normalize r)=0
            rw [normalize_apply,map_mul,hra,zero_mul]
          have hle := hmin r' hmon ha'
          change m.natDegree ≤ (normalize r).natDegree at hle
          rw [Polynomial.natDegree_normalize] at hle
          rw [Polynomial.degree_eq_natDegree hne,Polynomial.degree_eq_natDegree hm.ne_zero] at hr
          exact (not_lt_of_ge hle) (by exact_mod_cast hr)
      refine ⟨q,?_⟩
      simpa [hr0,mul_comm] using hqr
    · rintro ⟨q,rfl⟩
      rw [map_mul,hma,zero_mul]
  refine ⟨m,⟨hm,hma,hdiv⟩,?_⟩
  intro p hp
  exact dvd_antisymm_of_normalize_eq hp.1.normalize_eq_self hm.normalize_eq_self
    ((hp.2.2 m).mp hma) ((hdiv p).mp hp.2.1)

theorem minimal_polynomial_printed_proof (T : Module.End K V) :
    Pending.MinimalPolynomialUniqueGoal T := by
  obtain ⟨m,hm,_⟩ := minimal_polynomial_by_least_degree T
  have hmin (q : K[X]) (hq : q.Monic) (hz : aeval T q=0) : m.degree ≤ q.degree :=
    Polynomial.degree_le_of_dvd ((hm.2.2 q).mp hz) hq.ne_zero
  refine ⟨m,⟨hm.1,hm.2.1,hmin⟩,?_⟩
  intro p hp
  have hd := (hm.2.2 p).mp hp.2.1
  have he : p.degree=m.degree :=
    le_antisymm (hp.2.2 m hm.1 hm.2.1) (hmin p hp.1 hp.2.1)
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le hm.1 hp.1 hd
  rw [Polynomial.degree_eq_natDegree hp.1.ne_zero,
      Polynomial.degree_eq_natDegree hm.1.ne_zero] at he
  exact_mod_cast he.le

end LeastDegree039

section BezoutLeast039
variable {K : Type*} [Field K]

theorem monic_gcd_by_least_degree (p q : K[X]) : Pending.MonicGCDGoal p q := by
  classical
  intro hpq
  let L : K[X] → Prop := fun d => ∃ a b : K[X], d=a*p+b*q
  let P : ℕ → Prop := fun n => ∃ d : K[X], d≠0 ∧ L d ∧ d.natDegree=n
  have hex : ∃ n,P n := by
    rcases hpq with hp|hq
    · exact ⟨p.natDegree,p,hp,⟨1,0,by simp⟩,rfl⟩
    · exact ⟨q.natDegree,q,hq,⟨0,1,by simp⟩,rfl⟩
  obtain ⟨g,hg,⟨a,b,hab⟩,hgn⟩ := Nat.find_spec hex
  let d := normalize g
  have hd : d.Monic := Polynomial.monic_normalize hg
  have hdn : d.natDegree=Nat.find hex := by
    dsimp [d]
    rw [Polynomial.natDegree_normalize,hgn]
  have hdL : L d := by
    refine ⟨a*(normUnit g : K[X]),b*(normUnit g : K[X]),?_⟩
    change normalize g=_
    rw [normalize_apply,hab]
    ring
  have hmin (r : K[X]) (hr : r≠0) (hL : L r) : d.natDegree ≤ r.natDegree := by
    rw [hdn]
    exact Nat.find_min' hex ⟨r,hr,hL,rfl⟩
  have hdiv (f : K[X]) (hf : L f) : d ∣ f := by
    obtain ⟨u,v,huv⟩ := hf
    obtain ⟨c,e,hce,he⟩ := polynomial_division f d hd.ne_zero
    obtain ⟨a',b',hdab⟩ := hdL
    have heL : L e := by
      refine ⟨u-c*a',v-c*b',?_⟩
      calc
        e=f-c*d := by rw [hce]; ring
        _=(u-c*a')*p+(v-c*b')*q := by rw [huv,hdab]; ring
    have he0 : e=0 := by
      rcases he with he|he
      · exact he
      · by_contra hne
        have hle := hmin e hne heL
        rw [Polynomial.degree_eq_natDegree hne,Polynomial.degree_eq_natDegree hd.ne_zero] at he
        exact (not_lt_of_ge hle) (by exact_mod_cast he)
    exact ⟨c,by simpa [he0,mul_comm] using hce⟩
  have hdp : d∣p := hdiv p ⟨1,0,by simp⟩
  have hdq : d∣q := hdiv q ⟨0,1,by simp⟩
  have hgreat (t : K[X]) (hp : t∣p) (hq : t∣q) : t∣d := by
    obtain ⟨u,v,huv⟩ := hdL
    rw [huv]
    exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right hq _)
  refine ⟨d,⟨hd,hdp,hdq,hgreat,hdL⟩,?_⟩
  intro d' h
  exact dvd_antisymm_of_normalize_eq h.1.normalize_eq_self hd.normalize_eq_self
    (hgreat d' h.2.1 h.2.2.1) (h.2.2.2.1 d hdp hdq)

end BezoutLeast039

#print axioms annihilator_exists_from_dependent_powers
#print axioms monic_annihilator_from_dependent_powers
#print axioms minimal_polynomial_by_least_degree
#print axioms minimal_polynomial_printed_proof
#print axioms monic_gcd_by_least_degree


-- Lecture 9: explicit matrix entries in the ordered chain basis.
section JordanMatrix040
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def jordanBlock (a : K) (s : ℕ) : Matrix (Fin s) (Fin s) K :=
  fun i j => (if i=j then a else 0)+(if i.val+1=j.val then 1 else 0)

theorem jordan_block_diagonal (a : K) (s : ℕ) (i : Fin s) :
    jordanBlock a s i i=a := by
  simp [jordanBlock]

theorem jordan_block_superdiagonal (a : K) (s : ℕ) (i j : Fin s)
    (h : i.val+1=j.val) : jordanBlock a s i j=1 := by
  have hne : i≠j := by
    intro he
    subst j
    omega
  simp [jordanBlock,hne,h]

theorem jordan_block_other_entries (a : K) (s : ℕ) (i j : Fin s)
    (h : i≠j) (h' : i.val+1≠j.val) : jordanBlock a s i j=0 := by
  simp [jordanBlock,h,h']

theorem jordan_block_matrix_entries (T : Module.End K V) (J : Pending.JordanData T)
    (i : Fin J.r) (j k : Fin (J.s i)) :
    LinearMap.toMatrix J.b J.b T ⟨i,j⟩ ⟨i,k⟩ =
      jordanBlock (J.a i) (J.s i) j k := by
  classical
  have hdiag : J.b.coord ⟨i,j⟩ (J.b ⟨i,k⟩)=if j=k then 1 else 0 := by
    rw [dual_coordinate_delta]
    have he : (⟨i,j⟩ : Σ l : Fin J.r, Fin (J.s l))=⟨i,k⟩ ↔ j=k := by
      constructor
      · intro h
        exact Fin.ext (congrArg (fun z : Σ l : Fin J.r, Fin (J.s l) => z.2.val) h)
      · rintro rfl
        rfl
    rw [if_congr he rfl rfl]
  rw [LinearMap.toMatrix_apply,← Basis.coord_apply,J.action,map_add,map_smul,hdiag]
  simp only [smul_eq_mul,jordanBlock]
  by_cases hk : k.val=0
  · rw [if_pos hk,map_zero,if_neg (by omega : j.val+1≠k.val)]
    split_ifs <;> simp
  · rw [if_neg hk,dual_coordinate_delta]
    have he : (⟨i,j⟩ : Σ l : Fin J.r, Fin (J.s l))=
        ⟨i,⟨k.val-1,lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩⟩ ↔ j.val+1=k.val := by
      constructor
      · intro h
        have hv := congrArg (fun z : Σ l : Fin J.r, Fin (J.s l) => z.2.val) h
        change j.val=k.val-1 at hv
        omega
      · intro h
        have hj : j=(⟨k.val-1,lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin (J.s i)) := by
          apply Fin.ext
          change j.val=k.val-1
          omega
        rw [hj]
    rw [if_congr he rfl rfl]
    by_cases h : j=k <;> simp [h]

theorem jordan_off_block_zero (T : Module.End K V) (J : Pending.JordanData T)
    (i l : Fin J.r) (h : i≠l) (j : Fin (J.s i)) (k : Fin (J.s l)) :
    LinearMap.toMatrix J.b J.b T ⟨i,j⟩ ⟨l,k⟩=0 := by
  classical
  have hz (m : Fin (J.s l)) : J.b.coord ⟨i,j⟩ (J.b ⟨l,m⟩)=0 := by
    rw [dual_coordinate_delta,if_neg]
    exact fun he => h (congrArg Sigma.fst he)
  rw [LinearMap.toMatrix_apply,← Basis.coord_apply,J.action,map_add,map_smul,hz,smul_zero,zero_add]
  split_ifs
  · exact map_zero _
  · exact hz _

theorem complex_jordan_matrix_exists {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) :
    ∃ J : Pending.JordanData T,
      (∀ i j k, LinearMap.toMatrix J.b J.b T ⟨i,j⟩ ⟨i,k⟩ =
        jordanBlock (J.a i) (J.s i) j k) ∧
      (∀ i l, i≠l → ∀ j k, LinearMap.toMatrix J.b J.b T ⟨i,j⟩ ⟨l,k⟩=0) ∧
      (∀ J' : Pending.JordanData T, ∃ e : Fin J.r ≃ Fin J'.r,
        ∀ i, J.s i=J'.s (e i) ∧ J.a i=J'.a (e i)) := by
  obtain ⟨J⟩ := complex_jordan_exists T
  exact ⟨J,jordan_block_matrix_entries T J,jordan_off_block_zero T J,
    jordan_block_permutation T J⟩

end JordanMatrix040

-- Lecture 15: the matrix of a real symmetric bilinear form, and its
-- diagonal quadratic expression in an arbitrary basis.
section Quadratic040
variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]

noncomputable def quadraticFromBilinear (B : LinearMap.BilinForm ℝ V) (x : V) : ℝ := B x x

theorem quadratic_form_matrix (B : LinearMap.BilinForm ℝ V)
    (b : Basis ι ℝ V) (hB : ∀ x y, B x y=B y x) :
    ∃ A : Matrix ι ι ℝ, A.transpose=A ∧
      (∀ i j, A i j=B (b i) (b j)) ∧
      (∀ x, quadraticFromBilinear B x=
        dotProduct (fun i => b.repr x i) (Matrix.mulVec A (fun i => b.repr x i))) := by
  classical
  let A : Matrix ι ι ℝ := fun i j => B (b i) (b j)
  refine ⟨A,?_,fun _ _ => rfl,?_⟩
  · ext i j
    exact hB (b j) (b i)
  · intro x
    let c : ι → ℝ := fun i => b.repr x i
    have hx : (∑ i,c i • b i)=x := b.sum_repr x
    change B x x=dotProduct c (Matrix.mulVec A c)
    calc
      B x x = B (∑ i,c i • b i) (∑ j,c j • b j) := by rw [hx]
      _ = ∑ i,c i*(∑ j,A i j*c j) := by
        simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [A]
        rw [hB (b j) (b i)]
        ring
      _ = _ := rfl

end Quadratic040

#print axioms jordan_block_diagonal
#print axioms jordan_block_superdiagonal
#print axioms jordan_block_other_entries
#print axioms jordan_block_matrix_entries
#print axioms jordan_off_block_zero
#print axioms complex_jordan_matrix_exists
#print axioms quadratic_form_matrix


-- The finite geometric series used in the proofs of lectures 8 and 9.
section FiniteSeries041
variable {R : Type*} [Ring R]

theorem geometric_sum_right_telescope (N : R) (n : ℕ) :
    (∑ j ∈ Finset.range n,N^j)*(1-N)=1-N^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,add_mul,ih,pow_succ]
    noncomm_ring

theorem geometric_sum_left_telescope (N : R) (n : ℕ) :
    (1-N)*(∑ j ∈ Finset.range n,N^j)=1-N^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ']
    noncomm_ring

theorem one_sub_nilpotent_explicit_inverse (N : R) (n : ℕ) (h : N^n=0) :
    (∑ j ∈ Finset.range n,N^j)*(1-N)=1 ∧
      (1-N)*(∑ j ∈ Finset.range n,N^j)=1 := by
  rw [geometric_sum_right_telescope,geometric_sum_left_telescope,h,sub_zero]
  exact ⟨rfl,rfl⟩

-- Coefficient telescoping in the printed Cayley--Hamilton proof.
theorem cayley_hamilton_coefficient_telescope (A : R) (B : ℕ → R) (n : ℕ) :
    (∑ j ∈ Finset.range n,A^j*(B j-A*B (j+1)))=B 0-A^n*B n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,pow_succ]
    noncomm_ring

end FiniteSeries041

section ShiftInverse041
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem nilpotent_scalar_shift_inverse (N : Module.End K V) (c : K)
    (hc : c≠0) (s : ℕ) (hN : N^s=0) :
    let A := c • (1 : Module.End K V)+N
    let Q := c⁻¹ • (∑ j ∈ Finset.range s,(-c⁻¹ • N)^j)
    A*Q=1 ∧ Q*A=1 := by
  let M : Module.End K V := -c⁻¹ • N
  have hM : M^s=0 := by
    dsimp [M]
    rw [_root_.smul_pow,hN,smul_zero]
  have hA : c • (1 : Module.End K V)+N=c • (1-M) := by
    dsimp [M]
    rw [smul_sub,smul_smul, mul_neg, mul_inv_cancel₀ hc, neg_one_smul,sub_neg_eq_add]
  let S : Module.End K V := ∑ j ∈ Finset.range s,M^j
  have he := one_sub_nilpotent_explicit_inverse M s hM
  change (c • (1 : Module.End K V)+N)*(c⁻¹ • S)=1 ∧
    (c⁻¹ • S)*(c • (1 : Module.End K V)+N)=1
  rw [hA]
  constructor
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ hc,one_smul]
    exact he.2
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,inv_mul_cancel₀ hc,one_smul]
    exact he.1

end ShiftInverse041

#print axioms geometric_sum_right_telescope
#print axioms geometric_sum_left_telescope
#print axioms one_sub_nilpotent_explicit_inverse
#print axioms cayley_hamilton_coefficient_telescope
#print axioms nilpotent_scalar_shift_inverse


-- Lecture 6: left multiplication by the characteristic matrix, followed
-- by coefficient comparison and a finite telescoping sum.
section CayleyHamilton042
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

theorem matrix_cayley_hamilton_by_coefficients (A : Matrix ι ι K) :
    aeval A A.charpoly=0 := by
  classical
  let B : (Matrix ι ι K)[X] := matPolyEquiv (Matrix.adjugate (Matrix.charmatrix A))
  have hmat : Matrix.charmatrix A * Matrix.adjugate (Matrix.charmatrix A) =
      A.charpoly • (1 : Matrix ι ι K[X]) := Matrix.mul_adjugate _
  have hpoly : (X-C A)*B=A.charpoly.map (algebraMap K (Matrix ι ι K)) := by
    have h := congrArg matPolyEquiv hmat
    simpa only [map_mul,Matrix.matPolyEquiv_charmatrix,matPolyEquiv_smul_one,B] using h
  let D : ℕ → Matrix ι ι K := fun j => if j=0 then 0 else B.coeff (j-1)
  have hc (j : ℕ) : D j-A*D (j+1) =
      algebraMap K (Matrix ι ι K) (A.charpoly.coeff j) := by
    have h := congrArg (fun p : (Matrix ι ι K)[X] => p.coeff j) hpoly
    rw [sub_mul,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_map] at h
    cases j with
    | zero => simpa [D,Polynomial.coeff_X_mul_zero] using h
    | succ j => simpa [D,Polynomial.coeff_X_mul] using h
  let n := max A.charpoly.natDegree (B.natDegree+1)+1
  have hn : A.charpoly.natDegree < n := by
    dsimp [n]
    omega
  have hBn : B.natDegree < n-1 := by
    dsimp [n]
    omega
  have hD0 : D 0=0 := by simp [D]
  have hDn : D n=0 := by
    dsimp [D]
    have hn0 : n≠0 := by omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hBn
  calc
    aeval A A.charpoly =
        ∑ j ∈ Finset.range n,A.charpoly.coeff j • A^j :=
      Polynomial.aeval_eq_sum_range' hn A
    _ = ∑ j ∈ Finset.range n,A^j*(D j-A*D (j+1)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hc,Algebra.smul_def]
      exact Algebra.commutes (A.charpoly.coeff j) (A^j)
    _ = D 0-A^n*D n := cayley_hamilton_coefficient_telescope A D n
    _ = 0 := by rw [hD0,hDn,mul_zero,sub_zero]

theorem cayley_hamilton_printed_proof {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K V) : aeval T T.charpoly=0 := by
  let b := Module.finBasis K V
  let e := LinearMap.toMatrixAlgEquiv b
  apply e.injective
  rw [← Polynomial.aeval_algHom_apply, map_zero,
    ← characteristic_basis_independence T b]
  exact matrix_cayley_hamilton_by_coefficients (e T)

end CayleyHamilton042

-- Lecture 14: construct a positive square root by a diagonal spectral
-- expansion, then compare it on the eigenvectors of any other positive root.
section SquareRoot042
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

noncomputable def realSpectralMultiplier {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (d : ι → ℝ) : E →ₗ[𝕜] E :=
  b.toBasis.constr 𝕜 (fun i => (d i : 𝕜) • b i)

theorem real_spectral_multiplier_on_basis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (d : ι → ℝ) (i : ι) :
    realSpectralMultiplier b d (b i)=(d i : 𝕜) • b i :=
  b.toBasis.constr_basis _ _ _

theorem real_spectral_multiplier_coordinate {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (d : ι → ℝ) (i : ι) (x : E) :
    inner 𝕜 (b i) (realSpectralMultiplier b d x) =
      (d i : 𝕜)*inner 𝕜 (b i) x := by
  let S := realSpectralMultiplier b d
  have hS : S.adjoint (b i)=star (d i : 𝕜) • b i :=
    orthonormal_eigenbasis_adjoint S b (fun j => (d j : 𝕜))
      (real_spectral_multiplier_on_basis b d) i
  change inner 𝕜 (b i) (S x)=_
  rw [← LinearMap.adjoint_inner_left,hS,inner_smul_left]
  simp only [starRingEnd_apply,star_star]

theorem real_spectral_multiplier_positive {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (d : ι → ℝ) (hd : ∀ i,0 ≤ d i) :
    (realSpectralMultiplier b d).IsPositive := by
  let A := realSpectralMultiplier b (fun i => Real.sqrt (d i))
  have he : A.adjoint.comp A=realSpectralMultiplier b d := by
    apply b.toBasis.ext
    intro i
    change A.adjoint (A (b i))=_
    rw [show A (b i)=((Real.sqrt (d i) : ℝ) : 𝕜) • b i from
      real_spectral_multiplier_on_basis b _ i,map_smul,
      orthonormal_eigenbasis_adjoint A b (fun j => ((Real.sqrt (d j) : ℝ) : 𝕜))
        (real_spectral_multiplier_on_basis b _) i,
      smul_smul]
    change (((Real.sqrt (d i) : ℝ) : 𝕜) * star ((Real.sqrt (d i) : ℝ) : 𝕜)) • b i = realSpectralMultiplier b d (b i)
    rw [show star ((Real.sqrt (d i) : ℝ) : 𝕜) = ((Real.sqrt (d i) : ℝ) : 𝕜) by simp [RCLike.star_def],real_spectral_multiplier_on_basis]
    have h : Real.sqrt (d i)*Real.sqrt (d i)=d i := Real.mul_self_sqrt (hd i)
    exact congrArg (fun z : 𝕜 => z • b i) (by exact_mod_cast h)
  rw [← he]
  exact gram_positive A

theorem positive_square_root_spectral_formula (B : E →ₗ[𝕜] E)
    (hB : B.IsPositive) :
    let b := hB.1.eigenvectorBasis rfl
    let d := hB.1.eigenvalues rfl
    let S := realSpectralMultiplier b (fun i => Real.sqrt (d i))
    S.IsPositive ∧ S.comp S=B ∧
      (∀ x, S x=∑ i, inner 𝕜 (b i) x • (((Real.sqrt (d i) : ℝ) : 𝕜) • b i)) ∧
      (∀ μ : ℝ, 0 ≤ μ → ∀ x : E,B x=(μ : 𝕜) • x → S x=((Real.sqrt μ : ℝ) : 𝕜) • x) := by
  classical
  let b := hB.1.eigenvectorBasis rfl
  let d := hB.1.eigenvalues rfl
  let S := realSpectralMultiplier b (fun i => Real.sqrt (d i))
  have hd (i : Fin (Module.finrank 𝕜 E)) : 0 ≤ d i := hB.nonneg_eigenvalues rfl i
  have hb (i : Fin (Module.finrank 𝕜 E)) : B (b i)=(d i : 𝕜) • b i :=
    hB.1.apply_eigenvectorBasis rfl i
  have hBeq : B=realSpectralMultiplier b d := by
    apply b.toBasis.ext
    intro i
    change B (b i)=realSpectralMultiplier b d (b i)
    rw [hb,real_spectral_multiplier_on_basis]
  change S.IsPositive ∧ S.comp S=B ∧ (∀ x, S x=∑ i, inner 𝕜 (b i) x • (((Real.sqrt (d i) : ℝ) : 𝕜) • b i)) ∧ (∀ μ : ℝ, 0 ≤ μ → ∀ x : E,B x=(μ : 𝕜) • x → S x=((Real.sqrt μ : ℝ) : 𝕜) • x)
  refine ⟨real_spectral_multiplier_positive b _ (fun i => Real.sqrt_nonneg _),?_,?_,?_⟩
  · apply b.toBasis.ext
    intro i
    change S (S (b i))=B (b i)
    have hSi : S (b i)=((Real.sqrt (d i) : ℝ) : 𝕜) • b i := real_spectral_multiplier_on_basis b _ i
    rw [hSi,map_smul,hSi,smul_smul,hb]
    exact congrArg (fun z : 𝕜 => z • b i) (by exact_mod_cast Real.mul_self_sqrt (hd i))
  · intro x
    calc
      S x=S (∑ i,inner 𝕜 (b i) x • b i) := congrArg S (b.sum_repr' x).symm
      _=_ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,show S (b i)=((Real.sqrt (d i) : ℝ) : 𝕜) • b i from real_spectral_multiplier_on_basis b _ i]
  · intro μ hμ x hx
    apply b.toBasis.repr.injective
    ext i
    simp only [OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply]
    change inner 𝕜 (b i) (S x)=inner 𝕜 (b i) (((Real.sqrt μ : ℝ) : 𝕜) • x)
    rw [real_spectral_multiplier_coordinate,inner_smul_right]
    have he := congrArg (fun y : E => inner 𝕜 (b i) y) hx
    rw [hBeq,real_spectral_multiplier_coordinate,inner_smul_right] at he
    by_cases hi : d i=μ
    · rw [hi]
    · have hne : (d i : 𝕜)-(μ : 𝕜)≠0 := by
        apply sub_ne_zero.mpr
        exact_mod_cast hi
      have hz : ((d i : 𝕜)-(μ : 𝕜))*inner 𝕜 (b i) x=0 := by
        rw [sub_mul,he,sub_self]
      rw [(mul_eq_zero.mp hz).resolve_left hne,mul_zero,mul_zero]

theorem positive_operator_square_root_by_spectrum (B : E →ₗ[𝕜] E) :
    Pending.PositiveRootGoal B := by
  intro hB
  let b := hB.1.eigenvectorBasis rfl
  let d := hB.1.eigenvalues rfl
  let S := realSpectralMultiplier b (fun i => Real.sqrt (d i))
  have hS := positive_square_root_spectral_formula B hB
  change S.IsPositive ∧ S.comp S=B ∧ _ at hS
  refine ⟨S,⟨hS.1,hS.2.1⟩,?_⟩
  intro R hR
  let c := hR.1.1.eigenvectorBasis rfl
  let μ := hR.1.1.eigenvalues rfl
  have hμ (i : Fin (Module.finrank 𝕜 E)) : 0 ≤ μ i := hR.1.nonneg_eigenvalues rfl i
  have hRc (i : Fin (Module.finrank 𝕜 E)) : R (c i)=(μ i : 𝕜) • c i :=
    hR.1.1.apply_eigenvectorBasis rfl i
  apply c.toBasis.ext
  intro i
  have hBc : B (c i)=((μ i^2 : ℝ) : 𝕜) • c i := by
    rw [← hR.2]
    change R (R (c i))=_
    rw [hRc,map_smul,hRc,smul_smul]
    norm_cast <;> ring
  have hSc := hS.2.2.2 (μ i^2) (sq_nonneg _) (c i) hBc
  change S (c i)=_ at hSc
  rw [Real.sqrt_sq (hμ i)] at hSc
  exact (hRc i).trans hSc.symm

end SquareRoot042

#print axioms matrix_cayley_hamilton_by_coefficients
#print axioms cayley_hamilton_printed_proof
#print axioms real_spectral_multiplier_on_basis
#print axioms real_spectral_multiplier_coordinate
#print axioms real_spectral_multiplier_positive
#print axioms positive_square_root_spectral_formula
#print axioms positive_operator_square_root_by_spectrum


-- Lecture 5: local descent at a nonzero minimum. Factor the translated
-- difference by its exact order at zero. Continuity of the remaining
-- polynomial gives the small remainder estimate.
theorem complex_polynomial_root_from_minimum (p : ℂ[X]) (hp : 0 < p.degree) :
    ∃ z : ℂ,p.IsRoot z := by
  classical
  obtain ⟨z,hz⟩ := complex_polynomial_minimum_from_growth p hp
  refine ⟨z,?_⟩
  change p.eval z=0
  by_contra h0
  let a := p.eval z
  let q := p.comp (X+C z)-C a
  have hqeval (x : ℂ) : q.eval x=p.eval (x+z)-a := by
    simp [q,Polynomial.eval_comp]
  have hq0 : q.eval 0=0 := by simp [hqeval,a]
  have hq : q≠0 := by
    intro he
    have hconst : p=C a := by
      apply Polynomial.funext
      intro x
      have h := hqeval (x-z)
      rw [he,Polynomial.eval_zero,sub_add_cancel] at h
      simpa using (sub_eq_zero.mp h.symm)
    rw [hconst] at hp
    exact (not_lt_of_ge (Polynomial.degree_C_le : (C a).degree ≤ 0)) hp
  let k := q.rootMultiplicity 0
  obtain ⟨r,hr,hrnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq 0
  have hfactor : q=X^k*r := by simpa [k] using hr
  have hr0 : r.eval 0≠0 := by
    intro he
    exact hrnd (Polynomial.dvd_iff_isRoot.mpr he)
  have hk : 0 < k := by
    by_contra! h
    have h' : k=0 := by omega
    rw [hfactor,h',pow_zero,one_mul] at hq0
    exact hr0 hq0
  obtain ⟨w,hw⟩ := complex_nth_root_from_log (-a/r.eval 0) k hk
  have ha : a≠0 := h0
  have hwn : w^k*r.eval 0 = -a := by
    rw [hw,div_mul_cancel₀ _ hr0]
  have hnormw : ‖w‖^k*‖r.eval 0‖=‖a‖ := by
    have h := congrArg norm hwn
    simpa only [norm_mul,norm_pow,norm_neg] using h
  have hcont : ContinuousAt (fun x : ℂ => r.eval x) 0 := r.continuous.continuousAt
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp hcont
    (‖r.eval 0‖/2) (div_pos (norm_pos_iff.mpr hr0) (by norm_num))
  let t : ℝ := min (δ/(‖w‖+1)) 1 / 2
  have hwden : 0<‖w‖+1 := by positivity
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have ht1 : t < 1 := by
    have hm := min_le_right (δ/(‖w‖+1)) (1:ℝ)
    dsimp [t]
    linarith
  have htδ : t*(‖w‖+1) < δ := by
    have hm := min_le_left (δ/(‖w‖+1)) (1:ℝ)
    have hle : t ≤ δ/(‖w‖+1)/2 := by dsimp [t]; linarith
    have hh : t*(‖w‖+1) ≤ δ/2 := by
      apply (le_div_iff₀ hwden).mp
      convert hle using 1 <;> field_simp <;> ring
    linarith
  let x : ℂ := (t : ℂ)*w
  have hnx : ‖x‖=t*‖w‖ := by
    simp [x,norm_mul,Complex.norm_real,abs_of_pos ht]
  have hxd : dist x 0 < δ := by
    rw [dist_zero_right,hnx]
    nlinarith
  have herror : ‖r.eval x-r.eval 0‖<‖r.eval 0‖/2 := by
    have he := hnear hxd
    simpa only [dist_eq_norm] using he
  have htkn : 0 < t^k := pow_pos ht _
  have htkl : t^k ≤ 1 := pow_le_one₀ ht.le ht1.le
  have heval : p.eval (x+z)=
      (1-(t^k : ℂ))*a+x^k*(r.eval x-r.eval 0) := by
    have he := hqeval x
    rw [hfactor,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X] at he
    have hxa : x^k*r.eval 0=-(t^k : ℂ)*a := by
      simp only [x,mul_pow,mul_assoc,hwn]
      ring
    linear_combination -he+hxa
  have hfirst : ‖(1-(t^k : ℂ))*a‖=(1-t^k)*‖a‖ := by
    rw [norm_mul,← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real]
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr htkl)]
  have hsecond : ‖x^k*(r.eval x-r.eval 0)‖≤t^k*‖a‖/2 := by
    rw [norm_mul,norm_pow,hnx,mul_pow]
    calc
      t^k*‖w‖^k*‖r.eval x-r.eval 0‖ ≤
          t^k*‖w‖^k*(‖r.eval 0‖/2) :=
        mul_le_mul_of_nonneg_left herror.le (by positivity)
      _=(t^k*(‖w‖^k*‖r.eval 0‖))/2 := by ring
      _=t^k*‖a‖/2 := by rw [hnormw]
  have hlt : ‖p.eval (x+z)‖<‖a‖ := by
    rw [heval]
    calc
      _ ≤ ‖(1-(t^k : ℂ))*a‖+‖x^k*(r.eval x-r.eval 0)‖ := norm_add_le _ _
      _ ≤ (1-t^k)*‖a‖+t^k*‖a‖/2 := by rw [hfirst]; exact add_le_add_right hsecond _
      _ < ‖a‖ := by
        have hpos : 0 < t^k*‖a‖ := mul_pos htkn (norm_pos_iff.mpr ha)
        linarith
  exact (not_lt_of_ge (hz (x+z))) hlt

#print axioms complex_polynomial_root_from_minimum


-- Remove one linear factor at a time, using the preceding root existence
-- proof rather than the algebraic-closure instance.
theorem complex_monic_factorization_by_induction (p : ℂ[X]) (hp : p.Monic) :
    ∃ l : List ℂ, l.length=p.natDegree ∧
      p=(l.map (fun z => X-C z)).prod := by
  classical
  generalize hn : p.natDegree=n
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hz : n=0
    · have hdeg : p.natDegree=0 := hn.trans hz
      have he : p=1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
        have hc : p.coeff 0=1 := by
          simpa [Polynomial.leadingCoeff,hdeg] using hp.leadingCoeff
        rw [hc,C_1]
      exact ⟨[],by simp [hz],by simp [he]⟩
    · have hpos : 0 < p.degree := by
        rw [Polynomial.degree_eq_natDegree hp.ne_zero,hn]
        exact_mod_cast Nat.pos_of_ne_zero hz
      obtain ⟨a,ha⟩ := complex_polynomial_root_from_minimum p hpos
      obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
      have hmon : q.Monic := (Polynomial.monic_X_sub_C a).of_mul_monic_left
        (hq ▸ hp)
      have hdeg : n=1+q.natDegree := by
        rw [← hn,hq,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a)
          hmon.ne_zero,Polynomial.natDegree_X_sub_C]
      obtain ⟨l,hl,he⟩ := ih q.natDegree (by omega) q hmon rfl
      refine ⟨a::l,?_,?_⟩
      · simp [hl]
        omega
      · simp only [List.map_cons,List.prod_cons]
        exact hq.trans (congrArg (fun f : ℂ[X] => (X-C a)*f) he)

#print axioms complex_monic_factorization_by_induction


-- Lecture 13: restriction to an invariant orthogonal complement.
section SpectralInduction045
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

theorem normal_restriction_adjoint (T : E →ₗ[𝕜] E) (W : Submodule 𝕜 E)
    (hT : ∀ x ∈ W,T x ∈ W) (hA : ∀ x ∈ W,T.adjoint x ∈ W) :
    (T.restrict hT).adjoint=T.adjoint.restrict hA := by
  symm
  apply (adjoint_unique (T.restrict hT) (T.adjoint.restrict hA)).mpr
  intro y x
  change inner 𝕜 (T.adjoint (y : E)) (x : E)=inner 𝕜 (y : E) (T (x : E))
  exact (adjoint_unique T T.adjoint).mp rfl y x

theorem normal_restriction (T : E →ₗ[𝕜] E) (W : Submodule 𝕜 E)
    (h : IsStarNormal T) (hT : ∀ x ∈ W,T x ∈ W)
    (hA : ∀ x ∈ W,T.adjoint x ∈ W) :
    IsStarNormal (T.restrict hT) := by
  constructor
  change (T.restrict hT).adjoint.comp (T.restrict hT)=
    (T.restrict hT).comp (T.restrict hT).adjoint
  rw [normal_restriction_adjoint T W hT hA]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change T.adjoint (T (x : E))=T (T.adjoint (x : E))
  exact LinearMap.congr_fun h.star_comm_self x

theorem normal_orthogonal_complement_adjoint_invariant (T : E →ₗ[𝕜] E)
    (h : IsStarNormal T) (a : 𝕜) (x : E)
    (hx : x ∈ (Module.End.eigenspace T a)ᗮ) : T.adjoint x ∈ (Module.End.eigenspace T a)ᗮ := by
  intro y hy
  have he : T y=a • y := Module.End.mem_eigenspace_iff.mp hy
  rw [← adjoint_relation T y x,he,inner_smul_left,hx y hy,mul_zero]

theorem eigenspaces_span_lift_from_complement (T : E →ₗ[𝕜] E)
    (a : 𝕜) (hW : ∀ x ∈ (Module.End.eigenspace T a)ᗮ,T x ∈ (Module.End.eigenspace T a)ᗮ)
    (hs : (⨆ b : 𝕜,Module.End.eigenspace (T.restrict hW) b)=⊤) :
    (⨆ b : 𝕜,Module.End.eigenspace T b)=⊤ := by
  let U := Module.End.eigenspace T a
  let W := Uᗮ
  let L := ⨆ b : 𝕜,Module.End.eigenspace T b
  have hU : U ≤ L := le_iSup (Module.End.eigenspace T) a
  have hW' : W ≤ L := by
    have hsub : (⨆ b : 𝕜,Module.End.eigenspace (T.restrict hW) b) ≤ L.comap W.subtype := by
      apply iSup_le
      intro b x hx
      change (x : E)∈L
      apply le_iSup (fun b => Module.End.eigenspace T b) b
      apply Module.End.mem_eigenspace_iff.mpr
      exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)
    rw [hs] at hsub
    intro x hx
    exact hsub (show (⟨x,hx⟩ : W)∈(⊤ : Submodule 𝕜 W) from Submodule.mem_top)
  apply top_unique
  rw [← (orthogonal_decomposition U).sup_eq_top]
  exact sup_le hU hW'

theorem eigenspace_complement_finrank_lt (T : E →ₗ[𝕜] E)
    (a : 𝕜) (ha : Module.End.HasEigenvalue T a) :
    Module.finrank 𝕜 (Module.End.eigenspace T a)ᗮ < Module.finrank 𝕜 E := by
  have hne : Module.End.eigenspace T a≠⊥ := Module.End.hasEigenvalue_iff.mp ha
  have hp : 0 < Module.finrank 𝕜 (Module.End.eigenspace T a) := by
    by_contra! hz
    exact hne (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz))
  have hd := (Module.End.eigenspace T a).finrank_add_finrank_orthogonal
  omega

end SpectralInduction045

-- Induction is parameterized by the eigenvalue existence result and by
-- whether self-adjointness must be preserved (the real case).
universe u045 v045
theorem normal_span_by_dimension_induction {𝕜 : Type u045} [RCLike 𝕜]
    (symmetric : Bool)
    (hex : ∀ (H : Type v045) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
      [FiniteDimensional 𝕜 H] [Nontrivial H] (T : H →ₗ[𝕜] H),
      IsStarNormal T → (symmetric=true → T.IsSymmetric) → ∃ a : 𝕜,Module.End.HasEigenvalue T a)
    (n : ℕ) :
    ∀ (H : Type v045) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
      [FiniteDimensional 𝕜 H] (T : H →ₗ[𝕜] H),
      Module.finrank 𝕜 H=n → IsStarNormal T →
      (symmetric=true → T.IsSymmetric) → (⨆ a : 𝕜,Module.End.eigenspace T a)=⊤ := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ _ T hn hT hS
    by_cases hz : n=0
    · have hzero : Module.finrank 𝕜 H=0 := hn.trans hz
      letI : Subsingleton H := Module.finrank_zero_iff.mp hzero
      exact Subsingleton.elim _ _
    · letI : Nontrivial H := (Module.finrank_pos_iff (R := 𝕜) (M := H)).mp (by omega)
      obtain ⟨a,ha⟩ := hex H T hT hS
      let W := (Module.End.eigenspace T a)ᗮ
      have hw : ∀ x ∈ W,T x∈W := fun x hx =>
        normal_orthogonal_complement_invariant T hT a x hx
      have hwa : ∀ x ∈ W,T.adjoint x∈W := fun x hx =>
        normal_orthogonal_complement_adjoint_invariant T hT a x hx
      have hdim : Module.finrank 𝕜 W < n := by
        rw [← hn]
        exact eigenspace_complement_finrank_lt T a ha
      have hnorm := normal_restriction T W hT hw hwa
      have hsym : symmetric=true → (T.restrict hw).IsSymmetric := by
        intro h
        exact (hS h).restrict_invariant hw
      have hspan := ih (Module.finrank 𝕜 W) hdim W (T.restrict hw) rfl hnorm hsym
      exact eigenspaces_span_lift_from_complement T a hw hspan

section SpectralAssembly045
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

theorem normal_spanning_eigenspaces_basis (T : E →ₗ[𝕜] E)
    (h : IsStarNormal T) (hs : (⨆ a : 𝕜,Module.End.eigenspace T a)=⊤) :
    Pending.OrthogonalEigenbasis T := by
  classical
  have hf : OrthogonalFamily 𝕜 (fun a : Module.End.Eigenvalues T => Module.End.eigenspace T a)
      (fun a => (Module.End.eigenspace T a).subtypeₗᵢ) :=
    (normal_orthogonal_eigenspaces T h).comp Subtype.coe_injective
  have hb : (⨆ a : Module.End.Eigenvalues T,Module.End.eigenspace T a)ᗮ=⊥ := by
    change (⨆ a : {a : 𝕜 // Module.End.eigenspace T a≠⊥},Module.End.eigenspace T a)ᗮ=⊥
    rw [iSup_ne_bot_subtype,hs,Submodule.top_orthogonal_eq_bot]
  have hi : DirectSum.IsInternal (fun a : Module.End.Eigenvalues T => Module.End.eigenspace T a) :=
    hf.isInternal_iff.mpr hb
  refine ⟨hi.subordinateOrthonormalBasis rfl hf,
    fun i => (hi.subordinateOrthonormalBasisIndex rfl i hf).val,?_⟩
  intro i
  exact Module.End.mem_eigenspace_iff.mp (hi.subordinateOrthonormalBasis_subordinate rfl i hf)

theorem symmetric_is_normal (T : E →ₗ[𝕜] E) (h : T.IsSymmetric) : IsStarNormal T := by
  have he : T=T.adjoint := (adjoint_unique T T).mpr h
  constructor
  change T.adjoint.comp T=T.comp T.adjoint
  rw [← he]

end SpectralAssembly045

theorem complex_normal_spectral_by_induction {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (T : H →ₗ[ℂ] H) : Pending.ComplexNormalSpectralGoal T := by
  refine ⟨?_,orthonormal_eigenbasis_implies_normal T⟩
  intro h
  apply normal_spanning_eigenspaces_basis T h
  exact normal_span_by_dimension_induction false
    (fun W _ _ _ _ R _ _ => eigenvalue_exists_complex R)
    (Module.finrank ℂ H) H T rfl h (by simp)

-- For real self-adjoint maps, use the existence of an eigenvalue from
-- the Rayleigh quotient theorem, not the full spectral theorem.
theorem real_selfadjoint_spectral_by_induction {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (T : H →ₗ[ℝ] H) : Pending.RealSpectralConverseGoal T := by
  constructor
  · intro h
    have hn := symmetric_is_normal T h
    have hs : (⨆ a : ℝ,Module.End.eigenspace T a)=⊤ :=
      normal_span_by_dimension_induction true
        (fun W _ _ _ _ R _ hR => ⟨_,(hR rfl).hasEigenvalue_iSup_of_finiteDimensional⟩)
        (Module.finrank ℝ H) H T rfl hn (fun _ => h)
    obtain ⟨b,d,hd⟩ := normal_spanning_eigenspaces_basis T hn hs
    exact ⟨b,d,by simpa using hd⟩
  · exact (selfadjoint_spectral_equivalence T).mpr

#print axioms normal_restriction_adjoint
#print axioms normal_restriction
#print axioms normal_orthogonal_complement_adjoint_invariant
#print axioms eigenspaces_span_lift_from_complement
#print axioms eigenspace_complement_finrank_lt
#print axioms normal_span_by_dimension_induction
#print axioms normal_spanning_eigenspaces_basis
#print axioms symmetric_is_normal
#print axioms complex_normal_spectral_by_induction
#print axioms real_selfadjoint_spectral_by_induction


-- Lectures 8 and 9: a polynomial nonzero at the eigenvalue acts
-- invertibly on a nilpotent perturbation of that scalar.
section PrimaryInverse046
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem polynomial_nilpotent_perturbation_inverse (T : Module.End K V)
    (a : K) (q : K[X]) (hq : q.eval a≠0)
    (hn : IsNilpotent (T-a • (1 : Module.End K V))) :
    ∃ Q : Module.End K V, aeval T q*Q=1 ∧ Q*aeval T q=1 := by
  have hd : (X-C a) ∣ q-C (q.eval a) := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [Polynomial.IsRoot]
  obtain ⟨p,hp⟩ := hd
  let N := T-a • (1 : Module.End K V)
  let M := N*aeval T p
  have hN : Commute N (aeval T p) := by
    change N*aeval T p=aeval T p*N
    have hc := polynomial_evaluation_commutes T (X-C a) p
    simpa [N,aeval_C,Algebra.algebraMap_eq_smul_one] using hc
  obtain ⟨s,hs⟩ := hn
  have hM : M^s=0 := by
    change (N*aeval T p)^s=0
    rw [hN.mul_pow,show N^s=0 from hs,zero_mul]
  have he : aeval T q=q.eval a • 1+M := by
    have hq' : q=C (q.eval a)+(X-C a)*p := by
      linear_combination hp
    conv_lhs => rw [hq']
    rw [map_add,map_mul,aeval_C,Algebra.algebraMap_eq_smul_one,
      show aeval T (X-C a)=N by simp [N,aeval_C,Algebra.algebraMap_eq_smul_one]]
  let Q : Module.End K V := (q.eval a)⁻¹ •
    (∑ j ∈ Finset.range s,(-(q.eval a)⁻¹ • M)^j)
  refine ⟨Q,?_⟩
  rw [he]
  exact nilpotent_scalar_shift_inverse M (q.eval a) hq s hM

theorem polynomial_restrict_intertwines (T : Module.End K V)
    (U : Submodule K V) (hU : ∀ x ∈ U,T x∈U)
    (p : K[X]) (x : U) :
    ((aeval (T.restrict hU) p x : U) : V)=aeval T p (x : V) := by
  have hpow (k : ℕ) :
      ((((T.restrict hU)^k) x : U) : V)=(T^k) (x : V) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',pow_succ']
      change T ((((T.restrict hU)^k) x : U) : V)=T ((T^k) (x : V))
      rw [ih]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply]
    change ((aeval (T.restrict hU) p x : U) : V)+
      ((aeval (T.restrict hU) q x : U) : V)=_
    rw [hp,hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial,Polynomial.aeval_monomial]
    change a • ((((T.restrict hU)^n) x : U) : V)=a • ((T^n) (x : V))
    rw [hpow]

theorem polynomial_injective_on_generalized_vectors (T : Module.End K V)
    (a : K) (q : K[X]) (hq : q.eval a≠0) (l : ℕ) (x : V)
    (hx : ((T-a • (1 : Module.End K V))^l) x=0)
    (hz : aeval T q x=0) : x=0 := by
  let G := T.genEigenspace a (l : ℕ∞)
  have hxG : x∈G := by
    change x∈T.genEigenspace a (l : ℕ∞)
    rw [Module.End.genEigenspace_nat]
    exact hx
  obtain ⟨hT,N,hn,he⟩ := primary_restriction_nilpotent T a l
  let A : Module.End K G := T.restrict hT
  have hnil : IsNilpotent (A-a • (1 : Module.End K G)) := by
    change IsNilpotent (T.restrict hT-a • 1)
    rw [he,add_sub_cancel_left]
    exact hn
  obtain ⟨Q,_,hQ⟩ := polynomial_nilpotent_perturbation_inverse A a q hq hnil
  let y : G := ⟨x,hxG⟩
  have hy : aeval A q y=0 := by
    apply Subtype.ext
    rw [polynomial_restrict_intertwines T G hT q y]
    exact hz
  have hzero : y=0 := by
    have h := LinearMap.congr_fun hQ y
    change Q (aeval A q y)=y at h
    rw [hy,map_zero] at h
    exact h.symm
  exact congrArg Subtype.val hzero

-- On a generalized eigenspace belonging to a different eigenvalue,
-- even an arbitrary power of the shifted operator has trivial kernel.
theorem wrong_generalized_eigenspace_kernel (T : Module.End K V) (a b : K)
    (hab : a≠b) (l k : ℕ) (x : V)
    (hx : ((T-a • (1 : Module.End K V))^l) x=0)
    (hy : ((T-b • (1 : Module.End K V))^k) x=0) : x=0 := by
  apply polynomial_injective_on_generalized_vectors T a ((X-C b)^k)
    (by simpa using pow_ne_zero k (sub_ne_zero.mpr hab)) l x hx
  rwa [aeval_linear_power]

end PrimaryInverse046

#print axioms polynomial_nilpotent_perturbation_inverse
#print axioms polynomial_restrict_intertwines
#print axioms polynomial_injective_on_generalized_vectors
#print axioms wrong_generalized_eigenspace_kernel


-- Replace the coprime-kernel step in the earlier proofs by the
-- geometric-series inverse on the generalized eigenspace.
section PrimaryGeometric047
variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V]

theorem primary_factor_kernel_stabilization_geometric (T : Module.End K V)
    {r : ℕ} (a : Fin r → K) (s : Fin r → ℕ) (ha : Function.Injective a)
    (hm : minpoly K T=∏ i,(X-C (a i))^(s i)) (i : Fin r) :
    LinearMap.ker ((T-a i • (1 : Module.End K V))^(s i)) =
      LinearMap.ker ((T-a i • (1 : Module.End K V))^(Module.finrank K V)) := by
  classical
  let p : K[X] := X-C (a i)
  let q : K[X] := ∏ j ∈ Finset.univ.erase i,(X-C (a j))^(s j)
  have hmul : p^(s i)*q=minpoly K T := by
    rw [hm]
    exact Finset.mul_prod_erase _ (fun j => (X-C (a j))^(s j)) (Finset.mem_univ i)
  have hqe : q.eval (a i)≠0 := by
    dsimp [q]
    rw [Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simpa using pow_ne_zero (s j) (sub_ne_zero.mpr (ha.ne hji.symm))
  have hz : aeval T (p^(s i)*q)=0 := by
    rw [hmul,minpoly.aeval]
  have hk (k : ℕ) (x : V) (hx : aeval T (p^k) x=0) :
      aeval T (p^(s i)) x=0 := by
    let w := aeval T (p^(s i)) x
    have h1 : aeval T q w=0 := by
      change (aeval T q*aeval T (p^(s i))) x=0
      rw [← map_mul,mul_comm q (p^(s i)),hz,LinearMap.zero_apply]
    have h2 : aeval T (p^k) w=0 := by
      change (aeval T (p^k)*aeval T (p^(s i))) x=0
      rw [polynomial_evaluation_commutes T (p^k) (p^(s i))]
      change aeval T (p^(s i)) (aeval T (p^k) x)=0
      rw [hx,map_zero]
    have hw : ((T-a i • (1 : Module.End K V))^k) w=0 := by
      rw [← aeval_linear_power]
      exact h2
    exact polynomial_injective_on_generalized_vectors T (a i) q hqe k w hw h1
  apply le_antisymm
  · rw [← generalized_eigenspace_kernel]
    rw [← Module.End.genEigenspace_nat]
    exact T.genEigenspace_le_maximal (a i) (s i)
  · intro x hx
    have h0 : aeval T (p^(Module.finrank K V)) x=0 := by
      change aeval T ((X-C (a i))^(Module.finrank K V)) x=0
      rw [aeval_linear_power]
      exact hx
    have h1 := hk (Module.finrank K V) x h0
    change aeval T ((X-C (a i))^(s i)) x=0 at h1
    rw [aeval_linear_power] at h1
    exact h1

theorem jordan_minpoly_multiplicity_geometric (T : Module.End K V)
    (J : Pending.JordanData T) (a : K) :
    Polynomial.rootMultiplicity a (minpoly K T) =
      Finset.univ.sup (fun i : Fin J.r => if J.a i=a then J.s i else 0) := by
  classical
  let m := minpoly K T
  let k := Polynomial.rootMultiplicity a m
  let M := Finset.univ.sup (fun i : Fin J.r => if J.a i=a then J.s i else 0)
  let p : K[X] := X-C a
  have hm0 : m≠0 := (minpoly_monic T).ne_zero
  obtain ⟨q,hq,hn⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd m hm0 a
  change m=p^k*q at hq
  change ¬ p ∣ q at hn
  have hq0 : q≠0 := by
    intro h
    apply hm0
    rw [hq,h,mul_zero]
  have hqe : q.eval a≠0 := fun h => hn (Polynomial.dvd_iff_isRoot.mpr h)
  have hc : IsCoprime p q := coprime_linear_factor_of_eval_ne_zero a q hqe
  have ha : aeval T (p^k*q)=0 := by
    rw [← hq]
    exact minpoly.aeval K T
  -- All generalized vectors for a are already killed by the k-th power.
  have hkill (l : ℕ) (x : V) (hx : aeval T (p^l) x=0) :
      aeval T (p^k) x=0 := by
    let w := aeval T (p^k) x
    have hwq : aeval T q w=0 := by
      change (aeval T q * aeval T (p^k)) x=0
      rw [← map_mul,mul_comm q (p^k),ha,LinearMap.zero_apply]
    have hwp : aeval T (p^l) w=0 := by
      change (aeval T (p^l)*aeval T (p^k)) x=0
      rw [polynomial_evaluation_commutes T (p^l) (p^k)]
      change aeval T (p^k) (aeval T (p^l) x)=0
      rw [hx,map_zero]
    have hw : ((T-a • (1 : Module.End K V))^l) w=0 := by
      rw [← aeval_linear_power]
      exact hwp
    exact polynomial_injective_on_generalized_vectors T a q hqe l w hw hwq
  have hMk : M ≤ k := by
    apply Finset.sup_le
    intro i _
    by_cases hi : J.a i=a
    · rw [if_pos hi]
      apply (jordan_shift_block_exponent T J i k).mp
      intro j
      have h0 : aeval T (p^(J.s i)) (J.b ⟨i,j⟩)=0 := by
        change aeval T ((X-C a)^(J.s i)) (J.b ⟨i,j⟩)=0
        rw [aeval_linear_power,← hi]
        exact (jordan_shift_power_kills_iff T J i j (J.s i)).mpr j.isLt
      have hz := hkill (J.s i) (J.b ⟨i,j⟩) h0
      change aeval T ((X-C a)^k) (J.b ⟨i,j⟩)=0 at hz
      rw [aeval_linear_power,← hi] at hz
      exact hz
    · simp [hi]
  have hM (i : Fin J.r) (hi : J.a i=a) : J.s i ≤ M := by
    have h := Finset.le_sup (f := fun i : Fin J.r => if J.a i=a then J.s i else 0)
      (Finset.mem_univ i)
    simpa [M,hi] using h
  have he : LinearMap.ker (aeval T (p^M))=LinearMap.ker (aeval T (p^k)) := by
    change LinearMap.ker (aeval T ((X-C a)^M))=
      LinearMap.ker (aeval T ((X-C a)^k))
    rw [aeval_linear_power,aeval_linear_power]
    exact jordan_kernel_stable_at_max_length T J a M k hM
      (fun i hi => (hM i hi).trans hMk) hMk
  have hsmall : aeval T (p^M*q)=0 := by
    have hh : LinearMap.ker (aeval T (p^M*q))=⊤ := by
      rw [coprime_kernel_sup T _ _ hc.pow_left,he,
        ← coprime_kernel_sup T _ _ hc.pow_left,ha,LinearMap.ker_zero]
    exact LinearMap.ker_eq_top.mp hh
  have hdvd : m ∣ p^M*q := (minpoly_divisibility T _).mp hsmall
  have hrootq : q.rootMultiplicity a=0 :=
    Polynomial.rootMultiplicity_eq_zero (fun h => hqe h)
  have hnonzero : p^M*q≠0 := mul_ne_zero
    (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a)) hq0
  have hle := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hnonzero hdvd a
  change k ≤ Polynomial.rootMultiplicity a (p^M*q) at hle
  rw [mul_comm,show p=X-C a from rfl,
    Polynomial.rootMultiplicity_mul_X_sub_C_pow hq0,hrootq,zero_add] at hle
  exact le_antisymm hle hMk

theorem jordan_polynomial_geometric (T : Module.End K V) :
    Pending.JordanPolynomialGoal T := by
  intro J a
  exact ⟨jordan_charpoly_multiplicity T J a,jordan_minpoly_multiplicity_geometric T J a⟩

end PrimaryGeometric047

#print axioms primary_factor_kernel_stabilization_geometric
#print axioms jordan_minpoly_multiplicity_geometric
#print axioms jordan_polynomial_geometric


-- Lecture 13: a real symmetric matrix acquires a complex eigenvector;
-- the eigenvalue is real and either its real or imaginary part is nonzero.
theorem real_symmetric_has_eigenvalue_by_complexification {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Nontrivial H] (T : H →ₗ[ℝ] H) (h : T.IsSymmetric) :
    ∃ a : ℝ,Module.End.HasEigenvalue T a := by
  classical
  let n := Fin (Module.finrank ℝ H)
  let b := stdOrthonormalBasis ℝ H
  let A : Matrix n n ℝ := LinearMap.toMatrix b.toBasis b.toBasis T
  have ha : T=T.adjoint := (adjoint_unique T T).mpr h
  have hA : A.conjTranspose=A := by
    rw [← adjoint_matrix b b T,← ha]
  let M : Matrix n n ℂ := A.map (fun r : ℝ => (r : ℂ))
  have hM : M.IsHermitian := by
    change M.conjTranspose=M
    ext i j
    have hh := congrArg (fun C : Matrix n n ℝ => C i j) hA
    simpa [M,Matrix.conjTranspose_apply,Matrix.map_apply] using
      congrArg (fun r : ℝ => (r : ℂ)) hh
  let E := EuclideanSpace ℂ n
  let c := EuclideanSpace.basisFun n ℂ
  let R : E →ₗ[ℂ] E := M.toLin c.toBasis c.toBasis
  have hR : R.IsSymmetric := (Matrix.isSymmetric_toLin_iff c).mpr hM
  have hd : 0 < Module.finrank ℝ H := Module.finrank_pos
  letI : Nonempty n := ⟨⟨0,hd⟩⟩
  letI : Nontrivial E := by
    change Nontrivial (EuclideanSpace ℂ n)
    infer_instance
  obtain ⟨μ,hμ⟩ := eigenvalue_exists_complex R
  obtain ⟨v,hv,hv0⟩ := hμ.exists_hasEigenvector
  have hμreal : (μ.re : ℂ)=μ :=
    (RCLike.conj_eq_iff_re.mp (hR.conj_eigenvalue_eq_self hμ))
  let z : n → ℂ := fun i => c.toBasis.repr v i
  have hz0 : z≠0 := by
    intro he
    apply hv0
    apply c.toBasis.repr.injective
    ext i
    exact congrFun he i
  have hz : M.mulVec z=μ • z := by
    have he := LinearMap.toMatrix_mulVec_repr c.toBasis c.toBasis R v
    rw [LinearMap.toMatrix_toLin] at he
    rw [Module.End.mem_eigenspace_iff.mp hv,map_smul] at he
    ext i
    exact congrFun he i
  let x : n → ℝ := fun i => (z i).re
  let y : n → ℝ := fun i => (z i).im
  have hx : A.mulVec x=μ.re • x := by
    ext i
    have he := congrArg Complex.reLm (congrFun hz i)
    rw [← hμreal] at he
    simpa [M,x,Matrix.mulVec,dotProduct,map_sum,Complex.mul_re,Pi.smul_apply,
      smul_eq_mul] using he
  have hy : A.mulVec y=μ.re • y := by
    ext i
    have he := congrArg Complex.imLm (congrFun hz i)
    rw [← hμreal] at he
    simpa [M,y,Matrix.mulVec,dotProduct,map_sum,Complex.mul_im,Pi.smul_apply,
      smul_eq_mul] using he
  have hxy : x≠0 ∨ y≠0 := by
    by_contra! he
    apply hz0
    funext i
    apply Complex.ext
    · exact congrFun he.1 i
    · exact congrFun he.2 i
  obtain ⟨w,hw,hwa⟩ : ∃ w : n → ℝ,w≠0 ∧ A.mulVec w=μ.re • w := by
    rcases hxy with h0|h0
    · exact ⟨x,h0,hx⟩
    · exact ⟨y,h0,hy⟩
  let e := b.toBasis.equivFun
  let u := e.symm w
  have hu : u≠0 := by
    intro he
    apply hw
    rw [← e.apply_symm_apply w,show e.symm w=0 from he,map_zero]
  have hTu : T u=μ.re • u := by
    apply e.injective
    have he := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis T u
    change A.mulVec (e u)=e (T u) at he
    rw [show e u=w from e.apply_symm_apply w,hwa] at he
    rw [map_smul,show e u=w from e.apply_symm_apply w]
    exact he.symm
  exact ⟨μ.re,Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hTu,hu⟩⟩

theorem real_selfadjoint_spectral_complexification_induction {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (T : H →ₗ[ℝ] H) : Pending.RealSpectralConverseGoal T := by
  constructor
  · intro h
    have hn := symmetric_is_normal T h
    have hs : (⨆ a : ℝ,Module.End.eigenspace T a)=⊤ :=
      normal_span_by_dimension_induction true
        (fun W _ _ _ _ R _ hR =>
          real_symmetric_has_eigenvalue_by_complexification R (hR rfl))
        (Module.finrank ℝ H) H T rfl hn (fun _ => h)
    obtain ⟨b,d,hd⟩ := normal_spanning_eigenspaces_basis T hn hs
    exact ⟨b,d,by simpa using hd⟩
  · exact (selfadjoint_spectral_equivalence T).mpr

#print axioms real_symmetric_has_eigenvalue_by_complexification
#print axioms real_selfadjoint_spectral_complexification_induction


-- Final statement-level bridges: identify the dual basis itself with
-- the delta functionals; make the unit-sphere definition of the
-- operator norm explicit (including the zero-dimensional domain).
section FinalStatements049
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem dual_basis_delta_full {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K V) :
    ∃ d : Basis ι K (Module.Dual K V),
      (∀ i j, d i (b j)=if i=j then 1 else 0) ∧
      (∀ i (f : Module.Dual K V),
        (∀ j, f (b j)=if i=j then 1 else 0) → f=d i) := by
  classical
  refine ⟨b.dualBasis,?_,?_⟩
  · intro i j
    simpa [eq_comm] using b.dualBasis_apply_self i j
  · intro i f hf
    apply b.ext
    intro j
    rw [hf,b.dualBasis_apply_self]
    simp [eq_comm]

end FinalStatements049

section NormStatement049
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem operator_norm_attained_on_unit_sphere (T : E →ₗ[𝕜] F) [Nontrivial E] :
    IsGreatest {r : ℝ | ∃ x : E, ‖x‖=1 ∧ r=‖T x‖}
      ‖T.toContinuousLinearMap‖ := by
  have hbound (x : E) (hx : ‖x‖=1) : ‖T x‖≤‖T.toContinuousLinearMap‖ := by
    have he := T.toContinuousLinearMap.le_opNorm x
    simpa [hx] using he
  refine ⟨?_,?_⟩
  · obtain ⟨v,hv⟩ := svd_right_basis T
    let i : Fin (Module.finrank 𝕜 E) := ⟨0,Module.finrank_pos⟩
    refine ⟨v i,v.orthonormal.norm_eq_one i,?_⟩
    by_cases hT : T=0
    · subst T
      simp
    · rw [operator_norm_max_singular T hT]
      simpa only [i] using (singular_basis_vector_norm T v hv i).symm
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := hr
    exact hbound x hx

theorem operator_norm_zero_dimensional_domain (T : E →ₗ[𝕜] F)
    (h : Module.finrank 𝕜 E=0) : ‖T.toContinuousLinearMap‖=0 := by
  letI : Subsingleton E := Module.finrank_zero_iff.mp h
  have he : T=0 := by
    ext x
    have hx : x=0 := Subsingleton.elim _ _
    simp [hx]
  simp [he]

end NormStatement049

#print axioms dual_basis_delta_full
#print axioms operator_norm_attained_on_unit_sphere
#print axioms operator_norm_zero_dimensional_domain

#eval IO.println "END LIN2-057"
end Tokuron.LIN2
