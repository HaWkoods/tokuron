import Mathlib

open Module Polynomial
open scoped BigOperators InnerProductSpace

namespace Tokuron.LIN2

-- LIN2-020. Expanded statements and explicit open proof targets based on lectures/LIN2/main.tex.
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

def jordanKernelIndex {r : ℕ} (s : Fin r → ℕ) (k : ℕ) :=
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
  have hli := J.b.linearIndependent.comp _ (jordan_kernel_embedding_injective J.s k)
  rw [finrank_span_eq_card hli]
  change Fintype.card (Σ i : Fin J.r, Fin (min k (J.s i))) = _
  simp [Fintype.card_sigma]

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

#eval IO.println "END LIN2-020"
end Tokuron.LIN2
