import Mathlib

set_option autoImplicit false
namespace Tokuron.LIN1

-- LIN1-023: expanded verification candidates.
section Field
variable {K : Type*} [Field K]

theorem scalar_laws (a b : K) :
    0*a=0 ∧ (-a)*b= -(a*b) ∧ (a*b=0 → a=0 ∨ b=0) := by
  exact ⟨zero_mul _, neg_mul _ _, mul_eq_zero.mp⟩

theorem matrix_assoc {m n p q : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix n p K) (C : Matrix p q K) :
    (A*B)*C=A*(B*C) := by
  exact Matrix.mul_assoc A B C

theorem matrix_distrib {m n p : Type*} [Fintype n]
    (A : Matrix m n K) (B C : Matrix n p K) :
    A*(B+C)=A*B+A*C := by
  exact Matrix.mul_add A B C

theorem transpose_product {m n p : Type*} [Fintype n]
    (A : Matrix m n K) (B : Matrix n p K) :
    (A*B).transpose=B.transpose*A.transpose := by
  exact Matrix.transpose_mul A B

theorem inverse_unique {n : Type*} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n K) (hB : B*A=1) (hC : A*C=1) : B=C := by
  calc
    B = B*1 := (mul_one B).symm
    _ = B*(A*C) := by rw [hC]
    _ = (B*A)*C := (mul_assoc B A C).symm
    _ = C := by rw [hB,one_mul]

end Field

section Linear
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem zero_smul_vector (v : V) : (0:K) • v = 0 := zero_smul K v

theorem kernel_injective (T : V →ₗ[K] W) :
    Function.Injective T ↔ LinearMap.ker T = ⊥ := by
  exact LinearMap.ker_eq_bot.symm

theorem affine_solution (T : V →ₗ[K] W) (x x₀ : V) (b : W)
    (h : T x₀=b) : T x=b ↔ T (x-x₀)=0 := by
  rw [map_sub,h,sub_eq_zero]

theorem direct_decomposition_unique (U S : Submodule K V)
    (h : Disjoint U S) (u u' s s' : V)
    (hu : u ∈ U) (hu' : u' ∈ U) (hs : s ∈ S) (hs' : s' ∈ S)
    (he : u+s=u'+s') : u=u' ∧ s=s' := by
  have he' : u-u'=s'-s := by
    have hh := congrArg (fun z : V => z - u' - s) he
    simpa only [add_sub_assoc] using (show u-u'=s'-s by
      calc
        u-u' = (u+s)-(u'+s) := by abel
        _ = (u'+s')-(u'+s) := by rw [he]
        _ = s'-s := by abel)
  have hz : u-u' ∈ U ⊓ S := ⟨U.sub_mem hu hu', he'.symm ▸ S.sub_mem hs' hs⟩
  rw [h.eq_bot] at hz
  have hzero : u-u'=0 := by simpa using hz
  have huu := sub_eq_zero.mp hzero
  exact ⟨huu, add_left_cancel (show u'+s=u'+s' by simpa only [huu] using he)⟩

theorem rank_nullity [FiniteDimensional K V] (T : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range T) + Module.finrank K (LinearMap.ker T)
      = Module.finrank K V := by
  exact LinearMap.finrank_range_add_finrank_ker T

end Linear

section Determinant
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

theorem determinant_product (A B : Matrix n n K) :
    (A*B).det=A.det*B.det := Matrix.det_mul A B

theorem determinant_transpose (A : Matrix n n K) :
    A.transpose.det=A.det := Matrix.det_transpose A

end Determinant

section MoreLinear
variable {K V W X : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X]

theorem span_minimal (s : Set V) (U : Submodule K V) :
    Submodule.span K s ≤ U ↔ s ⊆ U := Submodule.span_le

theorem span_contains (s : Set V) : s ⊆ Submodule.span K s :=
  Submodule.subset_span

theorem independent_coordinates {n : Type*} (v : n → V)
    (h : LinearIndependent K v) (i : n) : v i ≠ 0 := by
  exact h.ne_zero i

theorem linear_composition (S : W →ₗ[K] X) (T : V →ₗ[K] W)
    (a : K) (u v : V) :
    S (T (a • u + v)) = a • S (T u) + S (T v) := by
  simp

theorem map_surjective (T : V →ₗ[K] W) :
    Function.Surjective T ↔ LinearMap.range T = ⊤ := by
  exact LinearMap.range_eq_top.symm

theorem basis_coordinates {ι : Type*} (b : Module.Basis ι K V)
    (v : V) : b.repr.symm (b.repr v) = v := by simp

theorem finite_basis_card {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K V) :
    Module.finrank K V = Fintype.card ι := by
  exact Module.finrank_eq_card_basis b

theorem sum_intersection_dimension [FiniteDimensional K V] (U S : Submodule K V) :
    Module.finrank K (U ⊔ S : Submodule K V) +
      Module.finrank K (U ⊓ S : Submodule K V) =
    Module.finrank K U + Module.finrank K S := by
  exact Submodule.finrank_sup_add_finrank_inf_eq U S

theorem basis_map_unique {ι : Type*} (b : Module.Basis ι K V)
    (S T : V →ₗ[K] W) (h : ∀ i, S (b i) = T (b i)) : S = T := by
  exact b.ext h

end MoreLinear

section MoreMatrix
variable {K : Type*} [Field K]
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem determinant_identity : (1 : Matrix n n K).det = 1 := Matrix.det_one

theorem determinant_inverse_nonzero (A B : Matrix n n K)
    (h : A * B = 1) : A.det ≠ 0 := by
  have he : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  intro hz
  rw [hz, zero_mul] at he
  exact zero_ne_one he

theorem right_inverse_is_left_inverse (A B : Matrix n n K)
    (h : A * B = 1) : B * A = 1 := by
  exact mul_eq_one_comm.mp h

end MoreMatrix

section Inner
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_cauchy_schwarz (x y : V) :
    ‖@inner ℝ V _ x y‖ ≤ ‖x‖ * ‖y‖ := by
  exact norm_inner_le_norm x y

omit [InnerProductSpace ℝ V] in
theorem norm_triangle (x y : V) : ‖x+y‖ ≤ ‖x‖+‖y‖ := norm_add_le x y

omit [InnerProductSpace ℝ V] in
theorem norm_reverse_triangle (x y : V) :
    |‖x‖-‖y‖| ≤ ‖x-y‖ := by
  exact abs_norm_sub_norm_le x y

end Inner


section BasisAndDimension
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem independent_subfamily {ι κ : Type*} {v : ι → V}
    (h : LinearIndependent K v) (f : κ → ι) (hf : Function.Injective f) :
    LinearIndependent K (v ∘ f) := h.comp f hf

theorem subspace_dimension_bound [FiniteDimensional K V] (U : Submodule K V) :
    Module.finrank K U ≤ Module.finrank K V := by
  exact Submodule.finrank_le U

theorem injective_dimension_bound [FiniteDimensional K V] [FiniteDimensional K W]
    (T : V →ₗ[K] W) (h : Function.Injective T) :
    Module.finrank K V ≤ Module.finrank K W := by
  exact LinearMap.finrank_le_finrank_of_injective h

theorem equal_dimension_injective_surjective
    [FiniteDimensional K V] [FiniteDimensional K W]
    (T : V →ₗ[K] W) (h : Module.finrank K V = Module.finrank K W) :
    Function.Injective T ↔ Function.Surjective T := by
  exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank h

theorem basis_map_exists {ι : Type*} (b : Module.Basis ι K V) (w : ι → W) :
    ∃ T : V →ₗ[K] W, ∀ i, T (b i) = w i := by
  exact ⟨b.constr K w, fun i => b.constr_basis K w i⟩

theorem linear_map_space_dimension [FiniteDimensional K V] [FiniteDimensional K W] :
    Module.finrank K (V →ₗ[K] W) = Module.finrank K V * Module.finrank K W := by
  exact Module.finrank_linearMap K K V W

end BasisAndDimension

section MoreDet
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

theorem det_zero_of_repeated_rows (A : Matrix n n K) (i j : n)
    (hij : i ≠ j) (h : A i = A j) : A.det = 0 := by
  exact Matrix.det_zero_of_row_eq hij h

theorem adjugate_product (A : Matrix n n K) :
    A * A.adjugate = A.det • (1 : Matrix n n K) := by
  exact Matrix.mul_adjugate A

theorem adjugate_product_other (A : Matrix n n K) :
    A.adjugate * A = A.det • (1 : Matrix n n K) := by
  exact Matrix.adjugate_mul A

theorem det_diagonal (d : n → K) :
    (Matrix.diagonal d).det = ∏ i, d i := by
  exact Matrix.det_diagonal

theorem nonzero_det_iff_unit (A : Matrix n n K) :
    A.det ≠ 0 ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

end MoreDet

section Orthogonality
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem pythagorean (x y : V) (h : @inner ℝ V _ x y = 0) :
    ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_add_sq_real, h]
  ring

theorem nearest_orthogonal_point (x p u : V)
    (h : @inner ℝ V _ (x-p) (p-u) = 0) :
    ‖x-p‖ ≤ ‖x-u‖ := by
  have he : x-p+(p-u)=x-u := by abel
  have hh := pythagorean (x-p) (p-u) h
  rw [he] at hh
  nlinarith [norm_nonneg (x-p), norm_nonneg (x-u), sq_nonneg ‖p-u‖]

end Orthogonality


section BasisExtension
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem independent_card_bound {ι : Type*} [Fintype ι]
    [FiniteDimensional K V] {v : ι → V} (h : LinearIndependent K v) :
    Fintype.card ι ≤ Module.finrank K V := by
  exact LinearIndependent.fintype_card_le_finrank h

theorem independent_full_span {ι : Type*} [Fintype ι]
    [FiniteDimensional K V] {v : ι → V} (h : LinearIndependent K v)
    (hc : Fintype.card ι = Module.finrank K V) :
    Submodule.span K (Set.range v) = ⊤ := by
  exact LinearIndependent.span_eq_top_of_card_eq_finrank' h hc

theorem finite_basis_exists [FiniteDimensional K V] :
    ∃ _b : Module.Basis (Fin (Module.finrank K V)) K V, True := by
  exact ⟨Module.finBasis K V, trivial⟩

theorem subspace_complement [FiniteDimensional K V] (U : Submodule K V) :
    ∃ W : Submodule K V, IsCompl U W := by
  exact Submodule.exists_isCompl U

theorem span_union_eq (s t : Set V) :
    Submodule.span K (s ∪ t) = Submodule.span K s ⊔ Submodule.span K t := by
  exact Submodule.span_union s t

theorem independent_span_dimension {ι : Type*} [Fintype ι]
    {v : ι → V} (h : LinearIndependent K v) :
    Module.finrank K (Submodule.span K (Set.range v)) = Fintype.card ι := by
  exact finrank_span_eq_card h

end BasisExtension

section ElementaryOperations
variable {K : Type*} [Field K]
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem row_operation_preserves_solutions (E A : Matrix n n K)
    (hE : IsUnit E) (x b : n → K) :
    (E * A).mulVec x = E.mulVec b ↔ A.mulVec x = b := by
  rw [← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have hd : IsUnit E.det := by
      rwa [← Matrix.isUnit_iff_isUnit_det]
    have hi : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E hd
    have hv (y : n → K) : E⁻¹.mulVec (E.mulVec y) = y := by
      rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
    have hh := congrArg (fun y => E⁻¹.mulVec y) h
    simpa only [hv] using hh
  · intro h
    rw [h]

theorem row_add_preserves_equations (a b c d k : K) :
    (a = b ∧ c = d) ↔ (a = b ∧ c + k*a = d + k*b) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    simp [h₁,h₂]
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁, add_right_cancel (by simpa only [h₁] using h₂)⟩

theorem row_scale_preserves_equation (a b k : K) (hk : k ≠ 0) :
    k*a = k*b ↔ a=b := by
  constructor
  · intro h
    exact mul_left_cancel₀ hk h
  · intro h
    rw [h]

end ElementaryOperations


section FurtherLinear
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem vector_zero_scalar (a : K) : a • (0 : V) = 0 := smul_zero a

theorem vector_neg_one (v : V) : (-1 : K) • v = -v := neg_one_smul K v

theorem vector_smul_zero_iff (a : K) (v : V) :
    a • v = 0 ↔ a = 0 ∨ v = 0 := by
  exact smul_eq_zero

theorem spanning_card_bound {ι : Type*} [Fintype ι] [FiniteDimensional K V]
    (w : ι → V) (hw : Submodule.span K (Set.range w) = ⊤) :
    Module.finrank K V ≤ Fintype.card ι := by
  exact finrank_le_of_span_eq_top hw

theorem exchange_card_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    [FiniteDimensional K V] (v : ι → V) (w : κ → V)
    (hv : LinearIndependent K v) (hw : Submodule.span K (Set.range w) = ⊤) :
    Fintype.card ι ≤ Fintype.card κ :=
  le_trans (independent_card_bound hv) (spanning_card_bound w hw)

theorem basis_card_equality {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Module.Basis ι K V) (c : Module.Basis κ K V) :
    Fintype.card ι = Fintype.card κ :=
  (finite_basis_card b).symm.trans (finite_basis_card c)

theorem subspace_equal_of_same_dim [FiniteDimensional K V] (U : Submodule K V)
    (h : Module.finrank K U = Module.finrank K V) : U = ⊤ := by
  exact Submodule.eq_top_of_finrank_eq h

theorem map_finite_sum {ι : Type*} (s : Finset ι) (v : ι → V)
    (T : V →ₗ[K] W) : T (∑ i ∈ s, v i) = ∑ i ∈ s, T (v i) := by
  simp

end FurtherLinear

section Rectangular
variable {K : Type*} [Field K]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

theorem rectangular_row_operation (E : Matrix m m K) (A : Matrix m n K)
    (hE : IsUnit E) (x : n → K) (b : m → K) :
    (E * A).mulVec x = E.mulVec b ↔ A.mulVec x = b := by
  rw [← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have hd : IsUnit E.det := by
      rwa [← Matrix.isUnit_iff_isUnit_det]
    have hi : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E hd
    have hv (y : m → K) : E⁻¹.mulVec (E.mulVec y) = y := by
      rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
    have hh := congrArg (fun y => E⁻¹.mulVec y) h
    simpa only [hv] using hh
  · intro h
    rw [h]

omit [Field K] in
theorem swap_equations (a b c d : K) :
    (a = b ∧ c = d) ↔ (c = d ∧ a = b) := and_comm

end Rectangular

section FurtherOrthogonality
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem nearest_orthogonal_unique (x p u : V)
    (h : @inner ℝ V _ (x-p) (p-u) = 0)
    (heq : ‖x-p‖ = ‖x-u‖) : u = p := by
  have he : x-p+(p-u)=x-u := by abel
  have hh := pythagorean (x-p) (p-u) h
  rw [he, ← heq] at hh
  have hz : ‖p-u‖ = 0 := by nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

theorem orthogonalization_step (x q : V) (hq : @inner ℝ V _ q q = 1) :
    @inner ℝ V _ (x - (@inner ℝ V _ x q) • q) q = 0 := by
  rw [inner_sub_left, real_inner_smul_left, hq, mul_one, sub_self]

end FurtherOrthogonality

section FurtherDeterminant
variable {K : Type*} [Field K]
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem det_inverse_formula (A B : Matrix n n K) (h : A*B=1) :
    B.det = A.det⁻¹ := by
  have hh : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have hn := determinant_inverse_nonzero A B h
  apply (mul_left_cancel₀ hn)
  rw [hh, mul_inv_cancel₀ hn]

theorem cramer_adjugate_solution (A : Matrix n n K) (x b : n → K)
    (h : A.mulVec x = b) :
    A.adjugate.mulVec b = A.det • x := by
  rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]

end FurtherDeterminant


section BasisExchange
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

-- Extension inside a prescribed generating set, including the zero space.
theorem basis_extension_inside_span (s t : Set V)
    (hs : LinearIndepOn K id s) (hst : s ⊆ t)
    (ht : Submodule.span K t = ⊤) :
    ∃ (u : Set V) (b : Module.Basis u K V),
      s ⊆ Set.range b ∧ Set.range b ⊆ t := by
  let ht' : (⊤ : Submodule K V) ≤ Submodule.span K t := ht.ge
  exact ⟨hs.extend hst, Module.Basis.extendLe hs hst ht',
    Module.Basis.subset_extendLe hs hst ht',
    Module.Basis.extendLe_subset hs hst ht'⟩

-- A basis containing the independent set and using only the original generators
-- for any new vectors.
theorem exchange_basis_from_generators (s t : Set V)
    (hs : LinearIndepOn K id s) (ht : Submodule.span K t = ⊤) :
    ∃ (u : Set V) (b : Module.Basis u K V),
      s ⊆ Set.range b ∧ Set.range b ⊆ s ∪ t := by
  apply basis_extension_inside_span s (s ∪ t) hs Set.subset_union_left
  rw [Submodule.span_union, ht, sup_top_eq]

end BasisExchange

section MoreRank
variable {K : Type*} [Field K]

theorem row_column_rank {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) : A.transpose.rank = A.rank := by
  exact Matrix.rank_transpose A

theorem nonzero_minor_rank_lower_bound {m n : Type*} [Fintype m] [Fintype n]
    {k : ℕ} (A : Matrix m n K) (r : Fin k → m) (c : Fin k → n)
    (h : (A.submatrix r c).det ≠ 0) : k ≤ A.rank := by
  have hu : IsUnit (A.submatrix r c) :=
    (nonzero_det_iff_unit (A.submatrix r c)).mp h
  have hr := Matrix.rank_of_isUnit (A.submatrix r c) hu
  have hb := Matrix.rank_submatrix_le A r c
  rw [hr, Fintype.card_fin] at hb
  exact hb

end MoreRank

section CofactorAndCramer
variable {K : Type*} [Field K]

theorem row_cofactor_expansion {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (i : Fin (n+1)) :
    A.det = ∑ j : Fin (n+1), (-1 : K) ^ (i.val + j.val) *
      A i j * (A.submatrix i.succAbove j.succAbove).det := by
  exact Matrix.det_succ_row A i

theorem column_cofactor_expansion {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (j : Fin (n+1)) :
    A.det = ∑ i : Fin (n+1), (-1 : K) ^ (i.val + j.val) *
      A i j * (A.submatrix i.succAbove j.succAbove).det := by
  exact Matrix.det_succ_column A j

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem det_column_add (A : Matrix n n K) (j : n) (u v : n → K) :
    (A.updateCol j (u+v)).det =
      (A.updateCol j u).det + (A.updateCol j v).det :=
  Matrix.det_updateCol_add A j u v

theorem det_column_scale (A : Matrix n n K) (j : n) (a : K) (u : n → K) :
    (A.updateCol j (a • u)).det = a * (A.updateCol j u).det :=
  Matrix.det_updateCol_smul A j a u

theorem det_repeated_columns (A : Matrix n n K) (i j : n)
    (hij : i ≠ j) (h : ∀ k, A k i = A k j) : A.det = 0 :=
  Matrix.det_zero_of_column_eq hij h

theorem cramer_column_formula (A : Matrix n n K) (x b : n → K)
    (hd : A.det ≠ 0) (h : A.mulVec x = b) (i : n) :
    x i = (A.updateCol i b).det / A.det := by
  have hh := cramer_adjugate_solution A x b h
  have hc : (A.updateCol i b).det = A.det * x i := by
    have hvec : A.cramer b = A.det • x := by
      rw [Matrix.cramer_eq_adjugate_mulVec, hh]
    have hi := congrFun hvec i
    simpa only [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] using hi
  rw [hc, mul_comm]
  exact (mul_div_cancel_right₀ (x i) hd).symm

end CofactorAndCramer

section GramSchmidt
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem gram_schmidt_orthogonal {n : ℕ} (v : Fin n → V) :
    Pairwise (fun i j => @inner ℝ V _
      (InnerProductSpace.gramSchmidt ℝ v i)
      (InnerProductSpace.gramSchmidt ℝ v j) = 0) := by
  exact InnerProductSpace.gramSchmidt_pairwise_orthogonal ℝ v

theorem gram_schmidt_nonzero {n : ℕ} (v : Fin n → V)
    (hv : LinearIndependent ℝ v) (i : Fin n) :
    InnerProductSpace.gramSchmidt ℝ v i ≠ 0 := by
  exact InnerProductSpace.gramSchmidt_ne_zero i hv

theorem gram_schmidt_prefix_span {n : ℕ} (v : Fin n → V) (i : Fin n) :
    Submodule.span ℝ (InnerProductSpace.gramSchmidt ℝ v '' Set.Iic i) =
      Submodule.span ℝ (v '' Set.Iic i) := by
  exact InnerProductSpace.span_gramSchmidt_Iic ℝ v i

end GramSchmidt


section DeterminantCharacterization
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem alternating_determinant_normalized (e : Module.Basis ι K V) :
    e.det e = 1 := e.det_self

theorem alternating_determinant_multiple (e : Module.Basis ι K V)
    (D : V [⋀^ι]→ₗ[K] K) : D = D e • e.det := by
  exact D.eq_smul_basis_det e

theorem alternating_determinant_unique (e : Module.Basis ι K V) :
    ∃! D : V [⋀^ι]→ₗ[K] K, D e = 1 := by
  refine ⟨e.det, e.det_self, ?_⟩
  intro D hD
  rw [D.eq_smul_basis_det e, hD, one_smul]

theorem determinant_basis_matrix (e : Module.Basis ι K V) (v : ι → V) :
    e.det v = (e.toMatrix v).det := e.det_apply v

end DeterminantCharacterization

section MatrixRepresentation
variable {K V W X : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X]
variable {ι κ idxX : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype idxX] [DecidableEq idxX]

omit [DecidableEq κ] in
theorem matrix_representation_coordinates
    (b : Module.Basis ι K V) (c : Module.Basis κ K W)
    (T : V →ₗ[K] W) (x : V) :
    (LinearMap.toMatrix b c T).mulVec (b.repr x) = c.repr (T x) := by
  exact LinearMap.toMatrix_mulVec_repr b c T x

omit [DecidableEq idxX] in
theorem matrix_representation_composition
    (b : Module.Basis ι K V) (c : Module.Basis κ K W)
    (d : Module.Basis idxX K X) (T : V →ₗ[K] W) (S : W →ₗ[K] X) :
    LinearMap.toMatrix b d (S.comp T) =
      LinearMap.toMatrix c d S * LinearMap.toMatrix b c T := by
  exact LinearMap.toMatrix_comp b c d S T

theorem change_basis_inverse
    (b b' : Module.Basis ι K V) :
    b.toMatrix b' * b'.toMatrix b = 1 := by
  exact Module.Basis.toMatrix_mul_toMatrix_flip b b'

omit [DecidableEq κ] in
theorem change_basis_representation
    (b b' : Module.Basis ι K V) (c c' : Module.Basis κ K W)
    (T : V →ₗ[K] W) :
    LinearMap.toMatrix b' c' T =
      c'.toMatrix c * LinearMap.toMatrix b c T * b.toMatrix b' := by
  symm
  rw [basis_toMatrix_mul_linearMap_toMatrix, linearMap_toMatrix_mul_basis_toMatrix]

end MatrixRepresentation

section TriangularAndRank
variable {K : Type*} [Field K]

theorem det_upper_triangular {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (h : A.IsUpperTriangular) : A.det = ∏ i, A i i := by
  exact Matrix.det_of_isUpperTriangular h

theorem det_lower_triangular {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (h : A.IsLowerTriangular) : A.det = ∏ i, A i i := by
  exact Matrix.det_of_isLowerTriangular A h

theorem rank_preserved_left {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n]
    (E : Matrix m m K) (A : Matrix m n K) (h : E.det ≠ 0) :
    (E * A).rank = A.rank := by
  exact Matrix.rank_mul_eq_right_of_det_ne_zero E A h

theorem rank_preserved_right {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) (E : Matrix n n K) (h : E.det ≠ 0) :
    (A * E).rank = A.rank := by
  exact Matrix.rank_mul_eq_left_of_det_ne_zero E A h

end TriangularAndRank

section NormalizedGramSchmidt
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem normalized_gram_schmidt {n : ℕ} (v : Fin n → V)
    (hv : LinearIndependent ℝ v) :
    Orthonormal ℝ (InnerProductSpace.gramSchmidtNormed ℝ v) := by
  exact InnerProductSpace.gramSchmidtNormed_orthonormal hv

theorem normalized_gram_schmidt_prefix {n : ℕ} (v : Fin n → V) (i : Fin n) :
    Submodule.span ℝ (InnerProductSpace.gramSchmidtNormed ℝ v '' Set.Iic i) =
      Submodule.span ℝ (v '' Set.Iic i) := by
  rw [InnerProductSpace.span_gramSchmidtNormed, gram_schmidt_prefix_span]

end NormalizedGramSchmidt


section ConsistencyAndRank
variable {K : Type*} [Field K]
variable {m n : Type*} [Fintype m] [Fintype n]

-- The column-span version of the augmented-rank criterion.
omit [Fintype m] in
theorem solution_iff_column_span (A : Matrix m n K) (b : m → K) :
    (∃ x : n → K, A.mulVec x = b) ↔
      b ∈ Submodule.span K (Set.range A.col) := by
  rw [← Matrix.range_mulVecLin]
  rfl

omit [Fintype m] in
theorem solution_iff_augmented_span (A : Matrix m n K) (b : m → K) :
    (∃ x : n → K, A.mulVec x = b) ↔
      Submodule.span K (insert b (Set.range A.col)) =
        Submodule.span K (Set.range A.col) := by
  rw [solution_iff_column_span]
  constructor
  · intro hb
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact hb
      · exact Submodule.subset_span hy
    · exact Submodule.span_mono (Set.subset_insert _ _)
  · intro h
    have hb : b ∈ Submodule.span K (insert b (Set.range A.col)) :=
      Submodule.subset_span (Set.mem_insert _ _)
    rwa [h] at hb

theorem solution_iff_augmented_rank (A : Matrix m n K) (b : m → K) :
    (∃ x : n → K, A.mulVec x = b) ↔
      Module.finrank K (Submodule.span K (insert b (Set.range A.col))) =
        Module.finrank K (Submodule.span K (Set.range A.col)) := by
  rw [solution_iff_augmented_span]
  constructor
  · intro h
    rw [h]
  · intro h
    exact (Submodule.eq_of_le_of_finrank_le
      (Submodule.span_mono (Set.subset_insert b (Set.range A.col))) h.le).symm

omit [Fintype m] in
theorem matrix_rank_nullity (A : Matrix m n K) :
    A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) =
      Fintype.card n := by
  rw [← Matrix.finrank_range_mulVecLin,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]

end ConsistencyAndRank

section VolumeScaling
variable {n : Type*} [Fintype n] [DecidableEq n]

-- Pushforward of Lebesgue measure; this is the invertible case.
theorem invertible_matrix_volume_pushforward (A : Matrix n n ℝ)
    (h : A.det ≠ 0) :
    MeasureTheory.Measure.map A.mulVecLin
      (MeasureTheory.volume : MeasureTheory.Measure (n → ℝ)) =
      ENNReal.ofReal (|A.det|⁻¹) •
        (MeasureTheory.volume : MeasureTheory.Measure (n → ℝ)) := by
  simpa only [abs_inv] using Real.map_matrix_volume_pi_eq_smul_volume_pi h

end VolumeScaling


section RemainingRank
variable {K : Type*} [Field K]
variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
theorem rank_upper_bound_nonzero_rows (A : Matrix m n K)
    (s : Finset m) (h : Function.support A.row ⊆ (s : Set m)) :
    A.rank ≤ s.card :=
  Matrix.rank_le_card_of_support_subset A s h

theorem rank_of_independent_rows (A : Matrix m n K)
    (h : LinearIndependent K A.row) :
    A.rank = Fintype.card m := h.rank_matrix

theorem row_rank_of_spanning_rows (A : Matrix m n K) :
    Module.finrank K (Submodule.span K (Set.range A.row)) = A.rank :=
  Matrix.finrank_span_range_row A

theorem square_rank_normal_form [DecidableEq m] (A : Matrix m m K) :
    ∃ (P Q : Matrix m m K)
      (e : m ≃ Fin A.rank ⊕ Fin (Fintype.card m - A.rank)),
      IsUnit P ∧ IsUnit Q ∧
      P * A * Q = (Matrix.fromBlocks 1 0 0 0).submatrix e e := by
  exact Matrix.exists_rank_normal_form A

end RemainingRank

section FullVolume
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem matrix_volume_image (A : Matrix n n ℝ) (s : Set (n → ℝ)) :
    MeasureTheory.volume (A.mulVecLin '' s) =
      ENNReal.ofReal |A.det| * MeasureTheory.volume s := by
  rw [MeasureTheory.Measure.addHaar_image_linearMap, Matrix.det_mulVecLin]

omit [DecidableEq n] in
theorem unit_cube_volume :
    MeasureTheory.volume (Set.pi Set.univ (fun _ : n => Set.Icc (0 : ℝ) 1)) = 1 := by
  rw [Set.pi_univ_Icc, Real.volume_Icc_pi]
  simp

theorem parallelepiped_volume (A : Matrix n n ℝ) :
    MeasureTheory.volume (A.mulVecLin '' Set.pi Set.univ (fun _ : n => Set.Icc (0 : ℝ) 1)) =
      ENNReal.ofReal |A.det| := by
  rw [matrix_volume_image, unit_cube_volume, mul_one]

theorem singular_parallelepiped_volume_zero (A : Matrix n n ℝ)
    (h : A.det = 0) :
    MeasureTheory.volume (A.mulVecLin '' Set.pi Set.univ (fun _ : n => Set.Icc (0 : ℝ) 1)) = 0 := by
  rw [parallelepiped_volume, h, abs_zero, ENNReal.ofReal_zero]

end FullVolume


section MaximalMinor
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

-- Extract an independent subfamily whose cardinality is the dimension of the span.
theorem independent_subfamily_of_span_dim {ι : Type*} [Fintype ι] (v : ι → V) :
    ∃ a : Fin (Module.finrank K (Submodule.span K (Set.range v))) → ι,
      Function.Injective a ∧ LinearIndependent K (v ∘ a) := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K v
  let : Fintype κ := Fintype.ofInjective a ha
  have hc : Module.finrank K (Submodule.span K (Set.range v)) = Fintype.card κ := by
    rw [← hsp]
    exact finrank_span_eq_card hli
  let e : Fin (Module.finrank K (Submodule.span K (Set.range v))) ≃ κ :=
    Fintype.equivOfCardEq (by simpa using hc)
  exact ⟨a ∘ e, ha.comp e.injective, hli.comp e e.injective⟩

end MaximalMinor

section MatrixMaximalMinor
variable {K : Type*} [Field K]
variable {m n : Type*} [Fintype m] [Fintype n]

theorem exists_nonzero_minor_of_rank (A : Matrix m n K) :
    ∃ (r : Fin A.rank → m) (c : Fin A.rank → n),
      Function.Injective r ∧ Function.Injective c ∧ (A.submatrix r c).det ≠ 0 := by
  classical
  have hr := independent_subfamily_of_span_dim (K := K) A.row
  rw [Matrix.finrank_span_range_row] at hr
  obtain ⟨r, hir, hrows⟩ := hr
  let B : Matrix (Fin A.rank) n K := A.submatrix r id
  have hb : LinearIndependent K B.row := by
    exact hrows
  have hbr : B.rank = A.rank := by
    simpa using hb.rank_matrix
  have hc := independent_subfamily_of_span_dim (K := K) B.col
  rw [Matrix.finrank_span_range_col, hbr] at hc
  obtain ⟨c, hic, hcols⟩ := hc
  have hC : LinearIndependent K (A.submatrix r c).col := by
    exact hcols
  refine ⟨r, c, hir, hic, ?_⟩
  rw [← Matrix.separatingRight_iff_det_ne_zero,
    Matrix.separatingRight_iff_mulVec_injective, Matrix.mulVec_injective_iff]
  exact hC

end MatrixMaximalMinor

section EchelonRank
variable {K : Type*} [Field K]

theorem echelon_pivot_count {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (p : Fin m → WithTop (Fin n)) (h : A.IsPivotedBy p) :
    A.rank = (Finset.univ.filter (fun i => p i ≠ ⊤)).card := by
  exact h.rank_eq

end EchelonRank


section ClosingAlgebra
variable {K : Type*} [Field K]

theorem matrix_remaining_distrib {m n p : Type*} [Fintype n]
    (A B : Matrix m n K) (C : Matrix n p K) :
    (A+B)*C = A*C+B*C := Matrix.add_mul A B C

theorem matrix_scalar_product {m n p : Type*} [Fintype n]
    (a : K) (A : Matrix m n K) (B : Matrix n p K) :
    (a • A)*B = a • (A*B) ∧ A*(a • B) = a • (A*B) :=
  ⟨Matrix.smul_mul a A B, Matrix.mul_smul A a B⟩

theorem matrix_identity_product {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) :
    (1 : Matrix m m K)*A = A ∧ A*(1 : Matrix n n K) = A :=
  ⟨Matrix.one_mul A, Matrix.mul_one A⟩

theorem transpose_add_involution {m n : Type*} (A B : Matrix m n K) :
    (A+B).transpose = A.transpose+B.transpose ∧ A.transpose.transpose=A := by
  exact ⟨Matrix.transpose_add A B, Matrix.transpose_transpose A⟩

theorem inverse_product {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n K) : (A*B)⁻¹ = B⁻¹*A⁻¹ :=
  Matrix.mul_inv_rev A B

theorem line_parameter_injective {V : Type*} [AddCommGroup V] [Module K V]
    (u v : V) (h : u ≠ v) : Function.Injective (fun t : K => u + t • (v-u)) := by
  intro a b hab
  have hab' : a • (v-u) = b • (v-u) := add_left_cancel hab
  have hz : (a-b) • (v-u) = 0 := by rw [sub_smul, hab', sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h.symm))

theorem matrix_representation_rank {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (b : Module.Basis ι K V) (c : Module.Basis κ K W)
    (T : V →ₗ[K] W) :
    (LinearMap.toMatrix b c T).rank = Module.finrank K (LinearMap.range T) := by
  rw [Matrix.rank_eq_finrank_range_toLin _ c b, Matrix.toLin_toMatrix]

theorem alternating_swap {V ι : Type*} [AddCommGroup V] [Module K V]
    [DecidableEq ι] (D : V [⋀^ι]→ₗ[K] K) (v : ι → V)
    (i j : ι) (h : i ≠ j) :
    D (v ∘ Equiv.swap i j) = -D v := D.map_swap v h

theorem determinant_leibniz {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) :
    A.det = ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ j, A (σ j) j :=
  Matrix.det_apply A

end ClosingAlgebra

section ClosingInner
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem cauchy_schwarz_equality (x y : V) :
    ‖@inner ℝ V _ x y‖ = ‖x‖ * ‖y‖ ↔
      x = 0 ∨ ∃ a : ℝ, y = a • x :=
  (norm_inner_eq_norm_tfae ℝ x y).out 1 3

theorem orthogonal_family_independent {ι : Type*} (q : ι → V)
    (hz : ∀ i, q i ≠ 0)
    (ho : Pairwise (fun i j => @inner ℝ V _ (q i) (q j) = 0)) :
    LinearIndependent ℝ q :=
  linearIndependent_of_ne_zero_of_inner_eq_zero hz ho

theorem orthonormal_coefficient {ι : Type*} [Fintype ι]
    (q : ι → V) (hq : Orthonormal ℝ q) (a : ι → ℝ) (i : ι) :
    @inner ℝ V _ (q i) (∑ j, a j • q j) = a i :=
  hq.inner_right_fintype a i

end ClosingInner


/-
The following RREF existence proof is adapted from atlas-lean:
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
Source: https://github.com/facebookresearch/atlas-lean/blob/10422dadb5a404492a4946bf74dd6b1afd051669/MathlibExt/LinearAlgebra/Matrix/ReducedRowEchelon.lean
Apache-2.0; see verification/licenses/atlas-lean-LICENSE.txt.
Changes: extract existence portion only; place in local namespace; use existing import Mathlib.
This is a coordinate-basis proof, not a formalization of the lecture's elimination algorithm.
-/
namespace RREFSource
variable {K : Type*} [Field K]
variable {m n : Type*} [Fintype m] [DecidableEq m] [LinearOrder m]
  [Fintype n] [LinearOrder n]

private noncomputable def rrefPivotColumns {V : Type*} [AddCommGroup V] [Module K V]
    (v : n → V) : Finset n := by
  classical
  exact Finset.univ.filter fun j ↦ v j ∉ Submodule.span K (v '' Set.Iio j)

private theorem mem_rrefPivotColumns_iff {V : Type*} [AddCommGroup V] [Module K V]
    (v : n → V) (j : n) :
    j ∈ rrefPivotColumns (K := K) v ↔ v j ∉ Submodule.span K (v '' Set.Iio j) := by
  classical
  simp [rrefPivotColumns]

private theorem rref_mem_span_pivotColumns_le {V : Type*} [AddCommGroup V] [Module K V]
    (v : n → V) (j : n) :
    v j ∈ Submodule.span K
      (v '' {k | k ∈ rrefPivotColumns (K := K) v ∧ k ≤ j}) := by
  classical
  refine wellFounded_lt.induction (C := fun j ↦
    v j ∈ Submodule.span K
      (v '' {k | k ∈ rrefPivotColumns (K := K) v ∧ k ≤ j})) j ?_
  intro j ih
  by_cases hj : j ∈ rrefPivotColumns (K := K) v
  · exact Submodule.subset_span ⟨j, ⟨hj, le_rfl⟩, rfl⟩
  · have hjspan : v j ∈ Submodule.span K (v '' Set.Iio j) := by
      simpa only [mem_rrefPivotColumns_iff, not_not] using hj
    refine (Submodule.span_le.2 ?_) hjspan
    rintro _ ⟨k, hk, rfl⟩
    refine Submodule.span_mono ?_ (ih k hk)
    rintro _ ⟨p, ⟨hp, hpj⟩, rfl⟩
    exact ⟨p, ⟨hp, hpj.trans hk.le⟩, rfl⟩

private theorem rrefPivotColumns_linearIndepOn {V : Type*} [AddCommGroup V] [Module K V]
    (v : n → V) : LinearIndepOn K v (rrefPivotColumns (K := K) v : Set n) := by
  classical
  let S := rrefPivotColumns (K := K) v
  have h : ∀ t : Finset n, t ⊆ S → LinearIndepOn K v (t : Set n) := by
    intro t
    refine Finset.induction_on_max t ?_ ?_
    · intro _
      simp
    · intro a s hmax ih hs
      have hsa : s ⊆ S := fun _ hx ↦ hs (Finset.mem_insert_of_mem hx)
      have ha : a ∈ S := hs (Finset.mem_insert_self a s)
      have hnot : v a ∉ Submodule.span K (v '' (s : Set n)) := by
        intro hva
        apply (mem_rrefPivotColumns_iff v a).mp ha
        refine Submodule.span_mono ?_ hva
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hmax x hx, rfl⟩
      simpa only [Finset.coe_insert] using (ih hsa).insert hnot
  exact h S fun _ ↦ id

private theorem rref_sumExtend_inl {V ι : Type*} [AddCommGroup V] [Module K V]
    {v : ι → V} (h : LinearIndependent K v) (i : ι) :
    Module.Basis.sumExtend h (Sum.inl i) = v i := by
  simp only [Module.Basis.sumExtend, Module.Basis.extend, Set.domRestrict_id, Equiv.trans_def,
    Module.Basis.coe_reindex, Module.Basis.coe_mk, Function.comp_apply]
  change ((Equiv.ofInjective v h.injective) i : V) = v i
  rfl

private theorem rrefPivotColumns_linearIndependent {V : Type*} [AddCommGroup V] [Module K V]
    (v : n → V) :
    LinearIndependent K (fun i : Fin (rrefPivotColumns (K := K) v).card ↦
      v ↑((rrefPivotColumns (K := K) v).orderIsoOfFin rfl i)) := by
  let S := rrefPivotColumns (K := K) v
  have hS : LinearIndependent K (fun j : S ↦ v j) :=
    (rrefPivotColumns_linearIndepOn v).linearIndependent_restrict
  have h := hS.comp (S.orderIsoOfFin rfl) (S.orderIsoOfFin rfl).injective
  change LinearIndependent K (fun i : Fin S.card ↦ v ↑(S.orderIsoOfFin rfl i)) at h
  simpa only [S] using h

omit [DecidableEq m] [LinearOrder m] in
private theorem rrefPivotColumns_card_le (v : n → (m → K)) :
    (rrefPivotColumns (K := K) v).card ≤ Fintype.card m := by
  have h := (rrefPivotColumns_linearIndependent (K := K) v).fintype_card_le_finrank
  simpa only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] using h

omit [DecidableEq m] in
private theorem rref_exists_aligned_basis (v : n → (m → K)) :
    ∃ (hcard : (rrefPivotColumns (K := K) v).card ≤ Fintype.card m)
      (b : Module.Basis m K (m → K)),
      ∀ i : Fin (rrefPivotColumns (K := K) v).card,
        b (Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard i)) =
          v ↑((rrefPivotColumns (K := K) v).orderIsoOfFin rfl i) := by
  classical
  let S := rrefPivotColumns (K := K) v
  let piv := fun i : Fin S.card ↦ v ↑(S.orderIsoOfFin rfl i)
  have hli : LinearIndependent K piv := by
    simpa only [S, piv] using rrefPivotColumns_linearIndependent (K := K) v
  have hcard : S.card ≤ Fintype.card m := by
    simpa only [S] using rrefPivotColumns_card_le (K := K) v
  let rows := fun i : Fin S.card ↦
    Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard i)
  let b₀ := Module.Basis.sumExtend hli
  let I := Fin S.card ⊕ Module.Basis.sumExtendIndex hli
  let _ : Finite I := Module.Finite.finite_basis b₀
  let _ : Fintype I := Fintype.ofFinite I
  have hcardI : Fintype.card m = Fintype.card I := by
    rw [← Module.finrank_fintype_fun_eq_card K, Module.finrank_eq_card_basis b₀]
  let e₀ : m ≃ I := Fintype.equivOfCardEq hcardI
  have hrows : Function.Injective rows :=
    (Fintype.orderIsoFinOfCardEq m rfl).injective.comp (Fin.castLE_injective hcard)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i ↦ e₀ (rows i)) (fun i : Fin S.card ↦ Sum.inl i)
    (e₀.injective.comp hrows) Sum.inl_injective
  let e : m ≃ I := e₀.trans σ
  let b : Module.Basis m K (m → K) := b₀.reindex e.symm
  refine ⟨hcard, b, ?_⟩
  intro i
  rw [Module.Basis.reindex_apply]
  change b₀ (e (rows i)) = piv i
  rw [show e (rows i) = Sum.inl i from hσ i]
  exact rref_sumExtend_inl hli i

omit [DecidableEq m] in
private theorem rref_rows_strictMono {r : ℕ} (hcard : r ≤ Fintype.card m) :
    StrictMono (fun i : Fin r ↦
      Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard i)) :=
  (Fintype.orderIsoFinOfCardEq m rfl).strictMono.comp (Fin.strictMono_castLE hcard)

omit [DecidableEq m] in
private theorem rref_exists_row_of_lt_active {r : ℕ} (hcard : r ≤ Fintype.card m)
    {x : m} {i : Fin r}
    (hxi : x < Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard i)) :
    ∃ k : Fin r,
      Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard k) = x ∧ k < i := by
  let e := Fintype.orderIsoFinOfCardEq m rfl
  have hq : e.symm x < Fin.castLE hcard i := by
    simpa only [e, OrderIso.symm_apply_apply] using (e.symm.lt_iff_lt.mpr hxi)
  have hqval : (e.symm x).val < i.val := hq
  let k : Fin r := ⟨(e.symm x).val, hqval.trans i.isLt⟩
  refine ⟨k, ?_, ?_⟩
  · have hk : Fin.castLE hcard k = e.symm x := Fin.ext rfl
    rw [hk, e.apply_symm_apply]
  · exact hqval

omit [DecidableEq m] in
private theorem rref_coord_pivot (v : n → (m → K))
    (hcard : (rrefPivotColumns (K := K) v).card ≤ Fintype.card m)
    (b : Module.Basis m K (m → K))
    (hb : ∀ i : Fin (rrefPivotColumns (K := K) v).card,
      b (Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard i)) =
        v ↑((rrefPivotColumns (K := K) v).orderIsoOfFin rfl i))
    (i k : Fin (rrefPivotColumns (K := K) v).card) :
    b.repr (v ↑((rrefPivotColumns (K := K) v).orderIsoOfFin rfl k))
        (Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard i)) =
      if i = k then 1 else 0 := by
  rw [← hb k, b.repr_self]
  simp [Finsupp.single_apply, (rref_rows_strictMono hcard).injective.eq_iff, eq_comm]

omit [DecidableEq m] in
private theorem rref_coord_eq_zero (v : n → (m → K))
    (hcard : (rrefPivotColumns (K := K) v).card ≤ Fintype.card m)
    (b : Module.Basis m K (m → K))
    (hb : ∀ i : Fin (rrefPivotColumns (K := K) v).card,
      b (Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard i)) =
        v ↑((rrefPivotColumns (K := K) v).orderIsoOfFin rfl i))
    (x : m) (j : n)
    (hx : ∀ i : Fin (rrefPivotColumns (K := K) v).card,
      (↑((rrefPivotColumns (K := K) v).orderIsoOfFin rfl i) : n) ≤ j →
        x ≠ Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard i)) :
    b.repr (v j) x = 0 := by
  let S := rrefPivotColumns (K := K) v
  rw [← b.coord_apply]
  apply LinearMap.mem_ker.mp
  refine (Submodule.span_le.2 ?_) (rref_mem_span_pivotColumns_le v j)
  rintro _ ⟨p, ⟨hp, hpj⟩, rfl⟩
  let i := (S.orderIsoOfFin rfl).symm ⟨p, hp⟩
  have hip : (↑(S.orderIsoOfFin rfl i) : n) = p := by
    simp [i]
  have hpi : (↑(S.orderIsoOfFin rfl i) : n) ≤ j := hip.trans_le hpj
  change b.coord x (v p) = 0
  rw [← hip, ← hb i, b.coord_apply, b.repr_self]
  simp [hx i hpi]

omit [DecidableEq m] in
private theorem rref_active_isLeadingEntry (v : n → (m → K))
    (hcard : (rrefPivotColumns (K := K) v).card ≤ Fintype.card m)
    (b : Module.Basis m K (m → K))
    (hb : ∀ i : Fin (rrefPivotColumns (K := K) v).card,
      b (Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard i)) =
        v ↑((rrefPivotColumns (K := K) v).orderIsoOfFin rfl i))
    (i : Fin (rrefPivotColumns (K := K) v).card) :
    Matrix.IsLeadingEntry (fun x j ↦ b.repr (v j) x)
      (Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard i))
      ↑((rrefPivotColumns (K := K) v).orderIsoOfFin rfl i) := by
  constructor
  · intro j hj
    apply rref_coord_eq_zero v hcard b hb
    intro k hkj heq
    have hik : i = k := (rref_rows_strictMono hcard).injective heq
    subst k
    exact (not_le_of_gt hj) hkj
  · change b.repr (v ↑((rrefPivotColumns (K := K) v).orderIsoOfFin rfl i))
        (Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard i)) ≠ 0
    rw [rref_coord_pivot v hcard b hb i i]
    simp

omit [DecidableEq m] in
private theorem rref_inactive_row_eq_zero (v : n → (m → K))
    (hcard : (rrefPivotColumns (K := K) v).card ≤ Fintype.card m)
    (b : Module.Basis m K (m → K))
    (hb : ∀ i : Fin (rrefPivotColumns (K := K) v).card,
      b (Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard i)) =
        v ↑((rrefPivotColumns (K := K) v).orderIsoOfFin rfl i))
    (x : m)
    (hx : ¬ ∃ i : Fin (rrefPivotColumns (K := K) v).card,
      Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard i) = x) :
    (fun j ↦ b.repr (v j) x) = 0 := by
  funext j
  apply rref_coord_eq_zero v hcard b hb
  intro i _ hxi
  exact hx ⟨i, hxi.symm⟩

omit [DecidableEq m] in
private theorem rref_coordinates_isReducedRowEchelon (v : n → (m → K))
    (hcard : (rrefPivotColumns (K := K) v).card ≤ Fintype.card m)
    (b : Module.Basis m K (m → K))
    (hb : ∀ i : Fin (rrefPivotColumns (K := K) v).card,
      b (Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard i)) =
        v ↑((rrefPivotColumns (K := K) v).orderIsoOfFin rfl i)) :
    Matrix.IsReducedRowEchelon (fun i j ↦ b.repr (v j) i : Matrix m n K) := by
  let S := rrefPivotColumns (K := K) v
  let rows := fun i : Fin S.card ↦
    Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard i)
  let piv := fun i : Fin S.card ↦ (↑(S.orderIsoOfFin rfl i) : n)
  let R := fun i j ↦ b.repr (v j) i
  have hlead : ∀ i : Fin S.card, Matrix.IsLeadingEntry R (rows i) (piv i) := by
    intro i
    simpa only [R, rows, piv, S] using rref_active_isLeadingEntry v hcard b hb i
  have hzero : ∀ x : m, (¬ ∃ i : Fin S.card, rows i = x) → R x = 0 := by
    intro x hx
    simpa only [R, rows, S] using rref_inactive_row_eq_zero v hcard b hb x hx
  have hpiv : StrictMono piv := by
    intro i k hik
    exact (S.orderIsoOfFin rfl).strictMono hik
  refine ⟨?_, ?_, ?_⟩
  · intro i₁ i₂ hi j hz
    by_cases hi₂ : ∃ k : Fin S.card, rows k = i₂
    · obtain ⟨k, rfl⟩ := hi₂
      by_cases hj : j < piv k
      · exact (hlead k).1 j hj
      · have hpj : piv k ≤ j := le_of_not_gt hj
        obtain ⟨l, hlrow, hlk⟩ := rref_exists_row_of_lt_active hcard hi
        have hlj : piv l < j := (hpiv hlk).trans_le hpj
        have hz' : R i₁ (piv l) = 0 := hz (piv l) hlj
        exfalso
        apply (hlead l).2
        have hlrow' : rows l = i₁ := by simpa only [rows, S] using hlrow
        rw [hlrow']
        exact hz'
    · exact congrFun (hzero i₂ hi₂) j
  · intro i c hc
    by_cases hi : ∃ k : Fin S.card, rows k = i
    · obtain ⟨k, rfl⟩ := hi
      have hc' : Matrix.IsLeadingEntry R (rows k) c := hc
      have hcpiv : c = piv k := hc'.unique (hlead k)
      rw [hcpiv]
      change b.repr (v ↑(S.orderIsoOfFin rfl k))
          (Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard k)) = 1
      rw [rref_coord_pivot v hcard b hb k k]
      simp
    · exact (hc.row_ne_zero (hzero i hi)).elim
  · intro i₁ i₂ c hi hc
    by_cases hi₂ : ∃ k : Fin S.card, rows k = i₂
    · obtain ⟨k, rfl⟩ := hi₂
      have hc' : Matrix.IsLeadingEntry R (rows k) c := hc
      have hcpiv : c = piv k := hc'.unique (hlead k)
      obtain ⟨l, hlrow, hlk⟩ := rref_exists_row_of_lt_active hcard hi
      have hlrow' : rows l = i₁ := by simpa only [rows, S] using hlrow
      rw [← hlrow', hcpiv]
      change b.repr (v ↑(S.orderIsoOfFin rfl k))
          (Fintype.orderIsoFinOfCardEq m rfl (Fin.castLE hcard l)) = 0
      rw [rref_coord_pivot v hcard b hb l k]
      simp [ne_of_lt hlk]
    · exact (hc.row_ne_zero (hzero i₂ hi₂)).elim

/--
**Existence of the reduced row echelon form.** Let $K$ be a field, let $m$ and $n$ be finite
linearly ordered sets, and let $A$ be an $m \times n$ matrix over $K$. Then there are an
$m \times n$ matrix $R$ over $K$ in reduced row echelon form and an invertible $m \times m$
matrix $P$ over $K$ with $R = PA$. In other words, $A$ is row-equivalent to a matrix in reduced
row echelon form.

Proves `Wanted` entry `exists_isReducedRowEchelon_rowEquivalent`.

Proof: Choose pivot columns greedily (columns outside the span of the earlier ones), extend them
to a basis of $K^m$ whose order matches the order of the rows, and take $R$ to be the coordinate
matrix of the columns of $A$ in that basis and $P$ the matrix of the coordinate map.

Sources: Mathlib `docs/undergrad.yaml`, Linear algebra / Matrices / row-reduced matrices;
G. Strang, Introduction to Linear Algebra, 6th ed., Wellesley-Cambridge Press (2023),
Section 2.2.
-/
theorem exists_isReducedRowEchelon_rowEquivalent
    (A : Matrix m n K) :
    ∃ (R : Matrix m n K) (P : Matrix m m K),
      R.IsReducedRowEchelon ∧ IsUnit P ∧ R = P * A := by
  classical
  let v := A.col
  obtain ⟨hcard, b, hb⟩ := rref_exists_aligned_basis (K := K) v
  let R : Matrix m n K := fun i j ↦ b.repr (v j) i
  let P : Matrix m m K := LinearMap.toMatrix' b.equivFun.toLinearMap
  have hR : R.IsReducedRowEchelon := by
    simpa only [R] using rref_coordinates_isReducedRowEchelon v hcard b hb
  have hP : IsUnit P := LinearMap.isUnit_toMatrix'_iff.mpr ⟨
    LinearMap.GeneralLinearGroup.ofLinearEquiv b.equivFun, rfl⟩
  have hPA : R = P * A := by
    ext i j
    change b.repr (A.col j) i =
      (LinearMap.toMatrix' b.equivFun.toLinearMap).mulVec (A.col j) i
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  exact ⟨R, P, hR, hP, hPA⟩


end RREFSource

section EchelonExistence
variable {K : Type*} [Field K]

theorem reduced_echelon_exists {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    ∃ P : Matrix (Fin m) (Fin m) K,
      IsUnit P ∧ (P * A).IsReducedRowEchelon := by
  obtain ⟨R, P, hR, hP, hRA⟩ := RREFSource.exists_isReducedRowEchelon_rowEquivalent A
  exact ⟨P, hP, hRA ▸ hR⟩

theorem echelon_exists {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    ∃ P : Matrix (Fin m) (Fin m) K,
      IsUnit P ∧ (P * A).IsRowEchelon := by
  obtain ⟨P, hP, hR⟩ := reduced_echelon_exists A
  exact ⟨P, hP, hR.isRowEchelon⟩

-- Every invertible matrix is a finite product of invertible diagonal matrices
-- and transvections. A diagonal factor represents finitely many row scalings.
theorem invertible_row_factorization {m : ℕ} (P : Matrix (Fin m) (Fin m) K)
    (hP : IsUnit P) :
    ∃ L : List (Matrix (Fin m) (Fin m) K),
      L.prod = P ∧ ∀ E ∈ L,
        (∃ d : Fin m → K, (∀ i, d i ≠ 0) ∧ E = Matrix.diagonal d) ∨
          (∃ t : Matrix.TransvectionStruct (Fin m) K, E = t.toMatrix) := by
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∃ L : List (Matrix (Fin m) (Fin m) K),
      L.prod = M ∧ ∀ E ∈ L,
        (∃ d : Fin m → K, (∀ i, d i ≠ 0) ∧ E = Matrix.diagonal d) ∨
          (∃ t : Matrix.TransvectionStruct (Fin m) K, E = t.toMatrix))
    P ((nonzero_det_iff_unit P).mpr hP)
  · intro d hd
    refine ⟨[Matrix.diagonal d], by simp, ?_⟩
    intro E hE
    have he : E = Matrix.diagonal d := by simpa using hE
    left
    refine ⟨d, ?_, he⟩
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hd
    exact fun i => hd i (Finset.mem_univ i)
  · intro t
    refine ⟨[t.toMatrix], by simp, ?_⟩
    intro E hE
    exact Or.inr ⟨t, by simpa using hE⟩
  · intro A B _ _ hA hB
    obtain ⟨LA, hLA, ha⟩ := hA
    obtain ⟨LB, hLB, hb⟩ := hB
    refine ⟨LA ++ LB, by rw [List.prod_append, hLA, hLB], ?_⟩
    intro E hE
    rcases List.mem_append.mp hE with hE | hE
    · exact ha E hE
    · exact hb E hE

end EchelonExistence


section AuditSubspace
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem subspace_criterion (S : Set V) :
    (∃ U : Submodule K V, (U : Set V) = S) ↔
      (0 : V) ∈ S ∧ ∀ (a b : K) (u v : V), u ∈ S → v ∈ S →
        a • u + b • v ∈ S := by
  constructor
  · rintro ⟨U, rfl⟩
    exact ⟨U.zero_mem, fun a b u v hu hv => U.add_mem (U.smul_mem a hu) (U.smul_mem b hv)⟩
  · rintro ⟨h0, h⟩
    let U : Submodule K V :=
      { carrier := S
        zero_mem' := h0
        add_mem' := fun {u v} hu hv => by simpa using h 1 1 u v hu hv
        smul_mem' := fun a u hu => by simpa using h a 0 u 0 hu h0 }
    exact ⟨U, rfl⟩

theorem independent_insert_criterion (s : Set V) (v : V)
    (hv : v ∉ s) (hs : LinearIndepOn K id s) :
    LinearIndepOn K id (insert v s) ↔ v ∉ Submodule.span K s := by
  rw [linearIndepOn_id_insert hv, and_iff_right hs]

theorem linear_map_zero_and_combination {ι : Type*} [Fintype ι]
    (T : V →ₗ[K] W) (a : ι → K) (v : ι → V) :
    T 0 = 0 ∧ T (∑ i, a i • v i) = ∑ i, a i • T (v i) := by
  exact ⟨map_zero T, by simp⟩

theorem inverse_map_linearity (T : V ≃ₗ[K] W)
    (a b : K) (u v : W) :
    T.symm (a • u + b • v) = a • T.symm u + b • T.symm v := by
  simp

theorem direct_decomposition_disjoint (U S : Submodule K V)
    (h : ∀ u u' s s' : V, u ∈ U → u' ∈ U → s ∈ S → s' ∈ S →
      u+s=u'+s' → u=u' ∧ s=s') : Disjoint U S := by
  rw [disjoint_iff]
  apply le_antisymm
  · intro x hx
    have hz := h x 0 (-x) 0 hx.1 U.zero_mem (S.neg_mem hx.2) S.zero_mem (by simp)
    simpa using hz.1
  · exact bot_le

end AuditSubspace

section AuditMatrix
variable {K : Type*} [Field K]
variable {m n : Type*} [Fintype m] [DecidableEq m]

theorem elementary_scale_representation (A : Matrix m n K)
    (i : m) (c : K) :
    Matrix.rowScale i c * A = A.updateRow i (c • A.row i) :=
  Matrix.rowScale_mul i c A

theorem elementary_add_representation (A : Matrix m n K)
    (i j : m) (c : K) :
    Matrix.transvection i j c * A = A.updateRow i (A.row i + c • A.row j) := by
  ext a b
  by_cases ha : a = i
  · subst a
    simp [Matrix.transvection_mul_apply_same, Matrix.updateRow_apply]
  · simp [Matrix.transvection_mul_apply_of_ne, Matrix.updateRow_apply, ha]

theorem elementary_scale_invertible (i : m) (c : K) (h : c ≠ 0) :
    IsUnit (Matrix.rowScale i c) := by
  rw [← nonzero_det_iff_unit, Matrix.rowScale, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  by_cases hj' : j = i
  · subst j
    simpa using h
  · simp [Pi.mulSingle, hj']

theorem invertible_iff_trivial_kernel (A : Matrix m m K) :
    IsUnit A ↔ ∀ x : m → K, A.mulVec x = 0 → x = 0 := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective A.mulVecLin ↔ _
  rw [LinearMap.ker_eq_bot.symm]
  exact LinearMap.ker_eq_bot'

theorem adjugate_inverse_explicit (A : Matrix m m K) :
    A⁻¹ = A.det⁻¹ • A.adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]

end AuditMatrix

section AuditCoordinates
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem basis_coordinate_unique {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K V) (v : V) :
    ∃! a : ι → K, (∑ i, a i • b i) = v := by
  classical
  refine ⟨b.equivFun v, ?_, ?_⟩
  · exact b.sum_repr v
  · intro a ha
    have he : b.equivFun.symm a = v := by
      rw [b.equivFun_symm_apply]
      exact ha
    exact b.equivFun.symm.injective (he.trans (b.equivFun.symm_apply_apply v).symm)

end AuditCoordinates

section AuditProjection
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem orthonormal_projection_residual {ι : Type*} [Fintype ι]
    (q : ι → V) (hq : Orthonormal ℝ q) (x : V) (i : ι) :
    @inner ℝ V _ (q i) (x - ∑ j, (@inner ℝ V _ (q j) x) • q j) = 0 := by
  rw [inner_sub_right, hq.inner_right_fintype]
  exact sub_self _

theorem orthonormal_projection_in_span {ι : Type*} [Fintype ι]
    (q : ι → V) (x : V) :
    (∑ j, (@inner ℝ V _ (q j) x) • q j) ∈ Submodule.span ℝ (Set.range q) := by
  exact Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

end AuditProjection


section AuditRemaining
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem coordinate_vector_laws {n : Type*} (a b : K) (u v : n → K) :
    a • (u+v) = a • u + a • v ∧ (a+b) • u = a • u + b • u ∧
      a • (b • u) = (a*b) • u ∧ (1 : K) • u = u := by
  exact ⟨smul_add a u v, add_smul a b u, smul_smul a b u, one_smul K u⟩

theorem dependence_from_span_of_others {ι : Type*} (v : ι → V) (i : ι)
    (h : v i ∈ Submodule.span K (v '' ({i}ᶜ : Set ι))) :
    ¬ LinearIndependent K v := by
  intro hv
  have hsub : LinearIndepOn K v ({i}ᶜ : Set ι) := by
    exact hv.comp Subtype.val Subtype.val_injective
  have hall : LinearIndepOn K v (insert i ({i}ᶜ : Set ι)) := by
    exact hv.comp Subtype.val Subtype.val_injective
  exact ((linearIndepOn_insert (by simp : i ∉ ({i}ᶜ : Set ι))).mp hall).2 h

theorem finite_dimensional_coordinate_equiv [FiniteDimensional K V] :
    Nonempty (V ≃ₗ[K] (Fin (Module.finrank K V) → K)) :=
  ⟨(Module.finBasis K V).equivFun⟩

end AuditRemaining

section AuditNormAndSign

-- Squared Euclidean matrix estimate, avoiding an implicit sup norm on functions.
theorem matrix_euclidean_bound_squared {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    (∑ i, (A.mulVec x i)^2) ≤ (∑ i, ∑ j, (A i j)^2) * (∑ j, (x j)^2) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  change (∑ j, A i j * x j)^2 ≤ (∑ j, (A i j)^2) * (∑ j, (x j)^2)
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x

theorem permutation_inverse_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    Equiv.Perm.sign σ.symm = Equiv.Perm.sign σ := Equiv.Perm.sign_symm σ

theorem permutation_swap_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (i j : ι) (h : i ≠ j) :
    Equiv.Perm.sign (σ * Equiv.swap i j) = -Equiv.Perm.sign σ := by
  rw [map_mul, Equiv.Perm.sign_swap h, mul_neg, mul_one]

theorem orthogonal_matrix_abs_det {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (h : Q.transpose * Q = 1) : |Q.det| = 1 := by
  have hh := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hh
  have ha : |Q.det| * |Q.det| = 1 := by
    rw [← abs_mul, hh, abs_one]
  nlinarith [abs_nonneg Q.det]

theorem geometric_volume_from_qr {n : ℕ} (A Q R : Matrix (Fin n) (Fin n) ℝ)
    (hA : A = Q * R) (hQ : Q.transpose * Q = 1)
    (hR : R.IsUpperTriangular) (hd : ∀ i, 0 ≤ R i i) :
    |A.det| = ∏ i, R i i := by
  rw [hA, Matrix.det_mul, abs_mul, orthogonal_matrix_abs_det Q hQ, one_mul,
    Matrix.det_of_isUpperTriangular hR, abs_of_nonneg]
  exact Finset.prod_nonneg (fun i _ => hd i)

end AuditNormAndSign

#print axioms scalar_laws
#print axioms matrix_assoc
#print axioms matrix_distrib
#print axioms transpose_product
#print axioms inverse_unique
#print axioms zero_smul_vector
#print axioms kernel_injective
#print axioms affine_solution
#print axioms direct_decomposition_unique
#print axioms rank_nullity
#print axioms determinant_product
#print axioms determinant_transpose
#print axioms span_minimal
#print axioms span_contains
#print axioms independent_coordinates
#print axioms linear_composition
#print axioms map_surjective
#print axioms basis_coordinates
#print axioms finite_basis_card
#print axioms sum_intersection_dimension
#print axioms basis_map_unique
#print axioms determinant_identity
#print axioms determinant_inverse_nonzero
#print axioms right_inverse_is_left_inverse
#print axioms inner_cauchy_schwarz
#print axioms norm_triangle
#print axioms norm_reverse_triangle
#print axioms independent_subfamily
#print axioms subspace_dimension_bound
#print axioms injective_dimension_bound
#print axioms equal_dimension_injective_surjective
#print axioms basis_map_exists
#print axioms linear_map_space_dimension
#print axioms det_zero_of_repeated_rows
#print axioms adjugate_product
#print axioms adjugate_product_other
#print axioms det_diagonal
#print axioms nonzero_det_iff_unit
#print axioms pythagorean
#print axioms nearest_orthogonal_point
#print axioms independent_card_bound
#print axioms independent_full_span
#print axioms finite_basis_exists
#print axioms subspace_complement
#print axioms span_union_eq
#print axioms independent_span_dimension
#print axioms row_operation_preserves_solutions
#print axioms row_add_preserves_equations
#print axioms row_scale_preserves_equation
#print axioms vector_zero_scalar
#print axioms vector_neg_one
#print axioms vector_smul_zero_iff
#print axioms spanning_card_bound
#print axioms exchange_card_bound
#print axioms basis_card_equality
#print axioms subspace_equal_of_same_dim
#print axioms map_finite_sum
#print axioms rectangular_row_operation
#print axioms swap_equations
#print axioms nearest_orthogonal_unique
#print axioms orthogonalization_step
#print axioms det_inverse_formula
#print axioms cramer_adjugate_solution

#print axioms basis_extension_inside_span
#print axioms exchange_basis_from_generators
#print axioms row_column_rank
#print axioms nonzero_minor_rank_lower_bound
#print axioms row_cofactor_expansion
#print axioms column_cofactor_expansion
#print axioms det_column_add
#print axioms det_column_scale
#print axioms det_repeated_columns
#print axioms cramer_column_formula
#print axioms gram_schmidt_orthogonal
#print axioms gram_schmidt_nonzero
#print axioms gram_schmidt_prefix_span

#print axioms alternating_determinant_normalized
#print axioms alternating_determinant_multiple
#print axioms alternating_determinant_unique
#print axioms determinant_basis_matrix
#print axioms matrix_representation_coordinates
#print axioms matrix_representation_composition
#print axioms change_basis_inverse
#print axioms change_basis_representation
#print axioms det_upper_triangular
#print axioms det_lower_triangular
#print axioms rank_preserved_left
#print axioms rank_preserved_right
#print axioms normalized_gram_schmidt
#print axioms normalized_gram_schmidt_prefix

#print axioms solution_iff_column_span
#print axioms solution_iff_augmented_span
#print axioms solution_iff_augmented_rank
#print axioms matrix_rank_nullity
#print axioms invertible_matrix_volume_pushforward

#print axioms rank_upper_bound_nonzero_rows
#print axioms rank_of_independent_rows
#print axioms row_rank_of_spanning_rows
#print axioms square_rank_normal_form
#print axioms matrix_volume_image
#print axioms unit_cube_volume
#print axioms parallelepiped_volume
#print axioms singular_parallelepiped_volume_zero

#print axioms independent_subfamily_of_span_dim
#print axioms exists_nonzero_minor_of_rank
#print axioms echelon_pivot_count

#print axioms matrix_remaining_distrib
#print axioms matrix_scalar_product
#print axioms matrix_identity_product
#print axioms transpose_add_involution
#print axioms inverse_product
#print axioms line_parameter_injective
#print axioms matrix_representation_rank
#print axioms alternating_swap
#print axioms determinant_leibniz
#print axioms cauchy_schwarz_equality
#print axioms orthogonal_family_independent
#print axioms orthonormal_coefficient

#print axioms RREFSource.exists_isReducedRowEchelon_rowEquivalent
#print axioms reduced_echelon_exists
#print axioms echelon_exists
#print axioms invertible_row_factorization

#print axioms subspace_criterion
#print axioms independent_insert_criterion
#print axioms linear_map_zero_and_combination
#print axioms inverse_map_linearity
#print axioms direct_decomposition_disjoint
#print axioms elementary_scale_representation
#print axioms elementary_add_representation
#print axioms elementary_scale_invertible
#print axioms invertible_iff_trivial_kernel
#print axioms adjugate_inverse_explicit
#print axioms basis_coordinate_unique
#print axioms orthonormal_projection_residual
#print axioms orthonormal_projection_in_span

#print axioms coordinate_vector_laws
#print axioms dependence_from_span_of_others
#print axioms finite_dimensional_coordinate_equiv
#print axioms matrix_euclidean_bound_squared
#print axioms permutation_inverse_sign
#print axioms permutation_swap_sign
#print axioms orthogonal_matrix_abs_det
#print axioms geometric_volume_from_qr

#eval IO.println "END LIN1-023"
end Tokuron.LIN1
