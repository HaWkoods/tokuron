import Mathlib

set_option autoImplicit false
namespace Tokuron.LIN1

-- Initial verification candidates; compilation status must be checked separately.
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
end Tokuron.LIN1
