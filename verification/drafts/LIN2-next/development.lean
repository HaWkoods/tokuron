import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

open scoped TensorProduct
open Module

namespace Tokuron.LIN2.Expansion

variable {K V W ι κ : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

-- Partial, unexecuted formal development.
theorem tensor_basis_eval (b : Basis ι K V) (c : Basis κ K W)
    (i : ι) (j : κ) :
    (b.tensorProduct c) (i,j) = b i ⊗ₜ[K] c j :=
  Module.Basis.tensorProduct_apply b c i j

theorem trace_cyclic {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) (B : Matrix n m K) :
    Matrix.trace (A * B) = Matrix.trace (B * A) :=
  Matrix.trace_mul_comm A B

theorem exterior_generator_sq_zero (v : V) :
    ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K v = 0 :=
  ExteriorAlgebra.ι_sq_zero v

end Tokuron.LIN2.Expansion
#print axioms Tokuron.LIN2.Expansion.tensor_basis_eval
#print axioms Tokuron.LIN2.Expansion.trace_cyclic
#print axioms Tokuron.LIN2.Expansion.exterior_generator_sq_zero
