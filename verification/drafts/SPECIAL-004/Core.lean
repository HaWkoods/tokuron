import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/- SPECIAL-004 · preliminary local lemmas. Lean v4.36.0
   mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
   No claim of compilation or of formalizing the Cauchy theorem. -/
noncomputable section
namespace Special004
open Complex

-- A real-linear map on the complex plane has two complex coefficients.
theorem split (T : ℂ →ₗ[ℝ] ℂ) (z : ℂ) :
    T z = ((T 1 - I * T I) / 2) * z + ((T 1 + I * T I) / 2) * star z := by
  have hz : z = z.re • (1 : ℂ) + z.im • I := by
    simp [Complex.real_smul, Complex.re_add_im]
  conv => lhs; rw [hz, map_add, map_smul, map_smul]
  have hb : star z = (z.re : ℂ) - (z.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hb, Complex.real_smul, Complex.real_smul]
  conv => rhs; arg 1; arg 2; rw [hz, Complex.real_smul, Complex.real_smul]
  linear_combination ((z.im : ℂ) * T I) * Complex.I_sq

theorem symmetric_iff (T : ℂ → ℂ) :
    (∀ u v, T u * v = T v * u) ↔ ∀ u, T u = T 1 * u := by
  constructor
  · intro h u
    simpa using h u 1
  · intro h u v
    rw [h u, h v]
    ring

theorem first_jet {f : ℂ → ℂ} {z a : ℂ} (hf : HasDerivAt f a z) :
    HasFDerivAt f (a • (1 : ℂ →L[ℝ] ℂ)) z :=
  hf.complexToReal_fderiv

theorem jet_symm (a u v : ℂ) : (a * u) * v = (a * v) * u := by ring

-- Exact remainder after removing the affine part of a symmetric field.
theorem quadratic_remainder {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] ℂ) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℂ)
    (hs : ∀ u v, B u v = B v u) (x h : E) :
    (A (x+h) + B (x+h) (x+h) / 2) - (A x + B x x / 2)
      - (A h + B x h) = B h h / 2 := by
  simp only [map_add, LinearMap.add_apply, hs h x]
  ring

-- Compensation of perimeter and diameter under repeated quartering.
theorem quarter (n : ℕ) (ε L d : ℝ) :
    4^n * (ε * (L / 2^n) * (d / 2^n)) = ε*L*d := by
  rw [show (4:ℝ)^n = (2:ℝ)^n * 2^n by rw [← mul_pow]; norm_num]
  field_simp

theorem kills_commutator {G : Type*} [Group G] (P : G →* Multiplicative ℂ) (a b : G) :
    P (a * b * a⁻¹ * b⁻¹) = 1 := by
  simp only [map_mul, map_inv]
  rw [mul_assoc (P a), mul_comm (P b), ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel]

variable {T : ℝ} [Fact (0 < T)]
theorem recover (f : C(AddCircle T, ℂ)) (h : Summable (fourierCoeff f)) (x : AddCircle T) :
    HasSum (fun n => fourierCoeff f n • fourier n x) (f x) :=
  has_pointwise_sum_fourier_series_of_summable h x

theorem angular_shift (n : ℤ) (z : ℂ) (hz : z ≠ 0) :
    z ^ n * z = z ^ (n + 1) := by rw [zpow_add₀ hz, zpow_one]

theorem pole_coeff (m : ℕ) (hm : 2 ≤ m) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    r ^ m ≤ r ^ 2 := pow_le_pow_of_le_one hr.le hr' hm

end Special004
#print axioms Special004.split
#print axioms Special004.symmetric_iff
#print axioms Special004.first_jet
#print axioms Special004.jet_symm
#print axioms Special004.quadratic_remainder
#print axioms Special004.quarter
#print axioms Special004.kills_commutator
#print axioms Special004.recover
#print axioms Special004.angular_shift
#print axioms Special004.pole_coeff
