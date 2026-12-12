import Mathlib
namespace NUM
-- Preliminary algebraic lemmas; not executed.
theorem newton_sqrt_error (x a : ℝ) (hx : x ≠ 0) :
    (x + a^2 / x) / 2 - a = (x-a)^2 / (2*x) := by
  field_simp
  <;> ring

theorem midpoint_width (a b : ℝ) :
    (a+b)/2-a = (b-a)/2 ∧ b-(a+b)/2 = (b-a)/2 := by
  constructor <;> ring

theorem residual_identity (a x xhat b : ℝ) (h : a*x=b) :
    b-a*xhat = a*(x-xhat) := by
  rw [← h]
  ring

theorem euler_error_step (e d h L : ℝ) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hh : 0 ≤ h) (hL : 0 ≤ L) :
    e + h*L*e + d = (1+h*L)*e+d := by ring

#print axioms newton_sqrt_error
#print axioms midpoint_width
#print axioms residual_identity
#print axioms euler_error_step
end NUM
