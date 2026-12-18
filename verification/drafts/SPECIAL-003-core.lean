import Mathlib

/- 加熱の数理 I. Preliminary lemmas only. No physical law is asserted as a theorem. -/
namespace Tokuron.Heating
open Set MeasureTheory

variable {a b c d : ℝ}

theorem calibrate (x y A B : ℝ) (h : x ≠ y) :
    A + (B-A) * (y-x) / (y-x) = B := by
  rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr h.symm)]
  ring

theorem cycle (Q₁ W₁ Q₂ W₂ : ℝ) (h₁ : b - a = Q₁ + W₁)
    (h₂ : a - b = Q₂ + W₂) : Q₁ + Q₂ = -(W₁ + W₂) := by linarith

theorem mix (h : 0 < a) (k : 0 < b) (x y : ℝ) (ord : x ≤ y) :
    x ≤ (a*x+b*y)/(a+b) ∧ (a*x+b*y)/(a+b) ≤ y := by
  constructor
  · rw [le_div_iff₀ (add_pos h k)]
    nlinarith [mul_le_mul_of_nonneg_left ord k.le]
  · rw [div_le_iff₀ (add_pos h k)]
    nlinarith [mul_le_mul_of_nonneg_left ord h.le]

theorem flux_sign (k g : ℝ) (hk : 0 ≤ k) : (-k*g)*g ≤ 0 := by
  nlinarith [mul_nonneg hk (sq_nonneg g)]

theorem heat_balance (ql qr p v : ℝ) (h : v = ql - qr + p) :
    v + (-ql) + qr = p := by linarith

theorem series (q r s : ℝ) (h₁ : a-b = q*r) (h₂ : b-c = q*s) :
    a-c = q*(r+s) := by rw [mul_add]; linarith

def step (r x z : ℝ) := r*x+(1-r)*z
theorem reverse (r x u v : ℝ) :
    step r (step r x u) v - step r (step r x v) u = (1-r)^2 * (v-u) := by
  unfold step
  ring

theorem cooling (s u ds du : ℝ) (h : ds = -3*s + u) (k : du = 2*(s-u)) :
    2*ds+du = -4*s := by linarith

theorem estimate (m r p q : ℝ) (h : m+r+p+q ≤ a) (hr : |a-b| ≤ r)
    (hp : |b-c| ≤ p) (hq : |c-d| ≤ q) : m ≤ d := by
  linarith [(abs_le.mp hr).2, (abs_le.mp hp).2, (abs_le.mp hq).2]

def cold {X : Type*} (T : X → ℝ → ℝ) (L t : ℝ) : Set X :=
  {x | ∀ s ∈ Icc 0 t, T x s ≤ L}

theorem cold_anti {X : Type*} (T : X → ℝ → ℝ) (L : ℝ) (h : a ≤ b) :
    cold T L b ⊆ cold T L a := by
  intro x hx s hs
  exact hx s ⟨hs.1, le_trans hs.2 h⟩

theorem stop {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : X → ℝ → ℝ)
    (L : ℝ) (A : Set ℝ) (ha : IsLeast A a) (hb : b ∈ A) :
    μ (cold T L b) ≤ μ (cold T L a) :=
  measure_mono (cold_anti T L (ha.2 hb))

end Tokuron.Heating
