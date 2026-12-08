import Mathlib
open scoped BigOperators ENNReal
open MeasureTheory

namespace Tokuron.PRO1

-- Development only; fixed Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
-- Mathematical models and textbook exposition will be reconciled before submission.

theorem mass_total {α : Type*} (p : PMF α) : ∑' a, p a = 1 :=
  p.tsum_coe

theorem mass_le_one {α : Type*} (p : PMF α) (a : α) : p a ≤ 1 :=
  p.coe_le_one a

noncomputable def finiteMass {α : Type*} [Fintype α]
    (p : α → ℝ≥0∞) (h : ∑ a, p a = 1) : PMF α :=
  PMF.ofFintype p h

theorem finiteMass_apply {α : Type*} [Fintype α]
    (p : α → ℝ≥0∞) (h : ∑ a, p a = 1) (a : α) :
    finiteMass p h a = p a := rfl

noncomputable def law {α β : Type*} (p : PMF α) (X : α → β) : PMF β :=
  p.map X

open scoped Classical in
theorem law_apply {α β : Type*} (p : PMF α) (X : α → β) (b : β) :
    law p X b = ∑' a, if b = X a then p a else 0 := by
  classical
  exact PMF.map_apply X p b

-- Real-valued conditional probabilities are only used for positive conditioning mass.
theorem multiplication_rule (a b : ℝ) (hb : 0 < b) :
    (a / b) * b = a := div_mul_cancel₀ a hb.ne'

theorem bayes_ratio (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    ((a / b) * b) / c = a / c := by
  rw [multiplication_rule a b hb]

noncomputable def expectation {α : Type*} [Fintype α]
    (p : α → ℝ) (X : α → ℝ) : ℝ := ∑ a, p a * X a

theorem expectation_add {α : Type*} [Fintype α]
    (p X Y : α → ℝ) :
    expectation p (fun a => X a + Y a) = expectation p X + expectation p Y := by
  simp only [expectation, mul_add, Finset.sum_add_distrib]

theorem expectation_smul {α : Type*} [Fintype α]
    (p X : α → ℝ) (c : ℝ) :
    expectation p (fun a => c * X a) = c * expectation p X := by
  unfold expectation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem expectation_const {α : Type*} [Fintype α]
    (p : α → ℝ) (hp : ∑ a, p a = 1) (c : ℝ) :
    expectation p (fun _ => c) = c := by
  unfold expectation
  rw [← Finset.sum_mul, hp, one_mul]

theorem expectation_nonneg {α : Type*} [Fintype α]
    (p X : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hX : ∀ a, 0 ≤ X a) :
    0 ≤ expectation p X := by
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (hp a) (hX a))

noncomputable def variance {α : Type*} [Fintype α]
    (p X : α → ℝ) : ℝ :=
  expectation p (fun a => (X a - expectation p X)^2)

theorem variance_nonneg {α : Type*} [Fintype α]
    (p X : α → ℝ) (hp : ∀ a, 0 ≤ p a) :
    0 ≤ variance p X :=
  expectation_nonneg p _ hp (fun a => sq_nonneg _)

theorem cdf_monotone (μ : Measure ℝ) :
    Monotone (ProbabilityTheory.cdf μ) :=
  ProbabilityTheory.monotone_cdf μ

theorem cdf_bounds (μ : Measure ℝ) (x : ℝ) :
    0 ≤ ProbabilityTheory.cdf μ x ∧ ProbabilityTheory.cdf μ x ≤ 1 :=
  ⟨ProbabilityTheory.cdf_nonneg μ x, ProbabilityTheory.cdf_le_one μ x⟩

#print axioms mass_total
#print axioms mass_le_one
#print axioms finiteMass
#print axioms finiteMass_apply
#print axioms law
#print axioms law_apply
#print axioms multiplication_rule
#print axioms bayes_ratio
#print axioms expectation
#print axioms expectation_add
#print axioms expectation_smul
#print axioms expectation_const
#print axioms expectation_nonneg
#print axioms variance
#print axioms variance_nonneg
#print axioms cdf_monotone
#print axioms cdf_bounds
end Tokuron.PRO1
