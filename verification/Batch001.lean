import Mathlib
set_option autoImplicit false

namespace Tokuron.Batch001

-- CAL1-T-1.8: ordered field, including reverse triangle inequality.
theorem CAL1_T_1_8 {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b : K) :
    0 ≤ |a| ∧ (|a| = 0 ↔ a = 0) ∧
    |a * b| = |a| * |b| ∧ |a + b| ≤ |a| + |b| ∧
    |(|a| - |b|)| ≤ |a - b| := by
  refine ⟨abs_nonneg _, ?_, abs_mul _ _, abs_add_le _ _, ?_⟩
  · exact abs_eq_zero
  · have h₁ : |a| ≤ |a - b| + |b| := by
      simpa only [sub_add_cancel] using (abs_add_le (a - b) b)
    have h₂ : |b| ≤ |a - b| + |a| := by
      have h := abs_add_le (b - a) a
      rw [sub_add_cancel, abs_sub_comm b a] at h
      exact h
    rw [abs_le]
    constructor <;> linarith

-- LIN1-P-9.5: kernel and image are bundled submodules.
theorem LIN1_P_9_5 {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (T : V →ₗ[K] W) :
    (Function.Injective T ↔ LinearMap.ker T = ⊥) ∧
    (Function.Surjective T ↔ LinearMap.range T = ⊤) := by
  constructor
  · constructor
    · intro h
      ext x
      simp only [LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · intro hx
        apply h
        simpa using hx
      · intro hx
        simp [hx]
    · intro h x y hxy
      have hz : x - y ∈ LinearMap.ker T := by
        simp [map_sub, hxy]
      rw [h] at hz
      apply sub_eq_zero.mp
      simpa using hz
  · constructor
    · intro h
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_top, iff_true]
      exact h y
    · intro h y
      have hy : y ∈ LinearMap.range T := by rw [h]; simp
      exact LinearMap.mem_range.mp hy

-- SET-P-1.4: negation of bounded quantifiers.
theorem SET_P_1_4 {A : Type*} (X : Set A) (P : A → Prop) :
    ((¬ ∀ x ∈ X, P x) ↔ ∃ x ∈ X, ¬ P x) ∧
    ((¬ ∃ x ∈ X, P x) ↔ ∀ x ∈ X, ¬ P x) := by
  classical
  constructor
  · constructor
    · intro h
      by_contra hn
      apply h
      intro x hx
      by_contra hpx
      exact hn ⟨x, hx, hpx⟩
    · rintro ⟨x, hx, hpx⟩ hall
      exact hpx (hall x hx)
  · constructor
    · intro h x hx hpx
      exact h ⟨x, hx, hpx⟩
    · rintro h ⟨x, hx, hpx⟩
      exact h x hx hpx

-- CAL2-P-8.7: positive definiteness of a real symmetric 2x2 matrix.
theorem CAL2_P_8_7 (a b c : ℝ) :
    (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) →
      0 < a * x^2 + 2 * b * x * y + c * y^2) ↔
      0 < a ∧ 0 < a*c - b^2 := by
  constructor
  · intro h
    have ha : 0 < a := by simpa using h 1 0 (Or.inl one_ne_zero)
    have hq := h (-b) a (Or.inr (ne_of_gt ha))
    have heq : a * (-b)^2 + 2*b*(-b)*a + c*a^2 =
        a*(a*c-b^2) := by ring
    rw [heq] at hq
    refine ⟨ha, ?_⟩
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le hn)) hq
  · rintro ⟨ha, hd⟩ x y hxy
    have heq : a*(a*x^2 + 2*b*x*y + c*y^2) =
        (a*x+b*y)^2 + (a*c-b^2)*y^2 := by ring
    have hp : 0 < a*(a*x^2 + 2*b*x*y + c*y^2) := by
      rw [heq]
      by_cases hy : y = 0
      · subst y
        have hx : x ≠ 0 := hxy.resolve_right (by simp)
        have hax : a*x ≠ 0 := mul_ne_zero (ne_of_gt ha) hx
        simpa using (sq_pos_of_ne_zero hax)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos hd (sq_pos_of_ne_zero hy))
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le hn)) hp

section Dual
variable {K V W Z : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

-- Algebraic dual map via precomposition, with linearity.
def dual (T : V →ₗ[K] W) : (W →ₗ[K] K) →ₗ[K] (V →ₗ[K] K) where
  toFun := fun f => f.comp T
  map_add' := by intro f g; ext x <;> rfl
  map_smul' := by intro a f; ext x <;> rfl

-- LIN2-P-2.2: composition, identity and linear combination.
theorem LIN2_P_2_2 (T R : V →ₗ[K] W) (S : W →ₗ[K] Z) (a b : K) :
    dual (S.comp T) = (dual T).comp (dual S) ∧
    dual (LinearMap.id : V →ₗ[K] V) =
      (LinearMap.id : (V →ₗ[K] K) →ₗ[K] (V →ₗ[K] K)) ∧
    dual (a • T + b • R) = a • dual T + b • dual R := by
  refine ⟨?_, ?_, ?_⟩
  · ext f x <;> rfl
  · ext f x <;> rfl
  · ext f x
    change f (a • T x + b • R x) = a • f (T x) + b • f (R x)
    simp
end Dual

-- TOP-P-1.3: both distance estimates.
theorem TOP_P_1_3 {X : Type*} [MetricSpace X] (x y z u v : X) :
    |dist x z - dist y z| ≤ dist x y ∧
    |dist x y - dist u v| ≤ dist x u + dist y v := by
  have aux (a b c : X) : |dist a c - dist b c| ≤ dist a b := by
    have h₁ := dist_triangle a b c
    have h₂ := dist_triangle b a c
    rw [dist_comm b a] at h₂
    rw [abs_le]
    constructor <;> linarith
  refine ⟨aux x y z, ?_⟩
  have h₁ := aux x u y
  have h₂ := aux y v u
  rw [dist_comm y u, dist_comm v u] at h₂
  calc
    |dist x y - dist u v| =
        |(dist x y - dist u y) + (dist u y - dist u v)| := by
          congr 1 <;> ring
    _ ≤ |dist x y - dist u y| + |dist u y - dist u v| := abs_add_le _ _
    _ ≤ dist x u + dist y v := add_le_add h₁ h₂

#print axioms CAL1_T_1_8
#print axioms LIN1_P_9_5
#print axioms SET_P_1_4
#print axioms CAL2_P_8_7
#print axioms LIN2_P_2_2
#print axioms TOP_P_1_3
end Tokuron.Batch001
