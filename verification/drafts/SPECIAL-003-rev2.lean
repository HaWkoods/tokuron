import Mathlib

/- Supplement to SPECIAL-003-core.lean. Draft, not executed. -/
namespace Tokuron.Heating.Revision

variable {X Γ : Type*}

def Common (R : X → X → Prop) : Prop :=
  ∀ x y z, R x z → R y z → R x y

theorem equivalence_iff_common (R : X → X → Prop) :
    Equivalence R ↔ (∀ x, R x x) ∧ Common R := by
  constructor
  · intro e
    exact ⟨e.refl, fun _ _ _ hx hy => e.trans hx (e.symm hy)⟩
  · rintro ⟨hr, hz⟩
    have hs : ∀ {x y}, R x y → R y x := by
      intro x y h
      exact hz y x y (hr y) h
    refine ⟨hr, hs, ?_⟩
    intro x y z hxy hyz
    exact hz x z y hxy (hs hyz)

theorem equality_model (f : X → ℝ) : Equivalence (fun x y => f x = f y) :=
  (Setoid.ker f).iseqv

theorem label_factor (s : Setoid X) (f : X → ℝ)
    (h : ∀ x y, s.r x y ↔ f x = f y) :
    ∃ u : Quotient s → ℝ, Function.Injective u ∧ ∀ x, u (Quotient.mk s x) = f x := by
  refine ⟨Quotient.lift f (fun x y a => (h x y).mp a), ?_, fun _ => rfl⟩
  intro p q
  induction p using Quotient.inductionOn with
  | _ x =>
    induction q using Quotient.inductionOn with
    | _ y =>
      intro heq
      exact Quotient.sound ((h x y).mpr heq)

def Balance (a b : Γ → X) (Q W : Γ → ℝ) (U : X → ℝ) : Prop :=
  ∀ g, U (b g) - U (a g) = Q g + W g

theorem same_endpoints {a b : Γ → X} {Q W : Γ → ℝ} {U : X → ℝ}
    (h : Balance a b Q W U) (g k : Γ) (ha : a g = a k) (hb : b g = b k) :
    Q g - Q k = W k - W g := by
  have hg := h g
  rw [ha, hb] at hg
  linarith [h k]

theorem weighted_mixture {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x y z : ℝ) :
    u * (z - x) + v * (z - y) = 0 ↔ z = (u*x + v*y)/(u+v) := by
  rw [eq_div_iff (add_pos hu hv).ne']
  constructor <;> intro h <;> nlinarith

theorem left_right_flux (q0 qL a : ℝ) :
    a * (q0 - qL) = -a * ((-1)*q0 + 1*qL) := by ring

theorem two_values (S C : ℝ) :
    (-3*S+C)+2*(S-C) = -(S+C) ∧
    2*(-3*S+C)-2*(S-C) = -4*(2*S-C) := by constructor <;> ring

theorem history_bound {Y : Type*} (F G : Y → ℝ → ℝ)
    {t b K : ℝ} (ht : t ≤ b) (h : ∀ x s, s ∈ Set.Icc 0 t → G x s = F x s) :
    {x | ∀ s ∈ Set.Icc 0 b, G x s ≤ K} ⊆ {x | ∀ s ∈ Set.Icc 0 t, F x s ≤ K} := by
  intro x hx s hs
  rw [← h x s hs]
  exact hx s ⟨hs.1, le_trans hs.2 ht⟩

end Tokuron.Heating.Revision
