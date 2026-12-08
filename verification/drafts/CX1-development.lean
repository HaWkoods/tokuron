import Mathlib

open Set Metric Filter Complex
open scoped Topology Real

namespace Tokuron.CX1

theorem cauchy_circle_zero {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (h : DiffContOnCl ℂ f (ball c R)) :
    circleIntegral f c R = 0 :=
  h.circleIntegral_eq_zero hR

theorem cauchy_formula {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (h : DifferentiableOn ℂ f (closedBall c R)) (hw : w ∈ ball c R) :
    circleIntegral (fun z => (z - w)⁻¹ • f z) c R =
      (2 * Real.pi * I : ℂ) • f w :=
  h.circleIntegral_sub_inv_smul hw

theorem cauchy_derivative_formula {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (h : DifferentiableOn ℂ f (closedBall c R)) (n : ℕ) (hw : w ∈ ball c R) :
    circleIntegral (fun z => (1 / (z - w) ^ (n + 1)) • f z) c R =
      (2 * Real.pi * I / n.factorial : ℂ) • iteratedDeriv n f w :=
  h.circleIntegral_one_div_sub_pow_smul n hw

theorem holomorphic_analytic {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U :=
  hf.analyticOnNhd hU

theorem analytic_iff_holomorphic {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) : AnalyticOnNhd ℂ f U ↔ DifferentiableOn ℂ f U :=
  Complex.analyticOnNhd_iff_differentiableOn hU

theorem derivative_holomorphic {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (deriv f) U :=
  hf.deriv hU

theorem cauchy_estimate {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (n : ℕ) (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball c R))
    (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    ‖iteratedDeriv n f c‖ ≤ n.factorial * M / R ^ n :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hf hb

theorem liouville {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : Bornology.IsBounded (range f)) : ∃ a, ∀ z, f z = a :=
  hf.exists_const_forall_eq_of_bounded hb

theorem polynomial_has_root {p : Polynomial ℂ} (hp : 0 < p.degree) :
    ∃ z : ℂ, p.IsRoot z :=
  Complex.exists_root hp

theorem identity_principle {f g : ℂ → ℂ} {U : Set ℂ} {a : ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (ha : a ∈ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (he : a ∈ closure ({z | f z = g z} \ {a})) : EqOn f g U :=
  (hf.analyticOnNhd hU).eqOn_of_preconnected_of_mem_closure
    (hg.analyticOnNhd hU) hconn ha he

theorem locally_uniform_limit {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (h : TendstoLocallyUniformlyOn F f atTop U) :
    DifferentiableOn ℂ f U :=
  h.differentiableOn (Eventually.of_forall hF) hU

theorem locally_uniform_derivative {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (h : TendstoLocallyUniformlyOn F f atTop U) :
    TendstoLocallyUniformlyOn (deriv ∘ F) (deriv f) atTop U :=
  h.deriv (Eventually.of_forall hF) hU

theorem exp_log_nonzero {z : ℂ} (hz : z ≠ 0) : Complex.exp (Complex.log z) = z :=
  Complex.exp_log hz

#print axioms cauchy_circle_zero
#print axioms cauchy_formula
#print axioms cauchy_derivative_formula
#print axioms holomorphic_analytic
#print axioms analytic_iff_holomorphic
#print axioms derivative_holomorphic
#print axioms cauchy_estimate
#print axioms liouville
#print axioms polynomial_has_root
#print axioms identity_principle
#print axioms locally_uniform_limit
#print axioms locally_uniform_derivative
#print axioms exp_log_nonzero
-- Revision 002: the boundary-continuous formulation and the local kernel.
theorem cauchy_formula_closed_continuous {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (h : DiffContOnCl ℂ f (ball c R)) (hw : w ∈ ball c R) :
    circleIntegral (fun z => (z - w)⁻¹ • f z) c R =
      (2 * Real.pi * I : ℂ) • f w :=
  h.circleIntegral_sub_inv_smul hw

theorem cauchy_derivative_closed_continuous {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (h : DiffContOnCl ℂ f (ball c R)) (n : ℕ) (hw : w ∈ ball c R) :
    circleIntegral (fun z => (1 / (z - w) ^ (n + 1)) • f z) c R =
      (2 * Real.pi * I / n.factorial : ℂ) • iteratedDeriv n f w :=
  h.circleIntegral_one_div_sub_pow_smul n hw

theorem cauchy_kernel_derivative {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hw : w ∉ sphere c |R|) :
    HasDerivAt (fun w => circleIntegral (fun z => (z - w)⁻¹ • f z) c R)
      (circleIntegral (fun z => (z - w) ^ (-2 : ℤ) • f z) c R) w :=
  Complex.hasDerivAt_circleIntegral_sub_inv_smul hf hw

theorem continuous_extension {f : ℂ → ℂ} {U : Set ℂ} {a : ℂ}
    (ha : U ∈ 𝓝 a) (hd : DifferentiableOn ℂ f (U \ {a}))
    (hc : ContinuousAt f a) : DifferentiableOn ℂ f U :=
  (Complex.differentiableOn_compl_singleton_and_continuousAt_iff ha).mp ⟨hd, hc⟩

#print axioms cauchy_formula_closed_continuous
#print axioms cauchy_derivative_closed_continuous
#print axioms cauchy_kernel_derivative
#print axioms continuous_extension

end Tokuron.CX1
