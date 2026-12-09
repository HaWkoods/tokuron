import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Normed.Algebra.Exponential

/- ODE2 先行開発・診断用。Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。
   実行未確認。全対象の提出版ではない。 -/
open Real
namespace ODE2Development
theorem error_bound_zero_rate (δ ε t : ℝ) :
    gronwallBound δ 0 ε t = δ + ε * t := by
  rw [gronwallBound_K0]

theorem error_bound_initial (δ K ε : ℝ) :
    gronwallBound δ K ε 0 = δ := gronwallBound_x0 δ K ε

theorem error_bound_no_forcing (δ K t : ℝ) :
    gronwallBound δ K 0 t = δ * Real.exp (K * t) :=
  gronwallBound_ε0 δ K t

#print axioms error_bound_zero_rate
#print axioms error_bound_initial
#print axioms error_bound_no_forcing
end ODE2Development
