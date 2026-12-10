import Mathlib
/- CX2 development, not executed. Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842; Lean 4.36.0. -/
open Metric Set
namespace Tokuron.CX2
theorem schwarz_value {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (closedBall 0 1)) (h0 : f 0 = 0) {z : ℂ}
    (hz : ‖z‖ < 1) : ‖f z‖ ≤ ‖z‖ :=
  Complex.norm_le_norm_of_mapsTo_ball hd hm h0 hz
theorem schwarz_derivative {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (closedBall 0 1)) (h0 : f 0 = 0) :
    ‖deriv f 0‖ ≤ 1 := by
  apply Complex.norm_deriv_le_one_of_mapsTo_ball hd
  · simpa [h0] using hm
  · norm_num
end Tokuron.CX2
#print axioms Tokuron.CX2.schwarz_value
#print axioms Tokuron.CX2.schwarz_derivative
