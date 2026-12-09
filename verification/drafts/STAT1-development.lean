import Mathlib.Probability.Moments.Variance

/- STAT1: 先行開発用診断、未実行。Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。
   測度論的定理は人間向け原稿では有限和・広義積分に特殊化する。 -/
open MeasureTheory ProbabilityTheory
namespace STAT1Development
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
theorem scaled_variance (c : ℝ) (X : Ω → ℝ) :
    variance (fun ω => c * X ω) μ = c ^ 2 * variance X μ :=
  variance_const_mul c X μ
theorem centered_variance [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : AEStronglyMeasurable X μ) (c : ℝ) :
    variance (fun ω => X ω + c) μ = variance X μ :=
  variance_add_const hX c
theorem deviation_bound [IsFiniteMeasure μ] (X : Ω → ℝ)
    (hX : MemLp X 2 μ) (c : ℝ) (hc : 0 < c) :
    μ {ω | c ≤ |X ω - μ[X]|} ≤ ENNReal.ofReal (variance X μ / c ^ 2) :=
  meas_ge_le_variance_div_sq hX hc
#print axioms scaled_variance
#print axioms centered_variance
#print axioms deviation_bound
end STAT1Development
