import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Density

open MeasureTheory
open scoped MeasureTheory

namespace Tokuron.PRO1.Enrichment003

-- Formal basis for the finite-rectangle product-density calculation.
-- This is the Lebesgue integral counterpart, not yet a Riemann integral
-- equivalence or a verification of the whole new lecture text.
theorem product_integral_real {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    (f : α → ℝ) (g : β → ℝ) :
    (∫ z, f z.1 * g z.2 ∂(μ.prod ν)) =
      (∫ x, f x ∂μ) * (∫ y, g y ∂ν) :=
  MeasureTheory.integral_prod_mul f g

#print axioms product_integral_real

end Tokuron.PRO1.Enrichment003
