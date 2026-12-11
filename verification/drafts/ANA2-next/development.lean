import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.Jacobian

open MeasureTheory
namespace Tokuron.ANA2.Expansion

-- Partial formal correspondence; not executed.
theorem closed_measure_support {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) :
    IsClosed μ.support :=
  Measure.isClosed_support

theorem integral_abs_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) :
    ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ :=
  norm_integral_le_integral_norm f

theorem integral_add_real {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x + g x ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ :=
  integral_add hf hg

end Tokuron.ANA2.Expansion
#print axioms Tokuron.ANA2.Expansion.closed_measure_support
#print axioms Tokuron.ANA2.Expansion.integral_abs_bound
#print axioms Tokuron.ANA2.Expansion.integral_add_real
