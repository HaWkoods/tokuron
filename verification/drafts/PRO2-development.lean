-- Source-aligned development candidates, not executed in this environment.
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.CentralLimitTheorem

open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal

namespace Tokuron.PRO2
variable {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]

theorem complement_probability (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Set Ω} (hA : MeasurableSet A) : P Aᶜ = 1 - P A :=
  prob_compl_eq_one_sub hA

theorem law_apply (P : Measure Ω) {X : Ω → S} (hX : Measurable X)
    {B : Set S} (hB : MeasurableSet B) :
    P.map X B = P (X ⁻¹' B) :=
  Measure.map_apply hX hB

theorem law_is_probability (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → S} (hX : Measurable X) : IsProbabilityMeasure (P.map X) :=
  (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance

theorem law_composition (P : Measure Ω) {X : Ω → S} {g : S → T}
    (hX : Measurable X) (hg : Measurable g) :
    (P.map X).map g = P.map (g ∘ X) :=
  Measure.map_map hg hX

theorem expectation_by_law (P : Measure Ω) {X : Ω → S} (hX : Measurable X)
    (g : S → ℝ) (hg : StronglyMeasurable g) :
    (∫ y, g y ∂P.map X) = ∫ ω, g (X ω) ∂P :=
  integral_map_of_stronglyMeasurable hX hg

#print axioms complement_probability
#print axioms law_apply
#print axioms law_is_probability
#print axioms law_composition
#print axioms expectation_by_law
end Tokuron.PRO2

section PRO2Further
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
#check indepFun_iff_measure_inter_preimage_eq_mul
#check iIndepFun_iff_measure_inter_preimage_eq_mul
#check Measure.prod_apply
#check Measure.prod_prod
#check setIntegral_condExp
#check integral_condExp
#check TendstoInMeasure
#check tendstoInMeasure_of_tendsto_Lp
#check unifIntegrable_iff_tendsto
#check measure_limsup_eq_one
#check strong_law_ae
#check ProbabilityMeasure.tendsto_iff_tendsto_charFun
#check tendstoInDistribution_inv_sqrt_mul_sum
variable {Ω : Type*} [MeasurableSpace Ω]
theorem pro2_bc_second (P : Measure Ω) {s : ℕ → Set Ω}
    (hm : ∀ n, MeasurableSet (s n)) (hi : iIndepSet s P)
    (hd : (∑' n, P (s n)) = ∞) : P (limsup s atTop) = 1 :=
  measure_limsup_eq_one hm hi hd
#print axioms pro2_bc_second
end PRO2Further
