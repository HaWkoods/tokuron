import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set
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
