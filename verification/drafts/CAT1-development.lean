import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.CategoryTheory.NatIso
open CategoryTheory CategoryTheory.Limits Opposite
universe v u w
namespace CAT1
variable {C : Type u} [Category.{v} C]
theorem inverse_unique {X Y : C} (e : X ≅ Y) (g : Y ⟶ X)
    (h : e.hom ≫ g = 𝟙 X) : g = e.inv :=
  (e.hom_comp_eq_id).mp h
def yonedaEvaluation {X : C} {F : Cᵒᵖ ⥤ Type v} :
    (yoneda.obj X ⟶ F) ≃ F.obj (op X) := yonedaEquiv
def yonedaFullFaithful : (yoneda (C := C)).FullyFaithful :=
  Yoneda.fullyFaithful
variable {J : Type w} [Category J] {F : J ⥤ C}
def uniqueLimitPoint {s t : Cone F} (hs : IsLimit s) (ht : IsLimit t) :
    s.pt ≅ t.pt := hs.conePointUniqueUpToIso ht
theorem limitHomExt {t : Cone F} (ht : IsLimit t) {Z : C} (f g : Z ⟶ t.pt)
    (h : ∀ j, f ≫ t.π.app j = g ≫ t.π.app j) : f = g :=
  ht.hom_ext h
#print axioms inverse_unique
#print axioms yonedaEvaluation
#print axioms yonedaFullFaithful
#print axioms uniqueLimitPoint
#print axioms limitHomExt
end CAT1
