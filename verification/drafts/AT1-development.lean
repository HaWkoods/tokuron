import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Covering.Basic
noncomputable section
namespace AT1
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {a b c d : X}
theorem path_unit_left (p : Path a b) : ((Path.refl a).trans p).Homotopic p :=
  Path.Homotopic.refl_trans p
theorem path_unit_right (p : Path a b) : (p.trans (Path.refl b)).Homotopic p :=
  Path.Homotopic.trans_refl p
theorem path_inverse (p : Path a b) : (p.trans p.symm).Homotopic (Path.refl a) :=
  Path.Homotopic.trans_symm p
theorem path_associative (p : Path a b) (q : Path b c) (r : Path c d) :
    ((p.trans q).trans r).Homotopic (p.trans (q.trans r)) :=
  Path.Homotopic.trans_assoc p q r
def changeBase (p : Path a b) : FundamentalGroup X a ≃* FundamentalGroup X b :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath p
def induced (f : C(X,Y)) (x : X) : FundamentalGroup X x →* FundamentalGroup Y (f x) :=
  FundamentalGroup.map f x
#print axioms path_unit_left
#print axioms path_unit_right
#print axioms path_inverse
#print axioms path_associative
#print axioms changeBase
#print axioms induced
end AT1
