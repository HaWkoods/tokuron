import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/- MAN2 開発診断用。未実行。固定 Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。
   外微分の加法・定数倍、Lie 括弧の反対称性の再利用候補。 -/
#check extDeriv_add
#check extDeriv_smul
#check VectorField.mlieBracket_swap_apply
#print axioms extDeriv_add
#print axioms extDeriv_smul
