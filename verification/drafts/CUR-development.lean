import Mathlib

/-!
# CUR — 曲線と曲面
Development draft, not a submission or an execution result.
Fixed manuscript commit d64c6bcce57a490466b457f89ec46bc18a30abd0.
Published PDF blob be091f8dddfa2f6d500a19b8bb52183308f092ad.
Registry blob a2b8c12313593242ec687697c2d3c9b0df1fb968.

Coordinates use finite real tuples. Their ambient Pi norm is NOT used as a
Euclidean norm: the Euclidean dot product and length are defined explicitly.
Pointwise identities are separated from analytic existence, integration and
chart gluing obligations. No assertion of complete manuscript coverage.
-/

namespace Tokuron.CUR
open Set Filter Topology
open scoped BigOperators Topology ENNReal ContDiff NNReal
noncomputable section
set_option maxHeartbeats 2000000

abbrev V (n : ℕ) := Fin n → ℝ
abbrev V2 := V 2
abbrev V3 := V 3

def dot {n : ℕ} (x y : V n) : ℝ := ∑ i, x i * y i

def sqnorm {n : ℕ} (x : V n) : ℝ := dot x x

def enorm {n : ℕ} (x : V n) : ℝ := Real.sqrt (sqnorm x)

theorem dot_comm {n : ℕ} (x y : V n) : dot x y = dot y x := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dot_add_left {n : ℕ} (x y z : V n) :
    dot (x + y) z = dot x z + dot y z := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (x i + y i) * z i = x i * z i + y i * z i
  ring

theorem dot_smul_left {n : ℕ} (c : ℝ) (x y : V n) :
    dot (c • x) y = c * dot x y := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (c * x i) * y i = c * (x i * y i)
  ring

theorem dot_add_right {n : ℕ} (x y z : V n) :
    dot x (y + z) = dot x y + dot x z := by
  rw [dot_comm x (y+z), dot_add_left, dot_comm y x, dot_comm z x]

theorem dot_smul_right {n : ℕ} (c : ℝ) (x y : V n) :
    dot x (c • y) = c * dot x y := by
  rw [dot_comm x (c • y), dot_smul_left, dot_comm y x]

theorem sqnorm_nonneg {n : ℕ} (x : V n) : 0 ≤ sqnorm x := by
  unfold sqnorm dot
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

theorem enorm_sq {n : ℕ} (x : V n) : enorm x ^ 2 = sqnorm x :=
  Real.sq_sqrt (sqnorm_nonneg x)

theorem sqnorm_eq_zero_iff {n : ℕ} (x : V n) : sqnorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi : x i * x i ≤ sqnorm x := by
      unfold sqnorm dot
      exact Finset.single_le_sum (f := fun j : Fin n => x j * x j)
        (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    have hz : x i = 0 := by nlinarith [hi, h]
    exact hz
  · rintro rfl
    simp [sqnorm, dot]

theorem enorm_pos {n : ℕ} {x : V n} (hx : x ≠ 0) : 0 < enorm x := by
  apply Real.sqrt_pos.2
  exact lt_of_le_of_ne (sqnorm_nonneg x)
    (Ne.symm (fun h => hx ((sqnorm_eq_zero_iff x).1 h)))

def cross (x y : V3) : V3 :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2,
    x 0 * y 1 - x 1 * y 0]

def triple (x y z : V3) : ℝ := dot (cross x y) z

theorem dot3 (x y : V3) :
    dot x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [dot, Fin.sum_univ_succ] <;> ring

theorem cross_left_orthogonal (x y : V3) : dot (cross x y) x = 0 := by
  rw [dot3]
  simp [cross] <;> ring

theorem cross_right_orthogonal (x y : V3) : dot (cross x y) y = 0 := by
  rw [dot3]
  simp [cross] <;> ring

theorem lagrange_identity (x y : V3) :
    sqnorm (cross x y) = sqnorm x * sqnorm y - dot x y ^ 2 := by
  unfold sqnorm
  repeat rw [dot3]
  simp [cross] <;> ring

theorem cross_reparam (v a : V3) (p q : ℝ) :
    cross (p • v) (p^2 • a + q • v) = p^3 • cross v a := by
  funext i
  fin_cases i <;> simp [cross] <;> ring

theorem triple_reparam (v a b : V3) (p q r : ℝ) :
    triple (p • v) (p^2 • a + q • v)
      (p^3 • b + (3*p*q) • a + r • v) = p^6 * triple v a b := by
  unfold triple
  rw [cross_reparam]
  rw [dot_smul_left, dot_add_right, dot_add_right,
      dot_smul_right, dot_smul_right, dot_smul_right,
      cross_right_orthogonal, cross_left_orthogonal]
  ring

/-! Lecture 1. Smoothness and derivatives on intervals. -/

-- CUR-D-1.1: interval smoothness via local smooth extensions.
def SmoothCurve {n : ℕ} (I : Set ℝ) (γ : ℝ → V n) : Prop :=
  Convex ℝ I ∧ (interior I).Nonempty ∧
  ∀ t ∈ I, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ContDiffOn ℝ ∞ γ U

def RegularCurve {n : ℕ} (I : Set ℝ) (γ : ℝ → V n) : Prop :=
  SmoothCurve I γ ∧ ∀ t ∈ I, deriv γ t ≠ 0

-- CUR-D-1.2: a smooth bijection between intervals with smooth inverse.
structure Reparametrization (I J : Set ℝ) where
  toFun : ℝ → ℝ
  invFun : ℝ → ℝ
  mapsTo : MapsTo toFun J I
  invMapsTo : MapsTo invFun I J
  leftInv : ∀ t ∈ J, invFun (toFun t) = t
  rightInv : ∀ t ∈ I, toFun (invFun t) = t
  smooth : ∀ t ∈ J, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ContDiffOn ℝ ∞ toFun U
  invSmooth : ∀ t ∈ I, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ContDiffOn ℝ ∞ invFun U

def OrientationPreserving {I J : Set ℝ} (φ : Reparametrization I J) : Prop :=
  ∀ t ∈ J, 0 < deriv φ.toFun t

def tangentLine {n : ℕ} (p v : V n) : Set (V n) :=
  {x | ∃ r : ℝ, x = p + r • v}

-- CUR-P-1.3, algebraic core: chain-rule scaling preserves the tangent line.
theorem p1_3_line {n : ℕ} (p v : V n) (a : ℝ) (ha : a ≠ 0) :
    tangentLine p (a • v) = tangentLine p v := by
  ext x
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r*a, by rw [smul_smul]⟩
  · rintro ⟨r, rfl⟩
    refine ⟨r/a, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ ha]

theorem p1_3_regular {n : ℕ} {v : V n} {a : ℝ} (ha : a ≠ 0) :
    a • v ≠ 0 ↔ v ≠ 0 := by
  constructor
  · intro h hv
    simp [hv] at h
  · intro hv h
    apply hv
    funext i
    have hi := congrFun h i
    change a * v i = 0 at hi
    exact (mul_eq_zero.mp hi).resolve_left ha

-- CUR-D-1.10
def PeriodicCurve {n : ℕ} (γ : ℝ → V n) : Prop :=
  ContDiff ℝ ∞ γ ∧ ∃ P > 0, Function.Periodic γ P

def SimpleClosedImage {n : ℕ} (S : Set (V n)) : Prop :=
  ∃ (γ : ℝ → V n) (P : ℝ), 0 < P ∧ RegularCurve univ γ ∧
    Function.Periodic γ P ∧ InjOn γ (Ico 0 P) ∧ S = range γ

-- CUR-P-1.12, algebraic projection of the second-order chain rule.
theorem p1_12_projection {n : ℕ} (P : V n →ₗ[ℝ] V n)
    (v a : V n) (p q : ℝ) (hP : P v = 0) :
    P (p^2 • a + q • v) = p^2 • P a := by
  simp [hP]

/-! Lecture 2. Polygonal definition, not a replacement by the integral. -/

structure Partition (a b : ℝ) where
  m : ℕ
  t : Fin (m+1) → ℝ
  mono : StrictMono t
  first : t 0 = a
  last : t (Fin.last m) = b

def polygonLength {n : ℕ} (γ : ℝ → V n) {a b : ℝ}
    (P : Partition a b) : ℝ :=
  ∑ i : Fin P.m, enorm (γ (P.t i.succ) - γ (P.t i.castSucc))

-- CUR-D-2.1, extended nonnegative supremum.
def curveLength {n : ℕ} (γ : ℝ → V n) (a b : ℝ) : ℝ≥0∞ :=
  sSup (Set.range (fun P : Partition a b => ENNReal.ofReal (polygonLength γ P)))

-- CUR-T-2.2: analytic length theorem still to be proved for polygonal supremum.
-- This expression is not substituted for curveLength.
def speedIntegral {n : ℕ} (γ : ℝ → V n) (a b : ℝ) : ℝ :=
  ∫ t in a..b, enorm (deriv γ t)

-- CUR-P-2.7: inequality in the original extended length definition.
theorem p2_7_chord {n : ℕ} (γ : ℝ → V n) {a b : ℝ} (hab : a < b) :
    ENNReal.ofReal (enorm (γ b - γ a)) ≤ curveLength γ a b := by
  let P : Partition a b :=
    { m := 1
      t := ![a,b]
      mono := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      first := rfl
      last := rfl }
  have h : ENNReal.ofReal (polygonLength γ P) ≤ curveLength γ a b :=
    le_sSup (Set.mem_range_self P)
  simpa [polygonLength, P, Fin.sum_univ_succ] using h

/-! Lecture 3. Plane curvature. -/

def J (v : V2) : V2 := ![-v 1, v 0]
def det2 (v a : V2) : ℝ := v 0 * a 1 - v 1 * a 0

-- CUR-D-3.1
def SignedCurvature (α : ℝ → V2) (s : ℝ) : ℝ :=
  dot (deriv (deriv α) s) (J (deriv α s))

def planeCurvature (v a : V2) : ℝ := det2 v a / enorm v ^ 3

theorem j_sq (v : V2) : J (J v) = -v := by
  funext i
  fin_cases i <;> simp [J]

theorem j_orthogonal (v : V2) : dot v (J v) = 0 := by
  simp [dot, J, Fin.sum_univ_succ]
  ring

-- CUR-P-3.2: algebraic Frenet relation N'=-κT from N'=J T'.
theorem p3_2_frenet (T : V2) (k : ℝ) : J (k • J T) = -k • T := by
  funext i
  fin_cases i <;> simp [J] <;> ring

-- CUR-P-3.7: exact determinant scaling before division by speed cubed.
theorem p3_7_det (v a : V2) (p q : ℝ) :
    det2 (p • v) (p^2 • a + q • v) = p^3 * det2 v a := by
  unfold det2
  change (p*v 0)*(p^2*a 1+q*v 1)-(p*v 1)*(p^2*a 0+q*v 0) = _
  ring

-- CUR-P-3.5: the center's algebraic radius identity.
theorem p3_5_radius (k : ℝ) (hk : k ≠ 0) (s : ℝ) :
    (Real.sin (k*s)/k)^2 + ((1-Real.cos (k*s))/k - 1/k)^2 = 1/k^2 := by
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq (k*s)]

/-! Lecture 4. Space-curve jet invariants. -/

-- CUR-D-4.1
def unitTangent (v : V3) : V3 := (enorm v)⁻¹ • v
def spatialCurvature (v a : V3) : ℝ := enorm (cross v a) / enorm v ^ 3
def spatialTorsion (v a b : V3) : ℝ := triple v a b / sqnorm (cross v a)

def principalNormal (Tprime : V3) : V3 := (enorm Tprime)⁻¹ • Tprime
def binormal (T N : V3) : V3 := cross T N
def torsionFromFrame (Bprime N : V3) : ℝ := -dot Bprime N

-- CUR-P-4.2: Lagrange identity underlying the curvature formula.
theorem p4_2_cross (v a : V3) :
    sqnorm (cross v a) = sqnorm v * sqnorm a - dot v a ^ 2 :=
  lagrange_identity v a

-- CUR-P-4.7: exact torsion invariance for the three chain-rule jets.
theorem p4_7_torsion (v a b : V3) (p q r : ℝ) (hp : p ≠ 0) :
    spatialTorsion (p • v) (p^2 • a + q • v)
      (p^3 • b + (3*p*q) • a + r • v) = spatialTorsion v a b := by
  unfold spatialTorsion
  rw [triple_reparam, cross_reparam]
  unfold sqnorm
  rw [dot_smul_left, dot_smul_right]
  by_cases hz : dot (cross v a) (cross v a) = 0
  · simp [hz]
  · field_simp
    <;> ring

-- CUR-P-4.9: curvature-vector formula is the projected acceleration.
def projectedAcceleration (v a : V3) : V3 :=
  a - (dot a v / sqnorm v) • v

theorem p4_9_orthogonal (v a : V3) (hv : sqnorm v ≠ 0) :
    dot (projectedAcceleration v a) v = 0 := by
  unfold projectedAcceleration
  rw [sub_eq_add_neg, dot_add_left, ← neg_one_smul ℝ,
      dot_smul_left, dot_smul_left]
  unfold sqnorm at hv
  unfold sqnorm
  field_simp <;> ring

def curvatureVector (v a : V3) : V3 :=
  (sqnorm v)⁻¹ • projectedAcceleration v a

/-! Lecture 5. Frenet--Serret algebraic coefficient matrix.
The analytic global linear ODE and the fundamental theorem are separate
obligations, not assumptions of these identities. -/

def frenetMatrix (k τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -k, 0; k, 0, -τ; 0, τ, 0]

-- CUR-T-5.1: skew symmetry of the coefficient matrix.
theorem t5_1_skew (k τ : ℝ) :
    (frenetMatrix k τ).transpose = -frenetMatrix k τ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frenetMatrix, Matrix.transpose_apply]

-- CUR-P-5.8: algebraic cancellation in the general-helix proof.
theorem p5_8_axis_derivative (k τ q : ℝ) (N : V3)
    (h : τ = q*k) : q • (k • N) + (-τ) • N = 0 := by
  funext i
  change q*(k*N i)+(-τ)*N i=0
  rw [h]
  ring

/-! Lecture 6. Embedded surface charts with the topology and rank hypotheses. -/

-- CUR-D-6.1
structure SurfaceChart (S : Set V3) where
  U : Set V2
  W : Set V3
  openU : IsOpen U
  W_subset : W ⊆ S
  relativelyOpen : ∃ O : Set V3, IsOpen O ∧ W = S ∩ O
  X : V2 → V3
  mapsTo : MapsTo X U W
  bijective : BijOn X U W
  continuous : ContinuousOn X U
  inverse : V3 → V2
  inverseMapsTo : MapsTo inverse W U
  leftInv : ∀ q ∈ U, inverse (X q) = q
  rightInv : ∀ p ∈ W, X (inverse p) = p
  inverseContinuous : ContinuousOn inverse W
  smooth : ContDiffOn ℝ ∞ X U
  rankTwo : ∀ q ∈ U, Function.Injective (fderiv ℝ X q)

def RegularSurface (S : Set V3) : Prop :=
  ∀ p ∈ S, ∃ C : SurfaceChart S, p ∈ C.W

/-! Lecture 7. Tangent space and normal; chart-level linear algebra. -/

-- CUR-D-7.1
def tangentVelocities (S : Set V3) (p : V3) : Set V3 :=
  {v | ∃ (γ : ℝ → V3) (ε : ℝ), 0 < ε ∧
      γ 0 = p ∧ deriv γ 0 = v ∧
      ContDiffOn ℝ ∞ γ (Ioo (-ε) ε) ∧ MapsTo γ (Ioo (-ε) ε) S}

def chartTangent (X : V2 → V3) (q : V2) : Submodule ℝ V3 :=
  (fderiv ℝ X q).toLinearMap.range

-- CUR-D-7.4
def unitNormal (u v : V3) : V3 :=
  (enorm (cross u v))⁻¹ • cross u v

theorem unitNormal_orthogonal (u v : V3) :
    dot (unitNormal u v) u = 0 ∧ dot (unitNormal u v) v = 0 := by
  simp [unitNormal, dot_smul_left, cross_left_orthogonal, cross_right_orthogonal]

-- CUR-D-7.7
def SurfaceSmooth {m : ℕ} (S : Set V3) (f : V3 → V m) : Prop :=
  ∀ C : SurfaceChart S, ContDiffOn ℝ ∞ (f ∘ C.X) C.U

-- CUR-D-7.5 and CUR-D-10.1
def GlobalNormal (S : Set V3) (n : V3 → V3) : Prop :=
  SurfaceSmooth S n ∧
  ∀ p ∈ S, sqnorm (n p) = 1 ∧ ∀ v ∈ tangentVelocities S p, dot (n p) v = 0

-- CUR-D-7.13
def IsSurfaceGradient (T : Submodule ℝ V3) (df : T →ₗ[ℝ] ℝ) (g : T) : Prop :=
  ∀ v : T, dot (g : V3) (v : V3) = df v

-- CUR-P-7.14, complete pointwise orthogonal projection identity.
def normalProjection (n x : V3) : V3 := x - dot x n • n

theorem p7_14 (n x : V3) (hn : sqnorm n = 1) :
    dot (normalProjection n x) n = 0 ∧
      ∀ v : V3, dot n v = 0 → dot (normalProjection n x) v = dot x v := by
  constructor
  · rw [normalProjection, sub_eq_add_neg, dot_add_left,
      ← neg_one_smul ℝ, dot_smul_left, dot_smul_left]
    change dot x n + (-1 : ℝ) * (dot x n * sqnorm n) = 0
    rw [hn]
    ring
  · intro v hv
    rw [normalProjection, sub_eq_add_neg, dot_add_left,
      ← neg_one_smul ℝ, dot_smul_left, dot_smul_left, hv]
    ring

/-! Lecture 8. First fundamental form. -/

-- CUR-D-8.1
def firstForm (ξ η : V3) : ℝ := dot ξ η

def gram (u v : V3) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![dot u u, dot u v; dot v u, dot v v]

-- CUR-D-8.3 (pointwise isometry condition; chart diffeomorphism separate).
def PreservesFirstForm (T T' : Submodule ℝ V3) (L : T →ₗ[ℝ] T') : Prop :=
  ∀ ξ η : T, dot ((L ξ : T') : V3) ((L η : T') : V3) =
                dot (ξ : V3) (η : V3)

-- CUR-P-8.2: coordinate Gram determinant.
theorem p8_2_det (u v : V3) : (gram u v).det = sqnorm (cross u v) := by
  rw [Matrix.det_fin_two, lagrange_identity]
  simp [gram, sqnorm, dot_comm v u] <;> ring

theorem p8_2_quadratic (u v : V3) (a b : ℝ) :
    sqnorm (a • u + b • v) =
      a^2 * dot u u + 2*a*b*dot u v + b^2*dot v v := by
  unfold sqnorm
  simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right]
  rw [dot_comm v u]
  ring

theorem p8_2_positive (u v : V3) (a b : ℝ) (h : a • u + b • v ≠ 0) :
    0 < a^2 * dot u u + 2*a*b*dot u v + b^2*dot v v := by
  rw [← p8_2_quadratic]
  exact lt_of_le_of_ne (sqnorm_nonneg _) (Ne.symm (fun hz => h ((sqnorm_eq_zero_iff _).1 hz)))

-- CUR-P-8.9: area density from the Gram determinant.
theorem p8_9_density (u v : V3) :
    Real.sqrt ((gram u v).det) = enorm (cross u v) := by
  rw [p8_2_det]
  rfl

-- CUR-P-8.11: explicit solution of the metric-gradient linear system.
theorem p8_11_gradient (E F H x y a b : ℝ) (hd : E*H-F^2 ≠ 0)
    (h1 : E*a + F*b = x) (h2 : F*a+H*b=y) :
    a = (H*x-F*y)/(E*H-F^2) ∧ b = (E*y-F*x)/(E*H-F^2) := by
  constructor <;> apply (eq_div_iff hd).2
  · rw [← h1, ← h2]
    ring
  · rw [← h2, ← h1]
    ring

/-! Lecture 9. Area integrands. Jordan/Bochner correspondence and coordinate
change for the integrated area are not asserted here. -/

def areaDensity (u v : V3) : ℝ := enorm (cross u v)

-- CUR-P-9.1: the speed identity for the coordinate derivative.
theorem p9_1_speed (u v : V3) (a b : ℝ) :
    enorm (a • u + b • v) =
      Real.sqrt (a^2*dot u u+2*a*b*dot u v+b^2*dot v v) := by
  unfold enorm
  rw [p8_2_quadratic]

-- CUR-C-9.7: equality of densities, not yet the area/gluing theorem.
theorem c9_7_density (u v u' v' : V3) (h : gram u v = gram u' v') :
    areaDensity u v = areaDensity u' v' := by
  unfold areaDensity
  rw [← p8_9_density, ← p8_9_density, h]

/-! Lecture 10. Gauss map and shape operator. -/

-- CUR-D-10.3
def shapeOperator (dn : V3 →ₗ[ℝ] V3) : V3 →ₗ[ℝ] V3 := -dn

-- CUR-P-10.2: the differentiated unit constraint gives tangency.
theorem p10_2_tangent (n dn : V3)
    (h : dot dn n + dot n dn = 0) : dot dn n = 0 := by
  rw [dot_comm n dn] at h
  linarith

-- CUR-T-10.4: symmetry from the mixed-coordinateDerivative normal coefficients.
theorem t10_4_entries (n u v du dv xu_v xv_u : V3)
    (h1 : dot du v = - dot n xu_v)
    (h2 : dot dv u = - dot n xv_u) (hmix : xu_v = xv_u) :
    dot du v = dot dv u := by
  rw [h1, h2, hmix]

/-! Lecture 11. Second fundamental form and normal curvature. -/

-- CUR-D-11.1
def secondForm (A : V3 →ₗ[ℝ] V3) (ξ η : V3) : ℝ := dot (A ξ) η

-- CUR-T-11.3: the differentiated tangency identity.
theorem t11_3_normal (v a n : V3) (dn : V3 →ₗ[ℝ] V3)
    (h : dot a n + dot v (dn v) = 0) :
    dot a n = secondForm (shapeOperator dn) v v := by
  unfold secondForm shapeOperator
  change dot a n = dot (-(dn v)) v
  rw [← neg_one_smul ℝ, dot_smul_left, dot_comm (dn v) v]
  linarith

-- CUR-D-11.6
def geodesicCurvature (a n T : V3) : ℝ := dot a (cross n T)
def normalCurvature (A : V3 →ₗ[ℝ] V3) (T : V3) : ℝ := secondForm A T T

-- CUR-P-11.5: algebraic part of Meusnier's relation.
theorem p11_5_meusnier (a N n : V3) (k : ℝ) (h : a = k • N) :
    dot a n = k * dot N n := by
  rw [h, dot_smul_left]

-- CUR-P-11.7: the squared norm of the orthogonal decomposition.
theorem p11_7_pythagoras (e n : V3) (kg kn : ℝ)
    (he : dot e e = 1) (hn : dot n n = 1) (hen : dot e n = 0) :
    sqnorm (kg • e + kn • n) = kg^2+kn^2 := by
  rw [p8_2_quadratic, he, hn, hen]
  ring

-- CUR-P-11.10: arbitrary-speed formula using the same derivative identity.
theorem p11_10_ratio (v a n : V3) (dn : V3 →ₗ[ℝ] V3)
    (h : dot a n + dot v (dn v) = 0) :
    dot a n / sqnorm v = secondForm (shapeOperator dn) v v / sqnorm v := by
  rw [t11_3_normal v a n dn h]

/-! Lecture 12. Principal-curvature algebra. -/

-- CUR-D-12.2
def gaussian (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := A.det
def meanCurvature (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := A.trace / 2

-- CUR-D-12.6
def IsAsymptotic (A : V3 →ₗ[ℝ] V3) (v : V3) : Prop :=
  v ≠ 0 ∧ secondForm A v v = 0

-- CUR-T-12.1: Euler formula in a given orthonormal eigenbasis.
theorem t12_1_euler (A : V3 →ₗ[ℝ] V3) (e f : V3) (k l θ : ℝ)
    (he : dot e e = 1) (hf : dot f f = 1) (hef : dot e f = 0)
    (hAe : A e = k • e) (hAf : A f = l • f) :
    secondForm A (Real.cos θ • e + Real.sin θ • f)
      (Real.cos θ • e + Real.sin θ • f) =
    k*(Real.cos θ)^2+l*(Real.sin θ)^2 := by
  unfold secondForm
  rw [map_add, map_smul, map_smul, hAe, hAf]
  simp only [smul_smul, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right]
  rw [dot_comm f e, he, hf, hef]
  ring

-- CUR-P-12.7: algebraic positive-curvature exclusion.
theorem p12_7_no_direction (k l a b : ℝ) (hkl : 0 < k*l)
    (h : k*a^2+l*b^2=0) : a=0 ∧ b=0 := by
  have hsign : (0 < k ∧ 0 < l) ∨ (k < 0 ∧ l < 0) := by
    rcases (mul_pos_iff.mp hkl) with hp | hn
    · exact Or.inl hp
    · exact Or.inr hn
  rcases hsign with hp | hn
  · constructor
    · by_contra ha
      have hpa : 0 < k*a^2 := mul_pos hp.1 (sq_pos_of_ne_zero ha)
      have hpb : 0 ≤ l*b^2 := mul_nonneg hp.2.le (sq_nonneg b)
      linarith
    · by_contra hb
      have hpa : 0 ≤ k*a^2 := mul_nonneg hp.1.le (sq_nonneg a)
      have hpb : 0 < l*b^2 := mul_pos hp.2 (sq_pos_of_ne_zero hb)
      linarith
  · constructor
    · by_contra ha
      have hpa : k*a^2 < 0 := mul_neg_of_neg_of_pos hn.1 (sq_pos_of_ne_zero ha)
      have hpb : l*b^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn.2.le (sq_nonneg b)
      linarith
    · by_contra hb
      have hpa : k*a^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn.1.le (sq_nonneg a)
      have hpb : l*b^2 < 0 := mul_neg_of_neg_of_pos hn.2 (sq_pos_of_ne_zero hb)
      linarith

-- CUR-P-12.10: coefficient formulas for G⁻¹B in coordinates.
def shapeEntries (E F H L N P : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(H*L-F*N)/(E*H-F^2), (H*N-F*P)/(E*H-F^2);
     (E*N-F*L)/(E*H-F^2), (E*P-F*N)/(E*H-F^2)]

theorem p12_10_det (E F H L N P : ℝ) (h : E*H-F^2 ≠ 0) :
    gaussian (shapeEntries E F H L N P) = (L*P-N^2)/(E*H-F^2) := by
  unfold gaussian
  rw [Matrix.det_fin_two]
  set d := E*H-F^2 with hd
  have hd0 : d ≠ 0 := h
  change ((H*L-F*N)/d)*((E*P-F*N)/d) -
    ((H*N-F*P)/d)*((E*N-F*L)/d) = (L*P-N^2)/d
  field_simp [hd0] <;> rw [hd] <;> ring

theorem p12_10_mean (E F H L N P : ℝ) (h : E*H-F^2 ≠ 0) :
    meanCurvature (shapeEntries E F H L N P) =
      (H*L-2*F*N+E*P)/(2*(E*H-F^2)) := by
  unfold meanCurvature Matrix.trace
  simp [shapeEntries, Fin.sum_univ_succ]
  field_simp
  <;> ring

/-! Lecture 13. Coordinate connection coefficients. -/

def christoffel (gInv : Matrix (Fin 2) (Fin 2) ℝ)
    (dg : Fin 2 → Fin 2 → Fin 2 → ℝ) (k i j : Fin 2) : ℝ :=
  (∑ l, gInv k l * (dg i j l + dg j i l - dg l i j)) / 2

-- CUR-P-13.1: symmetry from the symmetry of the metric derivatives.
theorem p13_1_symm (gInv : Matrix (Fin 2) (Fin 2) ℝ)
    (dg : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (h : ∀ i j l, dg i j l = dg i l j) (k i j : Fin 2) :
    christoffel gInv dg k i j = christoffel gInv dg k j i := by
  unfold christoffel
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [h l j i]
  ring

def covariantComponents (Γ : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (cprime v vprime : V2) : V2 :=
  fun l => vprime l + ∑ i, ∑ k, Γ l i k * cprime i * v k

-- CUR-D-13.8
def IsParallel (Γ : ℝ → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (cprime v : ℝ → V2) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, covariantComponents (Γ t) (cprime t) (v t) (deriv v t) = 0

-- CUR-P-13.5: deletion of normal components in the differentiated inner product.
theorem p13_5_metric (v w vt wt n : V3) (a b : ℝ)
    (hv : dot n v = 0) (hw : dot n w = 0) :
    dot (vt+a • n) w + dot v (wt+b • n) = dot vt w + dot v wt := by
  rw [dot_add_left, dot_smul_left, dot_add_right, dot_smul_right,
    dot_comm v n, hv, hw]
  ring

/-! Lecture 14. Algebraic contraction of Gauss equation.
The Gauss equation itself is not assumed as a theorem of this file. -/

-- CUR-T-14.1, contraction identity conditional on the established Gauss relation.
theorem t14_1_contraction (E F H L N P R : ℝ)
    (hG : E*H-F^2 ≠ 0) (hGauss : R = L*P-N^2) :
    gaussian (shapeEntries E F H L N P) = R/(E*H-F^2) := by
  rw [p12_10_det E F H L N P hG, hGauss]

-- CUR-C-14.2: the numerical obstruction once curvature invariance is proved.
theorem c14_2_obstruction (r : ℝ) (hr : 0 < r) : 1/r^2 ≠ 0 := by
  positivity

-- CUR-P-14.4: cancellation of Christoffel products in conformal coordinates.
theorem p14_4_conformal_products (hu hv : ℝ) :
    (-hu)*hu + hv*hv - (hv*hv + hu*(-hu)) = 0 := by ring

-- CUR-P-14.8: expanded expression for orthogonal-coordinate curvature.
theorem p14_8_expansion (E H Eu Ev Hu Hv E_vv H_uu : ℝ)
    (hE : E ≠ 0) (hH : H ≠ 0) :
    (-(H_uu+E_vv)/(2*E)+(Eu*Hu+Ev^2)/(4*E^2)
       +(Hu^2+Ev*Hv)/(4*E*H))/H =
    -(H_uu+E_vv)/(2*E*H)
       +(Eu*Hu+Ev^2)/(4*E^2*H)+(Hu^2+Ev*Hv)/(4*E*H^2) := by
  field_simp
  <;> ring

/-! Lecture 15. Geodesic definitions and first-integral algebra. -/

-- CUR-D-15.1
def IsGeodesic (S : Set V3) (I : Set ℝ) (γ : ℝ → V3) : Prop :=
  RegularCurve I γ ∧ MapsTo γ I S ∧
  ∀ t ∈ I, ∀ v ∈ tangentVelocities S (γ t), dot (deriv (deriv γ) t) v = 0

-- CUR-P-15.2: coordinate equation (the chain-rule/geometric equivalence remains).
def geodesicResidual (Γ : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (v a : V2) : V2 := covariantComponents Γ v v a

-- CUR-P-15.8: derivative of the Clairaut quantity after substitution.
theorem p15_8_conserved_derivative (ρ ρ' u' v' v'' : ℝ) (hρ : ρ ≠ 0)
    (h : v'' + 2*(ρ'/ρ)*u'*v' = 0) :
    2*ρ*ρ'*u'*v' + ρ^2*v'' = 0 := by
  have hv : v'' = -2*(ρ'/ρ)*u'*v' := by linarith
  rw [hv]
  field_simp
  <;> ring

theorem p15_8_speed (ρ u' v' C : ℝ) (hρ : ρ ≠ 0)
    (hC : ρ^2*v' = C) (hs : u'^2+ρ^2*v'^2 = 1) :
    u'^2+C^2/ρ^2=1 := by
  rw [← hC]
  field_simp
  nlinarith [hs]

-- CUR-P-15.12: distance lower bound for an arbitrary nonempty family of
-- admissible lengths (existence of piecewise smooth paths remains separate).
theorem p15_12_lower_bound (L : Set ℝ) (d : ℝ) (hne : L.Nonempty)
    (hl : ∀ x ∈ L, d ≤ x) : d ≤ sInf L := by
  exact le_csInf hne hl


/-! Analytic bridges: derivatives are actual Mathlib derivatives of curves,
not merely independent formal jet variables. -/

theorem hasDerivAt_dot {n : ℕ} {x y : ℝ → V n} {u v : V n} {t : ℝ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => dot (x s) (y s))
      (dot u (y t) + dot (x t) v) t := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  exact ((hasDerivAt_pi.mp hx) i).mul ((hasDerivAt_pi.mp hy) i)

theorem hasDerivAt_sqnorm {n : ℕ} {x : ℝ → V n} {u : V n} {t : ℝ}
    (h : HasDerivAt x u t) :
    HasDerivAt (fun s => sqnorm (x s)) (2 * dot u (x t)) t := by
  unfold sqnorm
  convert hasDerivAt_dot h h using 1
  rw [dot_comm (x t) u]
  ring

theorem hasDerivAt_cross {x y : ℝ → V3} {u v : V3} {t : ℝ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => cross (x s) (y s))
      (cross u (y t) + cross (x t) v) t := by
  have hx' := hasDerivAt_pi.mp hx
  have hy' := hasDerivAt_pi.mp hy
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert ((hx' 1).mul (hy' 2)).sub ((hx' 2).mul (hy' 1)) using 1 <;>
      first | rfl | (simp [cross] <;> ring)
  · convert ((hx' 2).mul (hy' 0)).sub ((hx' 0).mul (hy' 2)) using 1 <;>
      first | rfl | (simp [cross] <;> ring)
  · convert ((hx' 0).mul (hy' 1)).sub ((hx' 1).mul (hy' 0)) using 1 <;>
      first | rfl | (simp [cross] <;> ring)

-- CUR-P-1.3: derivative and local nonvanishing from an actual inverse germ.
theorem p1_3_chain {n : ℕ} (γ : ℝ → V n) (φ ψ : ℝ → ℝ) (t : ℝ)
    (hγ : DifferentiableAt ℝ γ (φ t)) (hφ : DifferentiableAt ℝ φ t)
    (hψ : DifferentiableAt ℝ ψ (φ t))
    (hinv : (ψ ∘ φ) =ᶠ[𝓝 t] (fun u => u)) :
    deriv (γ ∘ φ) t = deriv φ t • deriv γ (φ t) ∧
      deriv φ t ≠ 0 ∧
      (deriv (γ ∘ φ) t ≠ 0 ↔ deriv γ (φ t) ≠ 0) ∧
      tangentLine (γ (φ t)) (deriv (γ ∘ φ) t) =
        tangentLine (γ (φ t)) (deriv γ (φ t)) := by
  have hc := (hγ.hasDerivAt.scomp t hφ.hasDerivAt).deriv
  have hprod : deriv ψ (φ t) * deriv φ t = 1 := by
    have h1 := hψ.hasDerivAt.comp t hφ.hasDerivAt
    have h2 : HasDerivAt (ψ ∘ φ) 1 t :=
      (hasDerivAt_id t).congr_of_eventuallyEq hinv
    exact h1.unique h2
  have hn : deriv φ t ≠ 0 := by
    intro hz
    simp [hz] at hprod
  refine ⟨hc, hn, ?_, ?_⟩
  · rw [hc]
    exact p1_3_regular hn
  · rw [hc]
    exact p1_3_line _ _ _ hn

-- CUR-P-1.8: first secant limit, in the finite-tuple topology.
theorem p1_8_secant {n : ℕ} (γ : ℝ → V n) (t : ℝ)
    (hγ : DifferentiableAt ℝ γ t) :
    Tendsto (fun h : ℝ => h⁻¹ • (γ (t+h)-γ t))
      (𝓝[≠] (0 : ℝ)) (𝓝 (deriv γ t)) :=
  hγ.hasDerivAt.tendsto_slope_zero

-- CUR-P-1.12: actual second derivative of the composition at a point.
theorem p1_12_second_chain {n : ℕ} (γ : ℝ → V n) (φ : ℝ → ℝ) (t : ℝ)
    (hγ : Differentiable ℝ γ) (hφ : Differentiable ℝ φ)
    (hγ' : DifferentiableAt ℝ (deriv γ) (φ t))
    (hφ' : DifferentiableAt ℝ (deriv φ) t) :
    deriv (deriv (γ ∘ φ)) t =
      (deriv φ t)^2 • deriv (deriv γ) (φ t) +
        deriv (deriv φ) t • deriv γ (φ t) := by
  have hfun : deriv (γ ∘ φ) = fun s => deriv φ s • deriv γ (φ s) := by
    funext s
    exact ((hγ (φ s)).hasDerivAt.scomp s (hφ s).hasDerivAt).deriv
  rw [hfun]
  have hd := hφ'.hasDerivAt.smul (hγ'.hasDerivAt.scomp t (hφ t).hasDerivAt)
  calc
    _ = deriv φ t • (deriv φ t • deriv (deriv γ) (φ t)) +
        deriv (deriv φ) t • deriv γ (φ t) := hd.deriv
    _ = _ := by rw [smul_smul, ← pow_two]

-- CUR-P-3.2: differentiating N = JT gives the second Frenet equation.
theorem hasDerivAt_J {T : ℝ → V2} {v : V2} {t : ℝ}
    (h : HasDerivAt T v t) :
    HasDerivAt (fun s => J (T s)) (J v) t := by
  have h' := hasDerivAt_pi.mp h
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun s => -T s 1) (-v 1) t
    exact (h' 1).neg
  · simpa [J] using h' 0

theorem p3_2_normal_derivative {T : ℝ → V2} {t k : ℝ}
    (h : HasDerivAt T (k • J (T t)) t) :
    HasDerivAt (fun s => J (T s)) (-k • T t) t := by
  convert hasDerivAt_J h using 1
  exact (p3_2_frenet (T t) k).symm

-- CUR-P-3.9, CUR-T-3.3: actual integration and differentiation for globally
-- continuous prescribed curvature. Interval smoothness and reconstruction
-- of the full general interval statement remain separate.
open MeasureTheory in
theorem continuous_primitive_derivative {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (hf : Continuous f) (s₀ s : ℝ) :
    HasDerivAt (fun x => ∫ u in s₀..x, f u) (f s) s := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact hf.intervalIntegrable _ _
  · exact hf.stronglyMeasurable.stronglyMeasurableAtFilter
  · exact hf.continuousAt

def tangentAngle (k : ℝ → ℝ) (s₀ θ₀ : ℝ) (s : ℝ) : ℝ :=
  θ₀ + ∫ t in s₀..s, k t

theorem tangentAngle_derivative (k : ℝ → ℝ) (hk : Continuous k)
    (s₀ θ₀ s : ℝ) :
    HasDerivAt (tangentAngle k s₀ θ₀) (k s) s := by
  change HasDerivAt (fun x => θ₀ + ∫ u in s₀..x, k u) (k s) s
  exact (continuous_primitive_derivative k hk s₀ s).const_add θ₀

def angleVector (θ : ℝ) : V2 := ![Real.cos θ, Real.sin θ]

theorem angleVector_unit (θ : ℝ) : sqnorm (angleVector θ) = 1 := by
  simp [sqnorm, dot, angleVector, Fin.sum_univ_succ]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem angleVector_derivative {θ : ℝ → ℝ} {d t : ℝ}
    (h : HasDerivAt θ d t) :
    HasDerivAt (fun s => angleVector (θ s)) (d • J (angleVector (θ t))) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert (Real.hasDerivAt_cos (θ t)).comp t h using 1 <;>
      simp [angleVector, J, Function.comp_def] <;> ring
  · convert (Real.hasDerivAt_sin (θ t)).comp t h using 1 <;>
      simp [angleVector, J, Function.comp_def] <;> ring

-- Actual existence of a globally differentiable plane tangent with
-- prescribed curvature coefficient and prescribed initial angle.
theorem t3_3_tangent_exists (k : ℝ → ℝ) (hk : Continuous k)
    (s₀ θ₀ : ℝ) :
    ∃ T : ℝ → V2, T s₀ = angleVector θ₀ ∧
      (∀ s, sqnorm (T s) = 1) ∧
      ∀ s, HasDerivAt T (k s • J (T s)) s := by
  let θ := tangentAngle k s₀ θ₀
  refine ⟨fun s => angleVector (θ s), ?_, ?_, ?_⟩
  · simp [θ, tangentAngle]
  · intro s
    exact angleVector_unit _
  · intro s
    exact angleVector_derivative (tangentAngle_derivative k hk s₀ θ₀ s)

-- Uniqueness of the tangent ODE on the real line.
theorem t3_3_tangent_unique (k : ℝ → ℝ) (T U : ℝ → V2) (s₀ : ℝ)
    (hT : ∀ s, HasDerivAt T (k s • J (T s)) s)
    (hU : ∀ s, HasDerivAt U (k s • J (U s)) s)
    (h0 : T s₀ = U s₀) : T = U := by
  have hJ : ∀ a b : V2, J (a-b) = J a-J b := by
    intro a b
    funext i
    fin_cases i <;> simp [J] <;> ring
  have hd : ∀ s, HasDerivAt (fun t => T t-U t)
      (k s • J (T s-U s)) s := by
    intro s
    convert (hT s).sub (hU s) using 1
    rw [hJ, smul_sub]
  have hz : ∀ s, HasDerivAt (fun t => sqnorm (T t-U t)) 0 s := by
    intro s
    convert hasDerivAt_sqnorm (hd s) using 1
    rw [dot_smul_left, dot_comm (J (T s-U s)) (T s-U s), j_orthogonal]
    ring
  have hc : ∀ s, sqnorm (T s-U s) = 0 := by
    intro s
    have h := is_const_of_deriv_eq_zero
      (fun t => (hz t).differentiableAt) (fun t => (hz t).deriv) s s₀
    simpa [h0, sqnorm, dot] using h
  funext s
  exact sub_eq_zero.mp ((sqnorm_eq_zero_iff _).mp (hc s))

-- Construct the actual curve by integrating its tangent.
theorem t3_3_curve_exists_C1 (k : ℝ → ℝ) (hk : Continuous k)
    (s₀ θ₀ : ℝ) (p : V2) :
    ∃ α T : ℝ → V2, α s₀ = p ∧ T s₀ = angleVector θ₀ ∧
      (∀ s, HasDerivAt α (T s) s) ∧
      (∀ s, sqnorm (T s) = 1) ∧
      ∀ s, HasDerivAt T (k s • J (T s)) s := by
  obtain ⟨T, h0, hu, hd⟩ := t3_3_tangent_exists k hk s₀ θ₀
  have hc : Continuous T := continuous_iff_continuousAt.mpr
    (fun s => (hd s).continuousAt)
  let α : ℝ → V2 := fun s => p + ∫ u in s₀..s, T u
  refine ⟨α,T,by simp [α],h0,?_,hu,hd⟩
  intro s
  simpa [α] using (continuous_primitive_derivative T hc s₀ s).const_add p

-- CUR-P-7.8: chain rule for a chart-composed map.
theorem p7_8_chart_derivative {m : ℕ} (X : V2 → V3) (f : V3 → V m)
    (q : V2) (a : V2)
    (hX : DifferentiableAt ℝ X q) (hf : DifferentiableAt ℝ f (X q)) :
    fderiv ℝ (f ∘ X) q a = fderiv ℝ f (X q) (fderiv ℝ X q a) := by
  have h := hf.hasFDerivAt.comp q hX.hasFDerivAt
  rw [h.fderiv]
  rfl

-- CUR-C-7.3: velocity of an actual level-set curve lies in the kernel.
theorem c7_3_kernel (f : V3 → ℝ) (γ : ℝ → V3)
    (v : V3) (c : ℝ) (t : ℝ)
    (hγ : HasDerivAt γ v t) (hf : DifferentiableAt ℝ f (γ t))
    (hlevel : (f ∘ γ) =ᶠ[𝓝 t] (fun _ => c)) :
    fderiv ℝ f (γ t) v = 0 := by
  have h := hf.hasFDerivAt.comp_hasDerivAt t hγ
  exact h.unique ((hasDerivAt_const t c).congr_of_eventuallyEq hlevel)

-- CUR-P-10.2: differentiated unit normal for an actual curve of normals.
theorem p10_2_normal_derivative {n : ℝ → V3} {n' : V3} {t : ℝ}
    (hn : HasDerivAt n n' t)
    (hu : (fun s => sqnorm (n s)) =ᶠ[𝓝 t] (fun _ => (1 : ℝ))) :
    dot n' (n t) = 0 := by
  have h := (hasDerivAt_sqnorm hn).unique
    ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hu)
  linarith

-- CUR-T-11.3: differentiate actual velocity-normal orthogonality.
theorem t11_3_derivative_normal {T n : ℝ → V3} {a dn : V3} {t : ℝ}
    (hT : HasDerivAt T a t) (hn : HasDerivAt n dn t)
    (ho : (fun s => dot (T s) (n s)) =ᶠ[𝓝 t] (fun _ => (0 : ℝ))) :
    dot a (n t) = -dot (T t) dn := by
  have h := (hasDerivAt_dot hT hn).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ho)
  linarith

-- CUR-P-13.5: actual product rule with the normal components removed.
theorem p13_5_derivative {v w : ℝ → V3} {vt wt n : V3} {a b t : ℝ}
    (hv : HasDerivAt v (vt+a • n) t)
    (hw : HasDerivAt w (wt+b • n) t)
    (hvn : dot n (v t) = 0) (hwn : dot n (w t) = 0) :
    HasDerivAt (fun s => dot (v s) (w s))
      (dot vt (w t)+dot (v t) wt) t :=
  (hasDerivAt_dot hv hw).congr_deriv
    (p13_5_metric (v t) (w t) vt wt n a b hvn hwn)

-- CUR-P-5.5: Mathlib's continuous-map completeness uses the sup Pi norm.
-- The Frobenius-norm equivalence is not yet included.
theorem p5_5_sup_complete (a b : ℝ) (m n : ℕ) :
    CompleteSpace C(Set.Icc a b, V (m*n)) := by infer_instance

-- CUR-P-15.3: Picard-Lindelöf, autonomous finite-dimensional analytic core.
-- Applying to the chart geodesic field, chart confinement and uniqueness
-- of the actual curve remain obligations.
theorem p15_3_local_system {n : ℕ} (f : V n → V n) (y₀ : V n)
    (hf : ContDiffAt ℝ 1 f y₀) :
    ∃ y : ℝ → V n, y 0 = y₀ ∧ ∃ δ > (0 : ℝ),
      ∀ t ∈ Ioo (-δ) δ, HasDerivAt y (f (y t)) t := by
  obtain ⟨y,h0,δ,hδ,hd⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  refine ⟨y,h0,δ,hδ,?_⟩
  simpa using hd

-- CUR-P-15.2: squared speed is constant for actual geodesic acceleration
-- satisfying the orthogonality condition on a connected open interval.
theorem p15_2_speed_constant (I : Set ℝ) (hI : IsOpen I)
    (hconn : IsPreconnected I) (γ : ℝ → V3)
    (hd : ∀ t ∈ I, DifferentiableAt ℝ (deriv γ) t)
    (ho : ∀ t ∈ I, dot (deriv (deriv γ) t) (deriv γ t) = 0)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    sqnorm (deriv γ s) = sqnorm (deriv γ t) := by
  have hzero : ∀ t ∈ I, HasDerivAt (fun s => sqnorm (deriv γ s)) 0 t := by
    intro t ht
    simpa [ho t ht] using hasDerivAt_sqnorm (hd t ht).hasDerivAt
  exact hI.is_const_of_deriv_eq_zero hconn
    (f := fun x => sqnorm (deriv γ x))
    (fun t ht => (hzero t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hzero t ht).deriv) hs ht

-- CUR-P-15.8: derivative of an actual Clairaut first integral.
theorem p15_8_clairaut_derivative
    {ρ u v : ℝ → ℝ} {ρ' u' v' v'' t : ℝ}
    (hρ : HasDerivAt ρ ρ' (u t)) (hu : HasDerivAt u u' t)
    (hv : HasDerivAt v v' t) (hv' : HasDerivAt (deriv v) v'' t)
    (hn : ρ (u t) ≠ 0)
    (heq : v'' + 2*(ρ'/ρ (u t))*u'*v' = 0) :
    HasDerivAt (fun s => ρ (u s)^2 * deriv v s) 0 t := by
  have h := (((hρ.comp t hu).pow 2).mul hv')
  have hzero := p15_8_conserved_derivative (ρ (u t)) ρ' u' v' v'' hn heq
  apply h.congr_deriv
  simp only [Function.comp_apply, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat, hv.deriv]
  nlinarith only [hzero]


/-! Coordinate compatibility, including the coefficient-level Gauss--Codazzi
equations. The hypotheses are the differentiated moving-frame equations and
equality of the mixed derivatives, not the Gauss or Codazzi conclusion. The
construction of these equations from every surface chart remains separate. -/

abbrev Mat3 := Fin 3 → Fin 3 → ℝ

def matProd (A B : Mat3) : Mat3 :=
  fun i j => ∑ k, A i k * B k j

theorem matProd_assoc (A B C : Mat3) :
    matProd (matProd A B) C = matProd A (matProd B C) := by
  funext i j
  simp [matProd, Fin.sum_univ_succ] <;> ring

theorem matProd_add_right (A B C : Mat3) :
    matProd A (B+C) = matProd A B + matProd A C := by
  funext i j
  simp [matProd, Fin.sum_univ_succ] <;> ring

theorem matProd_sub_right (A B C : Mat3) :
    matProd A (B-C) = matProd A B - matProd A C := by
  funext i j
  simp [matProd, Fin.sum_univ_succ] <;> ring

theorem matProd_zero (A : Mat3) : matProd A 0 = 0 := by
  funext i j
  simp [matProd]

-- Actual derivative of the frame product, entry by entry.
theorem hasDerivAt_frameProduct {A B : ℝ → Mat3} {dA dB : Mat3} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (dA i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (dB i j) t)
    (i j : Fin 3) :
    HasDerivAt (fun s => matProd (A s) (B s) i j)
      ((matProd dA (B t) + matProd (A t) dB) i j) t := by
  change HasDerivAt (fun s => ∑ k : Fin 3, A s i k * B s k j)
    ((∑ k : Fin 3, dA i k * B t k j) + ∑ k : Fin 3, A t i k * dB k j) t
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun k _ => (hA i k).mul (hB k j))

-- Derive the connection compatibility relation from equality of the two
-- expanded mixed derivatives, by independence of the moving frame.
theorem frameCompatibility (F U V dU₂ dV₁ : Mat3)
    (hF : Function.Injective (matProd F))
    (hmix : matProd (matProd F U) V + matProd F dV₁ =
      matProd (matProd F V) U + matProd F dU₂) :
    dV₁-dU₂+matProd U V-matProd V U = 0 := by
  apply hF
  rw [matProd_zero, matProd_sub_right, matProd_add_right,
    matProd_sub_right, ← matProd_assoc, ← matProd_assoc]
  funext i j
  have hh := congrFun (congrFun hmix i) j
  change (matProd (matProd F U) V) i j + (matProd F dV₁) i j =
    (matProd (matProd F V) U) i j + (matProd F dU₂) i j at hh
  change (matProd F dV₁) i j - (matProd F dU₂) i j +
    (matProd (matProd F U) V) i j - (matProd (matProd F V) U) i j = 0
  linarith only [hh]

def frameConnection
    (Γ : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (b S : Fin 2 → Fin 2 → ℝ) (i : Fin 2) : Mat3 :=
  fun l k =>
    if hl : l.val < 2 then
      if hk : k.val < 2 then Γ ⟨l.val,hl⟩ i ⟨k.val,hk⟩
      else -S ⟨l.val,hl⟩ i
    else
      if hk : k.val < 2 then b i ⟨k.val,hk⟩ else 0

def connectionResidual
    (Γ dΓ₁ dΓ₂ : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (b db₁ db₂ S dS₁ dS₂ : Fin 2 → Fin 2 → ℝ) : Mat3 :=
  frameConnection dΓ₁ db₁ dS₁ 1 - frameConnection dΓ₂ db₂ dS₂ 0 +
    matProd (frameConnection Γ b S 0) (frameConnection Γ b S 1) -
    matProd (frameConnection Γ b S 1) (frameConnection Γ b S 0)

-- CUR-T-13.2: top-left block is the Gauss equation, with S = G⁻¹B.
theorem t13_2_gauss_coeff
    (Γ dΓ₁ dΓ₂ : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (b db₁ db₂ S dS₁ dS₂ : Fin 2 → Fin 2 → ℝ)
    (h : connectionResidual Γ dΓ₁ dΓ₂ b db₁ db₂ S dS₁ dS₂ = 0)
    (l k : Fin 2) :
    dΓ₁ l 1 k - dΓ₂ l 0 k +
      (∑ m : Fin 2, (Γ m 1 k * Γ l 0 m - Γ m 0 k * Γ l 1 m)) =
    b 1 k * S l 0 - b 0 k * S l 1 := by
  have hh := congrFun (congrFun h l.castSucc) k.castSucc
  fin_cases l <;> fin_cases k <;>
    simp [connectionResidual, matProd, frameConnection, Fin.sum_univ_succ] at hh ⊢ <;>
    nlinarith only [hh]

-- CUR-T-13.2: lower-left block gives the Codazzi equation.
theorem t13_2_codazzi_coeff
    (Γ dΓ₁ dΓ₂ : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (b db₁ db₂ S dS₁ dS₂ : Fin 2 → Fin 2 → ℝ)
    (h : connectionResidual Γ dΓ₁ dΓ₂ b db₁ db₂ S dS₁ dS₂ = 0)
    (hsym : ∀ m, Γ m 0 1 = Γ m 1 0) (k : Fin 2) :
    db₁ 1 k - (∑ m : Fin 2, (Γ m 0 1 * b m k + Γ m 0 k * b 1 m)) =
    db₂ 0 k - (∑ m : Fin 2, (Γ m 1 0 * b m k + Γ m 1 k * b 0 m)) := by
  have hh := congrFun (congrFun h (2 : Fin 3)) k.castSucc
  have h0 := hsym 0
  have h1 := hsym 1
  fin_cases k <;>
    simp [connectionResidual,matProd,frameConnection,Fin.sum_univ_succ,h0,h1] at hh ⊢ <;>
    nlinarith only [hh]

-- CUR-P-8.2: coordinate change of the Gram bilinear form in two dimensions.
theorem gram_change_entries (u v : V3) (a b c d : ℝ) :
    gram (a • u+c • v) (b • u+d • v) =
      (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ).transpose *
        gram u v * (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
      dot_add_left, dot_add_right, dot_smul_left, dot_smul_right] <;> ring

-- CUR-P-11.2: second derivative terms in tangent directions have zero
-- normal component, giving the second-form coordinate law at the point.
theorem p11_2_normal_change (n u v U W Z : V3) (a b c d e f : ℝ)
    (hu : dot u n = 0) (hv : dot v n = 0) :
    dot ((a*b) • U + (a*d+b*c) • W + (c*d) • Z + e • u + f • v) n =
      a*b*dot U n + (a*d+b*c)*dot W n + c*d*dot Z n := by
  simp [dot_add_left, dot_smul_left, hu, hv] <;> ring

-- CUR-P-12.7: both negative-curvature lines at a diagonalized point.
theorem p12_7_two_lines (k l a b : ℝ) (h : k*l < 0) :
    k*a^2+l*b^2=0 ↔
      b = Real.sqrt (-k/l)*a ∨ b = -Real.sqrt (-k/l)*a := by
  have hl : l ≠ 0 := by
    intro hz
    simp [hz] at h
  have hr : 0 < -k/l := by
    rcases (mul_neg_iff.mp h) with h' | h'
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos h'.1) h'.2
    · exact div_pos (neg_pos.mpr h'.1) h'.2
  have hs : (Real.sqrt (-k/l))^2 = -k/l := Real.sq_sqrt hr.le
  have hmul : l*(Real.sqrt (-k/l))^2 = -k := by
    rw [hs]
    field_simp
  constructor
  · intro he
    have hsq : l*(b^2-(Real.sqrt (-k/l)*a)^2)=0 := by
      calc
        l*(b^2-(Real.sqrt (-k/l)*a)^2) =
            l*b^2-(l*(Real.sqrt (-k/l))^2)*a^2 := by ring
        _ = 0 := by rw [hmul]; linarith
    have hz : b^2-(Real.sqrt (-k/l)*a)^2=0 := (mul_eq_zero.mp hsq).resolve_left hl
    have hfac : (b-Real.sqrt (-k/l)*a)*(b+Real.sqrt (-k/l)*a)=0 := by
      nlinarith [hz]
    rcases mul_eq_zero.mp hfac with heq | heq
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;>
      calc
        _ = k*a^2 + (l*(Real.sqrt (-k/l))^2)*a^2 := by ring
        _ = 0 := by rw [hmul]; ring

-- CUR-P-12.7: the rank-one and zero quadratic forms.
theorem p12_7_rank_one (k a b : ℝ) (hk : k ≠ 0) :
    k*a^2+(0:ℝ)*b^2=0 ↔ a=0 := by
  constructor
  · intro h
    have h' : k*a^2=0 := by simpa using h
    have hz := (mul_eq_zero.mp h').resolve_left hk
    nlinarith only [hz]
  · rintro rfl
    simp


/-! Local inverses of actual smooth scalar projections. Use the C∞ index
rather than the analytic index ω. The open domain is allowed to contain
endpoints of the original parameter interval. -/

-- CUR-P-1.4: local graph coordinates for an actual smooth curve.
theorem p1_4_open_graph {n : ℕ} (γ : ℝ → V n) (U : Set ℝ) (t : ℝ)
    (hU : IsOpen U) (ht : t ∈ U) (hγ : ContDiffOn ℝ ∞ γ U)
    (hv : deriv γ t ≠ 0) :
    ∃ (j : Fin n) (W B : Set ℝ) (h : ℝ → ℝ),
      IsOpen W ∧ t ∈ W ∧ W ⊆ U ∧ IsOpen B ∧
      (∀ s ∈ W, γ s j ∈ B ∧ h (γ s j) = s) ∧
      (∀ y ∈ B, h y ∈ W ∧ γ (h y) j = y) ∧
      ContDiffOn ℝ ∞ h B ∧ ContDiffOn ℝ ∞ (γ ∘ h) B := by
  classical
  have hγt : ContDiffAt ℝ ∞ γ t := hγ.contDiffAt (hU.mem_nhds ht)
  have hγd := hγt.differentiableAt (by simp)
  have hcoord : ∃ j : Fin n, deriv γ t j ≠ 0 := by
    by_contra! h
    apply hv
    funext j
    exact h j
  obtain ⟨j,hj⟩ := hcoord
  let f : ℝ → ℝ := fun s => γ s j
  have hf : ContDiffOn ℝ ∞ f U := (contDiffOn_pi.mp hγ) j
  have hft : ContDiffAt ℝ ∞ f t := hf.contDiffAt (hU.mem_nhds ht)
  have hdf : HasDerivAt f (deriv γ t j) t :=
    (hasDerivAt_pi.mp hγd.hasDerivAt) j
  let A : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv γ t j) hj)
  have hA : HasFDerivAt f (A : ℝ →L[ℝ] ℝ) t := hdf.hasFDerivAt_equiv hj
  let e := hft.toOpenPartialHomeomorph f hA (by simp)
  have he : (e : ℝ → ℝ) = f := rfl
  have htE : t ∈ e.source := hft.mem_toOpenPartialHomeomorph_source hA (by simp)
  have hdcont : ContinuousOn (deriv f) U :=
    hf.continuousOn_deriv_of_isOpen hU (by simp)
  let W : Set ℝ := (U ∩ (deriv f) ⁻¹' ({0} : Set ℝ)ᶜ) ∩ e.source
  have hW : IsOpen W := (hdcont.isOpen_inter_preimage hU
    isClosed_singleton.isOpen_compl).inter e.open_source
  have htW : t ∈ W := ⟨⟨ht, by simpa [hdf.deriv] using hj⟩, htE⟩
  let B : Set ℝ := e.target ∩ e.symm ⁻¹' W
  have hB : IsOpen B := e.continuousOn_symm.isOpen_inter_preimage e.open_target hW
  have hleft : ∀ s ∈ W, f s ∈ B ∧ e.symm (f s) = s := by
    intro s hs
    have hse : s ∈ e.source := hs.2
    have hl : e.symm (f s) = s := by rw [← he]; exact e.left_inv hse
    refine ⟨⟨?_, ?_⟩, hl⟩
    · rw [← he]; exact e.map_source hse
    · change e.symm (f s) ∈ W
      rw [hl]
      exact hs
  have hright : ∀ y ∈ B, e.symm y ∈ W ∧ f (e.symm y) = y := by
    intro y hy
    refine ⟨hy.2, ?_⟩
    rw [← he]
    exact e.right_inv hy.1
  have hinv : ContDiffOn ℝ ∞ e.symm B := by
    intro y hy
    have hys : e.symm y ∈ W := hy.2
    have hyU : e.symm y ∈ U := hys.1.1
    have hfy : ContDiffAt ℝ ∞ f (e.symm y) :=
      hf.contDiffAt (hU.mem_nhds hyU)
    have hne : deriv f (e.symm y) ≠ 0 := by
      simpa using hys.1.2
    have hder : HasDerivAt f (deriv f (e.symm y)) (e.symm y) :=
      (hfy.differentiableAt (by simp)).hasDerivAt
    have hderE : HasDerivAt e (deriv f (e.symm y)) (e.symm y) := by
      rw [he]; exact hder
    have hfyE : ContDiffAt ℝ ∞ e (e.symm y) := by rw [he]; exact hfy
    exact (e.contDiffAt_symm_deriv hne hy.1 hderE hfyE).contDiffWithinAt
  refine ⟨j,W,B,e.symm,hW,htW,fun s hs => hs.1.1,hB,
    hleft,hright,hinv,?_⟩
  exact hγ.comp hinv (fun y hy => (hright y hy).1.1.1)

-- Restrict the open graph theorem to the manuscript's actual interval.
-- The conclusion gives a relative-open neighborhood, continuous
-- two-sided inverse onto the image, and a smooth graph near every image point.
theorem p1_6_local_inverse {n : ℕ} (I : Set ℝ) (γ : ℝ → V n)
    (hγ : RegularCurve I γ) (t : ℝ) (ht : t ∈ I) :
    ∃ (j : Fin n) (W B : Set ℝ) (h : ℝ → ℝ),
      IsOpen W ∧ t ∈ W ∧ IsOpen B ∧
      ContinuousOn γ (I ∩ W) ∧ InjOn γ (I ∩ W) ∧
      ContinuousOn (fun x : V n => h (x j)) (γ '' (I ∩ W)) ∧
      (∀ s ∈ I ∩ W, γ s j ∈ B ∧ h (γ s j) = s) ∧
      (∀ x ∈ γ '' (I ∩ W), γ (h (x j)) = x) ∧
      ContDiffOn ℝ ∞ (γ ∘ h) B ∧
      (∀ y ∈ B, γ (h y) j = y) := by
  obtain ⟨U,hU,htU,hs⟩ := hγ.1.2.2 t ht
  obtain ⟨j,W,B,h,hW,htW,hWU,hB,hl,hr,hsm,hgraph⟩ :=
    p1_4_open_graph γ U t hU htU hs (hγ.2 t ht)
  have hcont : ContinuousOn γ (I ∩ W) :=
    hs.continuousOn.mono (fun s hs => hWU hs.2)
  have hproj : Continuous (fun x : V n => x j) := continuous_apply j
  have hinv : ContinuousOn (fun x : V n => h (x j)) (γ '' (I ∩ W)) :=
    hsm.continuousOn.comp hproj.continuousOn (by
      rintro x ⟨s,hs,rfl⟩
      exact (hl s hs.2).1)
  refine ⟨j,W,B,h,hW,htW,hB,hcont,?_,hinv,?_,?_,hgraph,
    fun y hy => (hr y hy).2⟩
  · intro a ha b hb hab
    have he := congrArg (fun x : V n => h (x j)) hab
    simpa [(hl a ha.2).2,(hl b hb.2).2] using he
  · exact fun s hs => hl s hs.2
  · rintro x ⟨s,hs,rfl⟩
    rw [(hl s hs.2).2]

/-! Arc-length integral identities. These do not assume that the polygonal
supremum equals the integral; that theorem remains an independent obligation. -/

theorem enorm_continuous {n : ℕ} : Continuous (enorm : V n → ℝ) := by
  unfold enorm sqnorm dot
  fun_prop

theorem speedIntegral_add {n : ℕ} (γ : ℝ → V n) (a c b : ℝ)
    (hd : Continuous (deriv γ)) :
    speedIntegral γ a c + speedIntegral γ c b = speedIntegral γ a b := by
  unfold speedIntegral
  have hc := enorm_continuous.comp hd
  exact intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a c) (hc.intervalIntegrable c b)

def arcLengthParameter {n : ℕ} (γ : ℝ → V n) (t₀ : ℝ) (t : ℝ) : ℝ :=
  speedIntegral γ t₀ t

-- CUR-T-2.3: actual arc-length parameter derivative and strict monotonicity
-- for a globally C¹ regular curve. Smooth inverse and interval restriction
-- are handled separately.
theorem t2_3_arc_parameter {n : ℕ} (γ : ℝ → V n) (t₀ : ℝ)
    (hd : Continuous (deriv γ)) (hv : ∀ t, deriv γ t ≠ 0) :
    (∀ t, HasDerivAt (arcLengthParameter γ t₀) (enorm (deriv γ t)) t) ∧
      StrictMono (arcLengthParameter γ t₀) := by
  have hs : ∀ t, HasDerivAt (arcLengthParameter γ t₀) (enorm (deriv γ t)) t := by
    intro t
    exact continuous_primitive_derivative
      (fun x => enorm (deriv γ x)) (enorm_continuous.comp hd) t₀ t
  refine ⟨hs, strictMono_of_deriv_pos ?_⟩
  intro t
  rw [(hs t).deriv]
  exact enorm_pos (hv t)

theorem t2_3_unit_parameter_unique (φ : ℝ → ℝ) (s₀ : ℝ)
    (hd : Differentiable ℝ φ)
    (hpos : ∀ s, 0 < deriv φ s) (hunit : ∀ s, |deriv φ s| = 1) :
    ∀ s, φ s = s + (φ s₀ - s₀) := by
  have hz : ∀ s, deriv φ s = 1 := by
    intro s
    simpa [abs_of_pos (hpos s)] using hunit s
  have h : ∀ s, HasDerivAt (fun t => φ t - t) 0 s := by
    intro s
    have hd' := (hd s).hasDerivAt.sub (hasDerivAt_id s)
    rw [hz s, sub_self] at hd'
    exact hd'
  intro s
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (h t).differentiableAt) (fun t => (h t).deriv) s s₀
  linarith

-- CUR-P-2.9: exact shift of the primitive of a continuous periodic speed.
theorem periodic_primitive_shift (f : ℝ → ℝ) (hf : Continuous f)
    (P t : ℝ) (hP : Function.Periodic f P) :
    (∫ x in (0:ℝ)..(t+P), f x) =
      (∫ x in (0:ℝ)..t, f x) + ∫ x in (0:ℝ)..P, f x := by
  have hshift : (∫ x in (0:ℝ)..t, f x) = ∫ x in P..(t+P), f x := by
    calc
      (∫ x in (0:ℝ)..t, f x) = ∫ x in (0:ℝ)..t, f (x+P) := by
        congr 1
        funext x
        exact (hP x).symm
      _ = ∫ x in P..(t+P), f x := by
        simpa using intervalIntegral.integral_comp_add_right f P
  rw [hshift]
  calc
    _ = (∫ x in (0:ℝ)..P, f x) + ∫ x in P..(t+P), f x :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 P)
        (hf.intervalIntegrable (μ := MeasureTheory.volume) P (t+P))).symm
    _ = _ := add_comm _ _

-- CUR-P-2.11: finite telescoping of the actual speed integrals.
-- No statement about the polygonal supremum is inferred from this alone.
theorem speedIntegral_telescoping {n : ℕ} (γ : ℝ → V n)
    (t : ℕ → ℝ) (m : ℕ) (hc : Continuous (deriv γ)) :
    ∑ j ∈ Finset.range m, speedIntegral γ (t j) (t (j+1)) =
      speedIntegral γ (t 0) (t m) := by
  induction m with
  | zero => simp [speedIntegral]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    exact speedIntegral_add γ (t 0) (t m) (t (m+1)) hc

-- CUR-C-3.10: the closing tangent-angle condition forces the total
-- curvature integral to be an integral multiple of 2π.
theorem c3_10_angle (k : ℝ → ℝ) (L θ₀ : ℝ)
    (hclose : angleVector (tangentAngle k 0 θ₀ L) = angleVector θ₀) :
    ∃ m : ℤ, (∫ s in (0:ℝ)..L, k s) = (m : ℝ)*(2*Real.pi) := by
  have hc := congrFun hclose (0 : Fin 2)
  have hs := congrFun hclose (1 : Fin 2)
  change Real.cos (tangentAngle k 0 θ₀ L) = Real.cos θ₀ at hc
  change Real.sin (tangentAngle k 0 θ₀ L) = Real.sin θ₀ at hs
  have hcos : Real.cos (tangentAngle k 0 θ₀ L - θ₀) = 1 := by
    rw [Real.cos_sub,hc,hs]
    nlinarith [Real.sin_sq_add_cos_sq θ₀]
  obtain ⟨m,hm⟩ := (Real.cos_eq_one_iff _).mp hcos
  refine ⟨m,?_⟩
  unfold tangentAngle at hm
  linarith

/-! Genuine geometric definitions: extend the pointwise shape operator to
the tangent submodule when its range is known. This bridge makes the
ambient derivative and the manuscript's tangent operator distinct. -/

-- CUR-P-10.12: conjugation of the derivative of the normal under a rigid
-- motion, using actual differentiable ambient extensions.
theorem p10_12_conjugate (Q : V3 ≃L[ℝ] V3) (b p : V3)
    (n nt : V3 → V3) (hn : DifferentiableAt ℝ n p)
    (hnt : DifferentiableAt ℝ nt (Q p+b))
    (heq : (fun x => nt (Q x+b)) =ᶠ[𝓝 p] (fun x => Q (n x))) :
    ∀ v : V3, fderiv ℝ nt (Q p+b) (Q v) = Q (fderiv ℝ n p v) := by
  have hQ : HasFDerivAt (fun x => Q x+b) (Q : V3 →L[ℝ] V3) p :=
    (Q : V3 →L[ℝ] V3).hasFDerivAt.add_const b
  have hleft := hnt.hasFDerivAt.comp p hQ
  have hright := (Q : V3 →L[ℝ] V3).hasFDerivAt.comp p hn.hasFDerivAt
  have h := hleft.unique (hright.congr_of_eventuallyEq heq)
  intro v
  exact congrArg (fun F : V3 →L[ℝ] V3 => F v) h

-- CUR-P-8.6: equality of all bilinear evaluations is equivalent to
-- equality of their coordinate matrices, not just equality on a basis
-- assumed in advance.
def evalBilinear (G : Matrix (Fin 2) (Fin 2) ℝ) (a b : V2) : ℝ :=
  ∑ i, ∑ j, a i * G i j * b j

theorem bilinear_matrix_eq_iff (G H : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ a b : V2, evalBilinear G a b = evalBilinear H a b) ↔ G = H := by
  constructor
  · intro h
    ext i j
    let e : Fin 2 → V2 := fun k l => if k=l then 1 else 0
    have he := h (e i) (e j)
    fin_cases i <;> fin_cases j <;>
      simpa [evalBilinear,e,Fin.sum_univ_succ] using he
  · rintro rfl
    exact fun _ _ => rfl

theorem bilinear_matrix_change (G P : Matrix (Fin 2) (Fin 2) ℝ) (a b : V2) :
    evalBilinear (P.transpose * G * P) a b =
      evalBilinear G (P.mulVec a) (P.mulVec b) := by
  simp [evalBilinear,Matrix.mul_apply,Matrix.mulVec,Matrix.transpose_apply,
    dotProduct,Fin.sum_univ_succ] <;> ring

theorem p8_6_isometry_matrix (G H P : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ a b : V2, evalBilinear G a b =
      evalBilinear H (P.mulVec a) (P.mulVec b)) ↔
      G = P.transpose * H * P := by
  rw [← bilinear_matrix_eq_iff]
  simp only [bilinear_matrix_change]

-- CUR-P-8.12: compactness argument for continuous positive quadratic forms.
-- The unit-sphere compactness and homogeneity are encoded by the actual
-- norm of the finite-dimensional domain.
theorem uniform_quadratic_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : Set V2) (hC : IsCompact C) (hCn : C.Nonempty)
    (Q : V2 → E → ℝ) (hQ : Continuous (Function.uncurry Q))
    (hpos : ∀ x ∈ C, ∀ a, a ≠ 0 → 0 < Q x a)
    (hhom : ∀ x a (r : ℝ), Q x (r • a) = r^2 * Q x a)
    (hE : (Metric.sphere (0:E) 1).Nonempty) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      ∀ x ∈ C, ∀ a, m*‖a‖^2 ≤ Q x a ∧ Q x a ≤ M*‖a‖^2 := by
  let S := C ×ˢ Metric.sphere (0:E) 1
  have hS : IsCompact S := hC.prod (isCompact_sphere _ _)
  have hSn : S.Nonempty := hCn.prod hE
  obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn hSn hQ.continuousOn
  obtain ⟨q,hq,hmax⟩ := hS.exists_isMaxOn hSn hQ.continuousOn
  have hp1 : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp.2
  have hp0 : p.2 ≠ 0 := by
    intro hz
    simp [hz] at hp1
  let m := Q p.1 p.2
  let M := Q q.1 q.2
  have hm : 0 < m := hpos p.1 hp.1 p.2 hp0
  have hmM : m ≤ M := hmin hq
  refine ⟨m,M,hm,hmM,?_⟩
  intro x hx a
  by_cases ha : a = 0
  · subst a
    have hz := hhom x (0:E) 0
    simp at hz
    simp [hz]
  · have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let u := ‖a‖⁻¹ • a
    have hu : ‖u‖ = 1 := by
      simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos hn,hn.ne']
    have hxu : (x,u) ∈ S := ⟨hx,by simpa [Metric.mem_sphere,dist_zero_right] using hu⟩
    have hlo : m ≤ Q x u := hmin hxu
    have hhi : Q x u ≤ M := hmax hxu
    have hscale : ‖a‖ • u = a := by
      simp [u,smul_smul,hn.ne']
    have hqa : Q x a = ‖a‖^2*Q x u := by
      rw [← hhom x u ‖a‖,hscale]
    rw [hqa]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hlo (sq_nonneg ‖a‖)],
      by nlinarith [mul_le_mul_of_nonneg_left hhi (sq_nonneg ‖a‖)]⟩

/-! Intrinsic distance definition, with explicit finite path partitions.
We do not define it using the ambient Euclidean distance. -/

-- CUR-D-15.11
structure PiecewiseSmoothPath (S : Set V3) (p q : V3) where
  γ : ℝ → V3
  start : γ 0 = p
  finish : γ 1 = q
  stays : MapsTo γ (Icc 0 1) S
  continuous : ContinuousOn γ (Icc 0 1)
  parts : Partition 0 1
  smoothPieces : ∀ j : Fin parts.m, ContDiffOn ℝ 1 γ
    (Icc (parts.t j.castSucc) (parts.t j.succ))

def intrinsicDistance (S : Set V3) (p q : V3) : ℝ≥0∞ :=
  sInf (Set.range (fun c : PiecewiseSmoothPath S p q => curveLength c.γ 0 1))

-- CUR-P-15.12: the ambient chord is a lower bound for the actual
-- extended intrinsic path infimum, even if there is no admissible path.
theorem p15_12_intrinsic_lower (S : Set V3) (p q : V3) :
    ENNReal.ofReal (enorm (q-p)) ≤ intrinsicDistance S p q := by
  unfold intrinsicDistance
  apply le_sInf
  rintro x ⟨c,rfl⟩
  have h := p2_7_chord c.γ (a:=0) (b:=1) (by norm_num)
  simpa [c.start,c.finish] using h

-- CUR-P-15.9: a differentiable real length functional has zero derivative
-- at a local minimum. The geometric first-variation identity is a
-- distinct missing proof, not a hypothesis hidden in this theorem.
theorem p15_9_stationary_scalar (L : ℝ → ℝ) (t d : ℝ)
    (hmin : IsLocalMin L t) (hd : HasDerivAt L d t) : d = 0 := by
  rw [← hd.deriv]
  exact hmin.deriv_eq_zero


/-! Unit normals and moving frames: derive frame differentiation from
actual derivatives and orthonormality, rather than postulating the three
Frenet equations as the definition of a curve. -/

theorem enorm_smul {n : ℕ} (a : ℝ) (v : V n) :
    enorm (a • v) = |a| * enorm v := by
  unfold enorm sqnorm
  rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← pow_two,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

theorem hasDerivAt_enorm {n : ℕ} {x : ℝ → V n} {v : V n} {t : ℝ}
    (hx : HasDerivAt x v t) (hn : x t ≠ 0) :
    HasDerivAt (fun s => enorm (x s)) (dot v (x t) / enorm (x t)) t := by
  have hq : sqnorm (x t) ≠ 0 :=
    fun h => hn ((sqnorm_eq_zero_iff _).mp h)
  have h := (hasDerivAt_sqnorm hx).sqrt hq
  change HasDerivAt (fun s => enorm (x s))
    ((2*dot v (x t))/(2*enorm (x t))) t at h
  apply h.congr_deriv
  have hp := (enorm_pos hn).ne'
  field_simp [hp] <;> ring

theorem normalizing_unit {n : ℕ} (v : V n) (hv : v ≠ 0) :
    sqnorm ((enorm v)⁻¹ • v) = 1 := by
  have hp := (enorm_pos hv).ne'
  unfold sqnorm
  rw [dot_smul_left,dot_smul_right]
  change (enorm v)⁻¹ * ((enorm v)⁻¹ * sqnorm v) = 1
  rw [← enorm_sq]
  field_simp [hp]

-- CUR-P-4.7: curvature invariance, including parameter reversal.
theorem p4_7_curvature (v a : V3) (p q : ℝ) (hp : p ≠ 0) :
    spatialCurvature (p • v) (p^2 • a + q • v) =
      spatialCurvature v a := by
  unfold spatialCurvature
  rw [cross_reparam, enorm_smul, enorm_smul, abs_pow, mul_pow]
  by_cases hz : enorm v = 0
  · simp [hz]
  · field_simp [hz, abs_ne_zero.mpr hp] <;> ring

-- CUR-P-3.7: actual sign change of signed curvature in the chain-rule jets.
theorem p3_7_signed_reparam (v a : V2) (p q : ℝ) (hp : p ≠ 0) :
    planeCurvature (p • v) (p^2 • a + q • v) =
      (p / |p|) * planeCurvature v a := by
  unfold planeCurvature
  rw [p3_7_det, enorm_smul, mul_pow]
  by_cases hz : enorm v = 0
  · simp [hz]
  · rcases lt_or_gt_of_ne hp with hn | hp'
    · rw [abs_of_neg hn]
      field_simp [hp,hz] <;> ring
    · rw [abs_of_pos hp']
      field_simp [hp,hz] <;> ring

theorem cross_cross_right (x y z : V3) :
    cross (cross x y) z = dot x z • y - dot y z • x := by
  funext i
  fin_cases i <;> simp [cross,dot3] <;> ring

theorem orthogonal_frame_unique_zero (T N w : V3)
    (hT : sqnorm T = 1) (hN : sqnorm N = 1) (hTN : dot T N = 0)
    (hwT : dot w T = 0) (hwN : dot w N = 0)
    (hwB : dot w (cross T N) = 0) : w = 0 := by
  have hB : sqnorm (cross T N) = 1 := by
    rw [lagrange_identity,hT,hN,hTN]
    norm_num
  have hc : cross (cross T N) w = 0 := by
    rw [cross_cross_right,dot_comm T w,dot_comm N w,hwT,hwN]
    simp
  have h := lagrange_identity (cross T N) w
  rw [hc,hB,dot_comm (cross T N) w,hwB] at h
  have hz : sqnorm (0:V3) = 0 := by simp [sqnorm,dot]
  rw [hz] at h
  apply (sqnorm_eq_zero_iff w).mp
  linarith

theorem dot_sub_left {n : ℕ} (x y z : V n) :
    dot (x-y) z = dot x z - dot y z := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (x i-y i)*z i = _
  ring

theorem frame_decomposition (T N v : V3)
    (hT : sqnorm T = 1) (hN : sqnorm N = 1) (hTN : dot T N = 0) :
    v = dot v T • T + dot v N • N + dot v (cross T N) • cross T N := by
  let B := cross T N
  have hB : sqnorm B = 1 := by
    dsimp [B]
    rw [lagrange_identity,hT,hN,hTN]
    norm_num
  have hBT : dot B T = 0 := cross_left_orthogonal T N
  have hBN : dot B N = 0 := cross_right_orthogonal T N
  have hTB : dot T B = 0 := by rwa [dot_comm]
  have hNB : dot N B = 0 := by rwa [dot_comm]
  have hNT : dot N T = 0 := by rwa [dot_comm]
  let w := v-(dot v T • T + dot v N • N + dot v B • B)
  have hwT : dot w T = 0 := by
    dsimp [w]
    simp only [dot_sub_left,dot_add_left,dot_smul_left,hNT,hBT]
    change dot v T-(dot v T*sqnorm T+dot v N*0+dot v B*0)=0
    rw [hT]
    ring
  have hwN : dot w N = 0 := by
    dsimp [w]
    simp only [dot_sub_left,dot_add_left,dot_smul_left,hTN,hBN]
    change dot v N-(dot v T*0+dot v N*sqnorm N+dot v B*0)=0
    rw [hN]
    ring
  have hwB : dot w B = 0 := by
    dsimp [w]
    simp only [dot_sub_left,dot_add_left,dot_smul_left,hTB,hNB]
    change dot v B-(dot v T*0+dot v N*0+dot v B*sqnorm B)=0
    rw [hB]
    ring
  exact sub_eq_zero.mp (orthogonal_frame_unique_zero T N w hT hN hTN hwT hwN hwB)

-- CUR-T-5.1: Frenet equations at a point of an actual differentiable
-- orthonormal tangent/principal-normal pair. τ is defined by the binormal
-- derivative, as in the manuscript.
theorem t5_1_actual_frame
    (T N : ℝ → V3) (t k : ℝ) (w : V3)
    (hdT : HasDerivAt T (k • N t) t) (hdN : HasDerivAt N w t)
    (hT : ∀ᶠ s in 𝓝 t, sqnorm (T s) = 1)
    (hN : ∀ᶠ s in 𝓝 t, sqnorm (N s) = 1)
    (hTN : ∀ᶠ s in 𝓝 t, dot (T s) (N s) = 0) :
    let B : ℝ → V3 := fun s => cross (T s) (N s)
    let τ := torsionFromFrame (deriv B t) (N t)
    HasDerivAt N ((-k) • T t + τ • B t) t ∧
      HasDerivAt B ((-τ) • N t) t := by
  dsimp only
  let B : ℝ → V3 := fun s => cross (T s) (N s)
  let z : V3 := cross (k • N t) (N t) + cross (T t) w
  have hdB : HasDerivAt B z t := hasDerivAt_cross hdT hdN
  have hT0 := hT.self_of_nhds
  have hN0 := hN.self_of_nhds
  have hTN0 := hTN.self_of_nhds
  have hwt : dot w (T t) = -k := by
    have h := (hasDerivAt_dot hdT hdN).unique
      ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hTN)
    rw [dot_smul_left,show dot (N t) (N t) = 1 from hN0,
      dot_comm (T t) w] at h
    linarith
  have hwn : dot w (N t) = 0 := by
    have h := (hasDerivAt_sqnorm hdN).unique
      ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq hN)
    linarith
  have hBn : ∀ s, dot (B s) (N s) = 0 :=
    fun s => cross_right_orthogonal (T s) (N s)
  have hBt : ∀ s, dot (B s) (T s) = 0 :=
    fun s => cross_left_orthogonal (T s) (N s)
  have hB : ∀ᶠ s in 𝓝 t, sqnorm (B s) = 1 := by
    filter_upwards [hT,hN,hTN] with s hs hn htn
    dsimp [B]
    rw [lagrange_identity,hs,hn,htn]
    norm_num
  have hzt : dot z (T t) = 0 := by
    have h := (hasDerivAt_dot hdB hdT).unique
      ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hBt))
    rw [dot_smul_right,hBn t] at h
    linarith
  have hzz : dot z (B t) = 0 := by
    have h := (hasDerivAt_sqnorm hdB).unique
      ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq hB)
    linarith
  have hzw : dot z (N t) = -dot w (B t) := by
    have h := (hasDerivAt_dot hdB hdN).unique
      ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hBn))
    rw [dot_comm (B t) w] at h
    linarith
  have hw := frame_decomposition (T t) (N t) w hT0 hN0 hTN0
  have hz := frame_decomposition (T t) (N t) z hT0 hN0 hTN0
  change w = dot w (T t) • T t + dot w (N t) • N t + dot w (B t) • B t at hw
  change z = dot z (T t) • T t + dot z (N t) • N t + dot z (B t) • B t at hz
  rw [hwt,hwn,zero_smul,add_zero] at hw
  simp only [hzt,hzz,zero_smul,zero_add,add_zero] at hz
  change HasDerivAt N ((-k) • T t +
      torsionFromFrame (deriv B t) (N t) • B t) t ∧
    HasDerivAt B ((-torsionFromFrame (deriv B t) (N t)) • N t) t
  rw [hdB.deriv]
  unfold torsionFromFrame
  refine ⟨hdN.congr_deriv ?_,hdB.congr_deriv ?_⟩
  · rw [hzw,neg_neg]
    exact hw
  · simpa using hz

-- CUR-P-4.3, forward implication on a connected open interval, using the
-- actual Frenet derivative of the binormal.
theorem p4_3_plane_of_zero_torsion (I : Set ℝ) (hI : IsOpen I)
    (hconn : IsPreconnected I) (α T B : ℝ → V3) (s₀ : ℝ)
    (hs₀ : s₀ ∈ I)
    (hdα : ∀ s ∈ I, HasDerivAt α (T s) s)
    (hdB : ∀ s ∈ I, HasDerivAt B 0 s)
    (hB : ∀ s ∈ I, sqnorm (B s) = 1)
    (hTB : ∀ s ∈ I, dot (T s) (B s) = 0) :
    ∃ (b : V3) (c : ℝ), sqnorm b = 1 ∧
      ∀ s ∈ I, dot (α s) b = c := by
  have hb : ∀ s ∈ I, B s = B s₀ := by
    intro s hs
    exact hI.is_const_of_deriv_eq_zero hconn (f := B)
      (fun t ht => (hdB t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hdB t ht).deriv) hs hs₀
  have hzero : ∀ s ∈ I, HasDerivAt (fun t => dot (α t) (B s₀)) 0 s := by
    intro s hs
    have h := hasDerivAt_dot (hdα s hs) (hasDerivAt_const s (B s₀))
    have ht : dot (T s) (B s₀) = 0 := by rw [← hb s hs]; exact hTB s hs
    have hz : dot (α s) (0:V3) = 0 := by simp [dot]
    simpa [ht,hz] using h
  refine ⟨B s₀,dot (α s₀) (B s₀),hB s₀ hs₀,?_⟩
  intro s hs
  exact hI.is_const_of_deriv_eq_zero hconn (f := fun t => dot (α t) (B s₀))
    (fun t ht => (hzero t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hzero t ht).deriv) hs hs₀


/-! Smooth moving frames: differentiate the frame equations and apply
symmetry of the actual second Fréchet derivative. This closes the analytic
mixed-derivative bridge to the coefficient compatibility lemma. -/

def coordinateBasis (i : Fin 2) : V2 := fun j => if j=i then 1 else 0

def coordinateDerivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V2 → F) (i : Fin 2) (x : V2) : F :=
  fderiv ℝ f x (coordinateBasis i)

theorem hasDerivAt_affine_line (x a : V2) :
    HasDerivAt (fun t : ℝ => x+t • a) a 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const a).const_add x

theorem hasDerivAt_direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V2 → F) (i : Fin 2) (x : V2) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x+t • coordinateBasis i)) (coordinateDerivative f i x) 0 := by
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hasDerivAt_affine_line x (coordinateBasis i)) (by simp)

theorem mixed_partial_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V2 → F) (i j : Fin 2) (x : V2) (hf : ContDiffAt ℝ 2 f x) :
    coordinateDerivative (coordinateDerivative f j) i x = coordinateDerivative (coordinateDerivative f i) j x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hder (k l : Fin 2) : coordinateDerivative (coordinateDerivative f l) k x =
      fderiv ℝ (fderiv ℝ f) x (coordinateBasis k) (coordinateBasis l) := by
    have h := (hasDerivAt_direction (fderiv ℝ f) k x hd).clm_apply
      (hasDerivAt_const (0:ℝ) (coordinateBasis l))
    have hdiff : DifferentiableAt ℝ (coordinateDerivative f l) x :=
      ((hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
    have h' := hasDerivAt_direction (coordinateDerivative f l) k x hdiff
    have h'' := h'.unique h
    simpa [coordinateDerivative] using h''
  rw [hder,hder]
  exact (hf.isSymmSndFDerivAt (by
    rw [minSmoothness, if_pos (show IsRCLikeNormedField ℝ from inferInstance)])).eq _ _

theorem partial_matProd (F A : V2 → Mat3) (i : Fin 2) (x : V2)
    (hF : DifferentiableAt ℝ F x) (hA : DifferentiableAt ℝ A x) :
    coordinateDerivative (fun y => matProd (F y) (A y)) i x =
      matProd (coordinateDerivative F i x) (A x) + matProd (F x) (coordinateDerivative A i x) := by
  have hF' := hasDerivAt_direction F i x hF
  have hA' := hasDerivAt_direction A i x hA
  have hProd : DifferentiableAt ℝ (fun y => matProd (F y) (A y)) x := by
    unfold matProd
    fun_prop
  have hleft := hasDerivAt_direction (fun y => matProd (F y) (A y)) i x hProd
  funext l k
  have hright := hasDerivAt_frameProduct
    (hasDerivAt_pi.mp hF' |> fun h a b => (hasDerivAt_pi.mp (h a)) b)
    (hasDerivAt_pi.mp hA' |> fun h a b => (hasDerivAt_pi.mp (h a)) b) l k
  have hl := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hleft) l)) k
  simpa using hl.unique hright

-- CUR-T-13.2: frame compatibility follows from actual C² mixed derivatives
-- and the first-order moving-frame equations on a neighborhood.
theorem frameCompatibility_of_derivatives
    (F U V : V2 → Mat3) (x : V2)
    (hF : ContDiffAt ℝ 2 F x)
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x)
    (hinj : Function.Injective (matProd (F x)))
    (h1 : coordinateDerivative F 0 =ᶠ[𝓝 x] fun y => matProd (F y) (U y))
    (h2 : coordinateDerivative F 1 =ᶠ[𝓝 x] fun y => matProd (F y) (V y)) :
    coordinateDerivative V 0 x-coordinateDerivative U 1 x+
      matProd (U x) (V x)-matProd (V x) (U x)=0 := by
  have hd : DifferentiableAt ℝ F x := hF.differentiableAt (by norm_num)
  have hm := mixed_partial_derivative F 0 1 x hF
  have hl : coordinateDerivative (coordinateDerivative F 1) 0 x =
      coordinateDerivative (fun y => matProd (F y) (V y)) 0 x := by
    change fderiv ℝ (coordinateDerivative F 1) x (coordinateBasis 0) = _
    rw [h2.fderiv_eq] <;> rfl
  have hr : coordinateDerivative (coordinateDerivative F 0) 1 x =
      coordinateDerivative (fun y => matProd (F y) (U y)) 1 x := by
    change fderiv ℝ (coordinateDerivative F 0) x (coordinateBasis 1) = _
    rw [h1.fderiv_eq] <;> rfl
  rw [hl,hr,partial_matProd F V 0 x hd hV,partial_matProd F U 1 x hd hU,
    h1.self_of_nhds,h2.self_of_nhds] at hm
  exact frameCompatibility (F x) (U x) (V x) (coordinateDerivative U 1 x) (coordinateDerivative V 0 x) hinj hm

/-! Local ODE uniqueness and preservation of inner products along
parallel fields. -/

-- CUR-P-15.3: actual local uniqueness of the autonomous first-order
-- system in a neighborhood of its initial value.
theorem p15_3_local_system_unique {n : ℕ} (f : V n → V n) (y₀ : V n)
    (hf : ContDiffAt ℝ 1 f y₀) (g h : ℝ → V n)
    (hg₀ : g 0 = y₀) (hh₀ : h 0 = y₀)
    (hg : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (f (g t)) t)
    (hh : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt h (f (h t)) t) :
    g =ᶠ[𝓝 (0:ℝ)] h := by
  obtain ⟨K,S,hS,hLip⟩ := hf.exists_lipschitzOnWith
  have hgc : ContinuousAt g 0 := hg.self_of_nhds.continuousAt
  have hhc : ContinuousAt h 0 := hh.self_of_nhds.continuousAt
  have hgS : ∀ᶠ t in 𝓝 (0:ℝ), g t ∈ S :=
    hgc (hg₀.symm ▸ hS)
  have hhS : ∀ᶠ t in 𝓝 (0:ℝ), h t ∈ S :=
    hhc (hh₀.symm ▸ hS)
  exact ODE_solution_unique_of_eventually
    (v := fun _ => f) (s := fun _ => S)
    (Filter.Eventually.of_forall fun _ => hLip)
    (hg.and hgS) (hh.and hhS) (hg₀.trans hh₀.symm)

-- CUR-P-13.9: actual parallel fields with normal ambient derivatives
-- preserve the metric along a connected open parameter interval.
theorem p13_9_parallel_inner_constant (I : Set ℝ) (hI : IsOpen I)
    (hconn : IsPreconnected I) (V W n : ℝ → V3) (a b : ℝ → ℝ)
    (hV : ∀ t ∈ I, HasDerivAt V (a t • n t) t)
    (hW : ∀ t ∈ I, HasDerivAt W (b t • n t) t)
    (hVn : ∀ t ∈ I, dot (n t) (V t) = 0)
    (hWn : ∀ t ∈ I, dot (n t) (W t) = 0)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    dot (V s) (W s) = dot (V t) (W t) := by
  have hz : ∀ t ∈ I, HasDerivAt (fun x => dot (V x) (W x)) 0 t := by
    intro t ht
    have h := hasDerivAt_dot (hV t ht) (hW t ht)
    rw [dot_smul_left,dot_smul_right,dot_comm (V t) (n t),hVn t ht,hWn t ht,
      mul_zero,mul_zero,add_zero] at h
    exact h
  exact hI.is_const_of_deriv_eq_zero hconn
    (f := fun t => dot (V t) (W t))
    (fun t ht => (hz t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hz t ht).deriv) hs ht


/-! Area and weighted surface integration in a single coordinate patch.
The actual change-of-variables theorem uses Lebesgue measure on the
coordinate plane. Jordan/Riemann correspondence and finite-patch gluing
remain distinct, explicitly uncompleted tasks. -/

def chartMetric (X : V2 → V3) (q : V2) : Matrix (Fin 2) (Fin 2) ℝ :=
  gram (coordinateDerivative X 0 q) (coordinateDerivative X 1 q)

def chartDensity (X : V2 → V3) (q : V2) : ℝ :=
  Real.sqrt (chartMetric X q).det

open MeasureTheory in
def chartIntegral (X : V2 → V3) (D : Set V2) (f : V3 → ℝ) : ℝ :=
  ∫ q in D, f (X q) * chartDensity X q

def chartArea (X : V2 → V3) (D : Set V2) : ℝ :=
  chartIntegral X D (fun _ => 1)

theorem coordinateBasis_single (i : Fin 2) :
    coordinateBasis i = Pi.single i 1 := by
  classical
  funext j
  by_cases h : j=i <;> simp [coordinateBasis,h,Pi.single_apply]

theorem vector2_decomposition (v : V2) :
    v = v 0 • coordinateBasis 0 + v 1 • coordinateBasis 1 := by
  funext i
  fin_cases i <;> simp [coordinateBasis]

def coordinateMatrix (A : V2 →L[ℝ] V2) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix' A.toLinearMap

theorem coordinateMatrix_entry (A : V2 →L[ℝ] V2) (i j : Fin 2) :
    coordinateMatrix A i j = A (coordinateBasis j) i := by
  rw [coordinateBasis_single]
  exact LinearMap.toMatrix'_apply _ _ _

theorem coordinateMatrix_det (A : V2 →L[ℝ] V2) :
    (coordinateMatrix A).det = A.det := by
  exact LinearMap.det_toMatrix' A.toLinearMap

theorem chartMetric_det_nonnegative (X : V2 → V3) (q : V2) :
    0 ≤ (chartMetric X q).det := by
  unfold chartMetric
  rw [p8_2_det]
  exact sqnorm_nonneg _

theorem chartMetric_change (X : V2 → V3) (φ : V2 → V2) (q : V2)
    (hX : DifferentiableAt ℝ X (φ q)) (hφ : DifferentiableAt ℝ φ q) :
    chartMetric (X ∘ φ) q =
      (coordinateMatrix (fderiv ℝ φ q)).transpose *
      chartMetric X (φ q) * coordinateMatrix (fderiv ℝ φ q) := by
  let A := coordinateMatrix (fderiv ℝ φ q)
  let u := coordinateDerivative X 0 (φ q)
  let v := coordinateDerivative X 1 (φ q)
  have hchain (j : Fin 2) :
      coordinateDerivative (X ∘ φ) j q = A 0 j • u + A 1 j • v := by
    unfold coordinateDerivative
    rw [(hX.hasFDerivAt.comp q hφ.hasFDerivAt).fderiv]
    change fderiv ℝ X (φ q) (fderiv ℝ φ q (coordinateBasis j)) = _
    have hh := vector2_decomposition (fderiv ℝ φ q (coordinateBasis j))
    rw [hh,map_add,map_smul,map_smul]
    simp only [A,coordinateMatrix_entry,u,v,coordinateDerivative]
  have hmat : A = !![A 0 0,A 0 1;A 1 0,A 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  change gram (coordinateDerivative (X ∘ φ) 0 q) (coordinateDerivative (X ∘ φ) 1 q) =
    A.transpose * gram u v * A
  rw [hchain,hchain]
  calc
    _ = (!![A 0 0,A 0 1;A 1 0,A 1 1] : Matrix (Fin 2) (Fin 2) ℝ).transpose *
        gram u v * !![A 0 0,A 0 1;A 1 0,A 1 1] :=
      gram_change_entries u v (A 0 0) (A 0 1) (A 1 0) (A 1 1)
    _ = _ := by rw [← hmat]

theorem sqrt_gram_change (G P : Matrix (Fin 2) (Fin 2) ℝ) (hG : 0 ≤ G.det) :
    Real.sqrt (P.transpose * G * P).det = |P.det| * Real.sqrt G.det := by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  rw [show P.det*G.det*P.det=P.det^2*G.det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem chartDensity_change (X : V2 → V3) (φ : V2 → V2) (q : V2)
    (hX : DifferentiableAt ℝ X (φ q)) (hφ : DifferentiableAt ℝ φ q) :
    chartDensity (X ∘ φ) q =
      |(fderiv ℝ φ q).det| * chartDensity X (φ q) := by
  unfold chartDensity
  rw [chartMetric_change X φ q hX hφ,
    sqrt_gram_change _ _ (chartMetric_det_nonnegative X (φ q)),coordinateMatrix_det]

-- CUR-T-9.3, CUR-P-9.9: actual change of variables for weighted area
-- integrals on one measurable coordinate patch.
open MeasureTheory in
theorem chartIntegral_change (X : V2 → V3) (φ : V2 → V2)
    (D : Set V2) (f : V3 → ℝ) (hD : MeasurableSet D) (hinj : InjOn φ D)
    (hφ : ∀ q ∈ D, DifferentiableAt ℝ φ q)
    (hX : ∀ q ∈ D, DifferentiableAt ℝ X (φ q)) :
    chartIntegral X (φ '' D) f = chartIntegral (X ∘ φ) D f := by
  unfold chartIntegral
  calc
    _ = ∫ q in D, |(fderiv ℝ φ q).det| • (f (X (φ q)) * chartDensity X (φ q)) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume hD
        (fun q hq => (hφ q hq).hasFDerivAt.hasFDerivWithinAt) hinj
        (fun y => f (X y)*chartDensity X y)
    _ = _ := by
      apply setIntegral_congr_fun hD
      intro q hq
      dsimp only
      rw [chartDensity_change X φ q (hX q hq) (hφ q hq)]
      simp only [smul_eq_mul,Function.comp_apply]
      ring

theorem chartArea_change (X : V2 → V3) (φ : V2 → V2)
    (D : Set V2) (hD : MeasurableSet D) (hinj : InjOn φ D)
    (hφ : ∀ q ∈ D, DifferentiableAt ℝ φ q)
    (hX : ∀ q ∈ D, DifferentiableAt ℝ X (φ q)) :
    chartArea X (φ '' D) = chartArea (X ∘ φ) D :=
  chartIntegral_change X φ D _ hD hinj hφ hX


/-! Local inverse extensions for immersed parametrizations. Unlike a
formal chart inverse assumed smooth, this extension is constructed from
the injective derivative and Mathlib's inverse function theorem. -/

theorem local_smooth_inverse_same_dim {n : ℕ} (f : V n → V n) (U : Set (V n)) (q : V n)
    (hU : IsOpen U) (hq : q ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hinj : Function.Injective (fderiv ℝ f q)) :
    ∃ (W B : Set (V n)) (g : V n → V n),
      IsOpen W ∧ q ∈ W ∧ W ⊆ U ∧ IsOpen B ∧
      (∀ x ∈ W, f x ∈ B ∧ g (f x) = x) ∧
      (∀ y ∈ B, g y ∈ W ∧ f (g y) = y) ∧
      ContDiffOn ℝ ∞ g B := by
  classical
  have hft : ContDiffAt ℝ ∞ f q := hf.contDiffAt (hU.mem_nhds hq)
  let A := fderiv ℝ f q
  have hk : LinearMap.ker A.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hdet : A.det ≠ 0 := by
    intro h
    exact ((LinearMap.det_eq_zero_iff_ker_ne_bot).mp h) hk
  let L := A.toContinuousLinearEquivOfDetNeZero hdet
  have hL : HasFDerivAt f (L : V n →L[ℝ] V n) q :=
    (hft.differentiableAt (by simp)).hasFDerivAt
  let e := hft.toOpenPartialHomeomorph f hL (by simp)
  have he : (e : V n → V n) = f := rfl
  have hqe : q ∈ e.source := hft.mem_toOpenPartialHomeomorph_source hL (by simp)
  have hd : ContinuousOn (fderiv ℝ f) U :=
    hf.continuousOn_fderiv_of_isOpen hU (by simp)
  have hdc : ContinuousOn (fun x => (fderiv ℝ f x).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hd
  let W := (U ∩ (fun x => (fderiv ℝ f x).det) ⁻¹' ({0}:Set ℝ)ᶜ) ∩ e.source
  have hW : IsOpen W :=
    (hdc.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl).inter e.open_source
  have hqW : q ∈ W := ⟨⟨hq,by simpa [A] using hdet⟩,hqe⟩
  let B := e.target ∩ e.symm ⁻¹' W
  have hB : IsOpen B := e.continuousOn_symm.isOpen_inter_preimage e.open_target hW
  have hleft : ∀ x ∈ W, f x ∈ B ∧ e.symm (f x) = x := by
    intro x hx
    have hl : e.symm (f x) = x := by rw [← he]; exact e.left_inv hx.2
    refine ⟨⟨?_,?_⟩,hl⟩
    · rw [← he]; exact e.map_source hx.2
    · change e.symm (f x) ∈ W
      rw [hl]; exact hx
  have hright : ∀ y ∈ B, e.symm y ∈ W ∧ f (e.symm y) = y := by
    intro y hy
    refine ⟨hy.2,?_⟩
    rw [← he]
    exact e.right_inv hy.1
  refine ⟨W,B,e.symm,hW,hqW,fun x hx => hx.1.1,hB,hleft,hright,?_⟩
  intro y hy
  have hys : e.symm y ∈ W := hy.2
  have hfy : ContDiffAt ℝ ∞ f (e.symm y) :=
    hf.contDiffAt (hU.mem_nhds hys.1.1)
  have hn : (fderiv ℝ f (e.symm y)).det ≠ 0 := by simpa using hys.1.2
  let A' := (fderiv ℝ f (e.symm y)).toContinuousLinearEquivOfDetNeZero hn
  have hA' : HasFDerivAt e (A' : V n →L[ℝ] V n) (e.symm y) := by
    rw [he]
    exact (hfy.differentiableAt (by simp)).hasFDerivAt
  have hfe : ContDiffAt ℝ ∞ e (e.symm y) := by rw [he]; exact hfy
  exact (e.contDiffAt_symm hy.1 hA' hfe).contDiffWithinAt

theorem injective_derivative_left_inverse (A : V2 →L[ℝ] V3)
    (hA : Function.Injective A) :
    ∃ P : V3 →L[ℝ] V2, ∀ v, P (A v) = v := by
  obtain ⟨P,hP⟩ := LinearMap.exists_leftInverse_of_injective A.toLinearMap
    (LinearMap.ker_eq_bot.mpr hA)
  refine ⟨P.toContinuousLinearMap,?_⟩
  intro v
  exact congrArg (fun L : V2 →ₗ[ℝ] V2 => L v) hP

-- CUR-P-6.7: local inverse extension to the ambient space, without any
-- topology or smoothness assumption on an inverse of the immersion.
theorem immersion_inverse_extension (X : V2 → V3) (U : Set V2) (q : V2)
    (hU : IsOpen U) (hq : q ∈ U) (hX : ContDiffOn ℝ ∞ X U)
    (hRank : Function.Injective (fderiv ℝ X q)) :
    ∃ (W : Set V2) (O : Set V3) (g : V3 → V2),
      IsOpen W ∧ q ∈ W ∧ W ⊆ U ∧ IsOpen O ∧ X q ∈ O ∧
      MapsTo X W O ∧ ContDiffOn ℝ ∞ g O ∧
      (∀ x ∈ W, g (X x) = x) := by
  obtain ⟨P,hP⟩ := injective_derivative_left_inverse (fderiv ℝ X q) hRank
  let f := fun x => P (X x)
  have hf : ContDiffOn ℝ ∞ f U := hX.continuousLinearMap_comp P
  have hfd : HasFDerivAt f (P.comp (fderiv ℝ X q)) q :=
    P.hasFDerivAt.comp q
      ((hX.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hfi : Function.Injective (fderiv ℝ f q) := by
    rw [hfd.fderiv]
    intro a b hab
    change P (fderiv ℝ X q a) = P (fderiv ℝ X q b) at hab
    simpa only [hP] using hab
  obtain ⟨W,B,g,hW,hqW,hWU,hB,hl,hr,hg⟩ :=
    local_smooth_inverse_same_dim f U q hU hq hf hfi
  let O := P ⁻¹' B
  refine ⟨W,O,g ∘ P,hW,hqW,hWU,hB.preimage P.continuous,(hl q hqW).1,
    fun x hx => (hl x hx).1,?_,fun x hx => (hl x hx).2⟩
  exact hg.comp P.contDiff.contDiffOn (fun _ hx => hx)

-- An actual chart inverse is smooth locally as a restriction of the
-- ambient extension constructed above. The neighborhood is relative open
-- in the surface, not merely an arbitrary parametrized image.
theorem chart_inverse_local_extension {S : Set V3} (C : SurfaceChart S)
    (q : V2) (hq : q ∈ C.U) :
    ∃ (O : Set V3) (g : V3 → V2), IsOpen O ∧ C.X q ∈ O ∧
      ContDiffOn ℝ ∞ g O ∧
      (∀ p ∈ S ∩ O, p ∈ C.W ∧ g p = C.inverse p) := by
  obtain ⟨W,O,g,hW,hqW,hWU,hO,hpO,hmap,hg,hl⟩ :=
    immersion_inverse_extension C.X C.U q C.openU hq C.smooth (C.rankTwo q hq)
  obtain ⟨O₀,hO₀,hC⟩ := C.relativelyOpen
  have hxW := C.mapsTo hq
  have hpre : ∃ O₁ : Set V3, IsOpen O₁ ∧ C.X q ∈ O₁ ∧
      O₁ ∩ C.W ⊆ C.inverse ⁻¹' W := by
    exact (continuousOn_iff.mp C.inverseContinuous) (C.X q) hxW W hW
      (by rw [C.leftInv q hq]; exact hqW)
  obtain ⟨O₁,hO₁,hx₁,hsub⟩ := hpre
  refine ⟨O ∩ O₀ ∩ O₁,g,(hO.inter hO₀).inter hO₁,
    ⟨⟨hpO,(hC ▸ hxW).2⟩,hx₁⟩,
    hg.mono (fun x hx => hx.1.1),?_⟩
  intro p hp
  have hpW : p ∈ C.W := by rw [hC]; exact ⟨hp.1,hp.2.1.2⟩
  have hiW : C.inverse p ∈ W := hsub ⟨hp.2.2,hpW⟩
  refine ⟨hpW,?_⟩
  have hh := hl (C.inverse p) hiW
  rwa [C.rightInv p hpW] at hh

-- CUR-P-6.4: smooth transition on the full coordinate overlap, locally
-- equal to the composition with the ambient inverse extension.
theorem p6_4_transition_smooth {S : Set V3} (C D : SurfaceChart S) :
    ContDiffOn ℝ ∞ (C.inverse ∘ D.X) (D.U ∩ D.X ⁻¹' C.W) := by
  intro q hq
  have hp : D.X q ∈ C.W := hq.2
  let a := C.inverse (D.X q)
  have ha : a ∈ C.U := C.inverseMapsTo hp
  have hXa : C.X a = D.X q := C.rightInv _ hp
  obtain ⟨O,g,hO,hx,hg,he⟩ := chart_inverse_local_extension C a ha
  rw [hXa] at hx
  have hD : ContDiffAt ℝ ∞ D.X q := D.smooth.contDiffAt (D.openU.mem_nhds hq.1)
  have hd : ContDiffAt ℝ ∞ (g ∘ D.X) q :=
    (hg.contDiffAt (hO.mem_nhds hx)).comp q hD
  have heq : (C.inverse ∘ D.X) =ᶠ[𝓝 q] (g ∘ D.X) := by
    filter_upwards [D.openU.mem_nhds hq.1,hD.continuousAt (hO.mem_nhds hx)] with x hu ho
    exact (he (D.X x) ⟨D.W_subset (D.mapsTo hu),ho⟩).2.symm
  exact (hd.congr_of_eventuallyEq heq).contDiffWithinAt

-- CUR-T-7.2: the velocity definition of tangent space equals the range
-- of the derivative for any actual chart, at every point of its domain.
theorem t7_2_tangent_range {S : Set V3} (C : SurfaceChart S)
    (q : V2) (hq : q ∈ C.U) :
    tangentVelocities S (C.X q) = (chartTangent C.X q : Set V3) := by
  ext v
  constructor
  · rintro ⟨γ,ε,hε,hγ0,hγv,hγs,hγS⟩
    obtain ⟨O,g,hO,hXO,hg,he⟩ := chart_inverse_local_extension C q hq
    have hγt : ContDiffAt ℝ ∞ γ 0 :=
      hγs.contDiffAt (isOpen_Ioo.mem_nhds (by constructor <;> linarith))
    have hγd := hγt.differentiableAt (by simp)
    have hgo : ContDiffAt ℝ ∞ g (γ 0) := by
      rw [hγ0]; exact hg.contDiffAt (hO.mem_nhds hXO)
    have hcomp : DifferentiableAt ℝ (g ∘ γ) 0 :=
      (hgo.comp 0 hγt).differentiableAt (by simp)
    have h0S : C.X q ∈ S := C.W_subset (C.mapsTo hq)
    have hg0 : g (γ 0) = q := by
      rw [hγ0,(he _ ⟨h0S,hXO⟩).2,C.leftInv q hq]
    have heq : γ =ᶠ[𝓝 (0:ℝ)] C.X ∘ (g ∘ γ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-ε) ε by constructor <;> linarith),
        hγt.continuousAt (hO.mem_nhds (hγ0.symm ▸ hXO))] with t ht ho
      have h := he (γ t) ⟨hγS ht,ho⟩
      change γ t = C.X (g (γ t))
      rw [h.2,C.rightInv _ h.1]
    have hXd : DifferentiableAt ℝ C.X ((g ∘ γ) 0) := by
      change DifferentiableAt ℝ C.X (g (γ 0))
      rw [hg0]
      exact (C.smooth.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)
    have hder := hXd.hasFDerivAt.comp_hasDerivAt 0 hcomp.hasDerivAt
    have hval := (hder.congr_of_eventuallyEq heq).deriv
    rw [hγv] at hval
    change v = fderiv ℝ C.X (g (γ 0)) (deriv (g ∘ γ) 0) at hval
    rw [hg0] at hval
    exact ⟨deriv (g ∘ γ) 0,hval.symm⟩
  · rintro ⟨a,rfl⟩
    let c : ℝ → V2 := fun t => q+t • a
    have hc : Continuous c := by dsimp [c]; fun_prop
    have hc0 : c 0 = q := by simp [c]
    have hnb : c ⁻¹' C.U ∈ 𝓝 (0:ℝ) :=
      hc.continuousAt (C.openU.mem_nhds (hc0.symm ▸ hq))
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnb
    have hmaps : MapsTo c (Ioo (-ε) ε) C.U := by
      intro t ht
      apply hball
      simpa [Real.ball_eq_Ioo] using ht
    have hcs : ContDiff ℝ ∞ c := by dsimp [c]; fun_prop
    have hγ : ContDiffOn ℝ ∞ (C.X ∘ c) (Ioo (-ε) ε) :=
      C.smooth.comp hcs.contDiffOn hmaps
    refine ⟨C.X ∘ c,ε,hε,by simp [c],?_,hγ,?_⟩
    · have hX := (C.smooth.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)
      have hX' : HasFDerivAt C.X (fderiv ℝ C.X q) (c 0) := by rw [hc0]; exact hX.hasFDerivAt
      exact (hX'.comp_hasDerivAt 0 (hasDerivAt_affine_line q a)).deriv
    · intro t ht
      exact C.W_subset (C.mapsTo (hmaps ht))

-- The dimension assertion of CUR-T-7.2 is not a separate axiom.
theorem t7_2_dimension {S : Set V3} (C : SurfaceChart S) (q : V2) (hq : q ∈ C.U) :
    Module.finrank ℝ (chartTangent C.X q) = 2 := by
  let L := (fderiv ℝ C.X q).toLinearMap
  have hi : Function.Injective L := C.rankTwo q hq
  let e := LinearEquiv.ofInjective L hi
  change Module.finrank ℝ L.range = 2
  rw [← e.finrank_eq]
  simp [V2,V,Module.finrank_pi]


/-! Coordinate minors and standard graphs. The projection in this
construction selects actual coordinate rows rather than arbitrary linear
functionals. -/

def rowProjection (i j : Fin 3) : V3 →L[ℝ] V2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ![x i,x j]
      map_add' := by intro x y; funext k; fin_cases k <;> rfl
      map_smul' := by intro c x; funext k; fin_cases k <;> rfl }

theorem rowProjection_apply (i j : Fin 3) (x : V3) :
    rowProjection i j x = ![x i,x j] := rfl

theorem linearMap2_columns (A : V2 →L[ℝ] V3) (x : V2) :
    A x = x 0 • A (coordinateBasis 0) + x 1 • A (coordinateBasis 1) := by
  calc
    A x = A (x 0 • coordinateBasis 0 + x 1 • coordinateBasis 1) :=
      congrArg A (vector2_decomposition x)
    _ = _ := by simp

theorem rank_two_cross_ne_zero (A : V2 →L[ℝ] V3) (hA : Function.Injective A) :
    cross (A (coordinateBasis 0)) (A (coordinateBasis 1)) ≠ 0 := by
  let u := A (coordinateBasis 0)
  let v := A (coordinateBasis 1)
  have hu : u ≠ 0 := by
    intro hz
    have h := hA (show A (coordinateBasis 0) = A 0 by simpa [u] using hz)
    have hh := congrFun h (0:Fin 2)
    simp [coordinateBasis] at hh
  intro hc
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  have h0 := congrFun hc (0:Fin 3)
  have h1 := congrFun hc (1:Fin 3)
  have h2 := congrFun hc (2:Fin 3)
  change u 1*v 2-u 2*v 1=0 at h0
  change u 2*v 0-u 0*v 2=0 at h1
  change u 0*v 1-u 1*v 0=0 at h2
  have hdep : v = (v i/u i) • u := by
    funext j
    change v j = (v i/u i)*u j
    field_simp [hi]
    fin_cases i <;> fin_cases j
    · change v 0 * u 0 = v 0 * u 0
      rfl
    · change v 1 * u 0 = v 0 * u 1
      nlinarith only [h0,h1,h2]
    · change v 2 * u 0 = v 0 * u 2
      nlinarith only [h0,h1,h2]
    · change v 0 * u 1 = v 1 * u 0
      nlinarith only [h0,h1,h2]
    · change v 1 * u 1 = v 1 * u 1
      rfl
    · change v 2 * u 1 = v 1 * u 2
      nlinarith only [h0,h1,h2]
    · change v 0 * u 2 = v 2 * u 0
      nlinarith only [h0,h1,h2]
    · change v 1 * u 2 = v 2 * u 1
      nlinarith only [h0,h1,h2]
    · change v 2 * u 2 = v 2 * u 2
      rfl
  have he : A (coordinateBasis 1) = A ((v i/u i) • coordinateBasis 0) := by
    rw [map_smul]
    exact hdep
  have hh := congrFun (hA he) (1:Fin 2)
  simp [coordinateBasis] at hh

theorem minor_injective (A : V2 →L[ℝ] V3) (i j : Fin 3)
    (hd : A (coordinateBasis 0) i * A (coordinateBasis 1) j -
      A (coordinateBasis 0) j * A (coordinateBasis 1) i ≠ 0) :
    Function.Injective ((rowProjection i j).comp A) := by
  intro a b hab
  let u := A (coordinateBasis 0)
  let v := A (coordinateBasis 1)
  have hab' : (rowProjection i j) (A a) = (rowProjection i j) (A b) := hab
  rw [linearMap2_columns A a,linearMap2_columns A b,rowProjection_apply,rowProjection_apply] at hab'
  have h0 := congrFun hab' (0:Fin 2)
  have h1 := congrFun hab' (1:Fin 2)
  change a 0*u i+a 1*v i=b 0*u i+b 1*v i at h0
  change a 0*u j+a 1*v j=b 0*u j+b 1*v j at h1
  have hd' : u i*v j-u j*v i ≠ 0 := hd
  have hleft : (a 0-b 0)*(u i*v j-u j*v i)=0 := by
    linear_combination v j * h0 - v i * h1
  have hright : (a 1-b 1)*(u i*v j-u j*v i)=0 := by
    linear_combination u i * h1 - u j * h0
  have ha0 := sub_eq_zero.mp ((mul_eq_zero.mp hleft).resolve_right hd')
  have ha1 := sub_eq_zero.mp ((mul_eq_zero.mp hright).resolve_right hd')
  funext k
  fin_cases k
  · exact ha0
  · exact ha1

theorem rank_two_coordinate_minor (A : V2 →L[ℝ] V3) (hA : Function.Injective A) :
    ∃ i j : Fin 3, i ≠ j ∧ Function.Injective ((rowProjection i j).comp A) := by
  have hc := rank_two_cross_ne_zero A hA
  obtain ⟨k,hk⟩ : ∃ k : Fin 3,
      cross (A (coordinateBasis 0)) (A (coordinateBasis 1)) k ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  fin_cases k
  · exact ⟨1,2,by decide,minor_injective A 1 2 hk⟩
  · exact ⟨2,0,by decide,minor_injective A 2 0 hk⟩
  · exact ⟨0,1,by decide,minor_injective A 0 1 hk⟩

-- CUR-T-6.2 forward local representation and CUR-P-6.7:
-- the image over W has a smooth graph parametrization over two actual
-- coordinate rows. In particular its graph projection has a smooth inverse.
theorem immersion_coordinate_graph (X : V2 → V3) (U : Set V2) (q : V2)
    (hU : IsOpen U) (hq : q ∈ U) (hX : ContDiffOn ℝ ∞ X U)
    (hRank : Function.Injective (fderiv ℝ X q)) :
    ∃ (i j : Fin 3) (W B : Set V2) (Y : V2 → V3),
      i ≠ j ∧ IsOpen W ∧ q ∈ W ∧ W ⊆ U ∧ IsOpen B ∧
      ContDiffOn ℝ ∞ Y B ∧
      X '' W = Y '' B ∧
      (∀ y ∈ B, rowProjection i j (Y y) = y) := by
  obtain ⟨i,j,hij,hP⟩ := rank_two_coordinate_minor (fderiv ℝ X q) hRank
  let P := rowProjection i j
  let f := fun x => P (X x)
  have hf : ContDiffOn ℝ ∞ f U := hX.continuousLinearMap_comp P
  have hfd : HasFDerivAt f (P.comp (fderiv ℝ X q)) q :=
    P.hasFDerivAt.comp q
      ((hX.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hfi : Function.Injective (fderiv ℝ f q) := by rw [hfd.fderiv]; exact hP
  obtain ⟨W,B,g,hW,hqW,hWU,hB,hl,hr,hg⟩ :=
    local_smooth_inverse_same_dim f U q hU hq hf hfi
  refine ⟨i,j,W,B,X ∘ g,hij,hW,hqW,hWU,hB,
    hX.comp hg (fun y hy => hWU (hr y hy).1),?_,?_⟩
  · ext p
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨f a,(hl a ha).1,by simp [Function.comp_def,(hl a ha).2]⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨g b,(hr b hb).1,rfl⟩
  · intro y hy
    exact (hr y hy).2

-- A smooth graph on an open domain with a coordinate projection as left
-- inverse is itself a regular surface, including the rank condition.
theorem graph_is_regular (Y : V2 → V3) (B : Set V2) (i j : Fin 3)
    (hB : IsOpen B) (hY : ContDiffOn ℝ ∞ Y B)
    (hP : ∀ q ∈ B, rowProjection i j (Y q) = q) :
    RegularSurface (Y '' B) := by
  let P := rowProjection i j
  have hmap : MapsTo P (Y '' B) B := by
    rintro p ⟨q,hq,rfl⟩
    change P (Y q) ∈ B
    rw [hP q hq]
    exact hq
  have hi : InjOn Y B := by
    intro a ha b hb hab
    have h := congrArg P hab
    simpa only [P,hP a ha,hP b hb] using h
  have hr : ∀ q ∈ B, Function.Injective (fderiv ℝ Y q) := by
    intro q hq
    have hYd := (hY.contDiffAt (hB.mem_nhds hq)).differentiableAt (by simp)
    have he : (fun x => P (Y x)) =ᶠ[𝓝 q] id := by
      filter_upwards [hB.mem_nhds hq] with x hx
      exact hP x hx
    have hd := (P.hasFDerivAt.comp q hYd.hasFDerivAt).unique
      ((hasFDerivAt_id q).congr_of_eventuallyEq he)
    intro a b hab
    have h := congrArg P hab
    have ha := congrArg (fun L : V2 →L[ℝ] V2 => L a) hd
    have hb := congrArg (fun L : V2 →L[ℝ] V2 => L b) hd
    change P (fderiv ℝ Y q a) = a at ha
    change P (fderiv ℝ Y q b) = b at hb
    rw [ha,hb] at h
    exact h
  let C : SurfaceChart (Y '' B) :=
    { U := B
      W := Y '' B
      openU := hB
      W_subset := Subset.rfl
      relativelyOpen := ⟨univ,isOpen_univ,by simp⟩
      X := Y
      mapsTo := fun q hq => ⟨q,hq,rfl⟩
      bijective := ⟨fun q hq => ⟨q,hq,rfl⟩,hi,fun p hp => hp⟩
      continuous := hY.continuousOn
      inverse := P
      inverseMapsTo := hmap
      leftInv := hP
      rightInv := by rintro p ⟨q,hq,rfl⟩; change Y (P (Y q))=Y q; rw [hP q hq]
      inverseContinuous := P.continuous.continuousOn
      smooth := hY
      rankTwo := hr }
  exact fun p hp => ⟨C,hp⟩

-- The exact local immersion conclusion: X restricted to W is a chart
-- of its image, not a claim that the unrestricted image is regular.
theorem p6_7_local_regular_image (X : V2 → V3) (U : Set V2) (q : V2)
    (hU : IsOpen U) (hq : q ∈ U) (hX : ContDiffOn ℝ ∞ X U)
    (hRank : Function.Injective (fderiv ℝ X q)) :
    ∃ W : Set V2, IsOpen W ∧ q ∈ W ∧ W ⊆ U ∧ RegularSurface (X '' W) := by
  obtain ⟨i,j,W,B,Y,hij,hW,hqW,hWU,hB,hY,himg,hP⟩ :=
    immersion_coordinate_graph X U q hU hq hX hRank
  exact ⟨W,hW,hqW,hWU,himg.symm ▸ graph_is_regular Y B i j hB hY hP⟩


/-! Regular level surfaces via the ordinary inverse function theorem.
For each nonzero coordinate of df, construct the ambient coordinate
map (two remaining coordinates, f) and restrict its smooth inverse
to the plane of constant third coordinate. -/

def basis3 (i : Fin 3) : V3 := fun j => if j=i then 1 else 0

theorem vector3_decomposition (v : V3) :
    v = v 0 • basis3 0 + v 1 • basis3 1 + v 2 • basis3 2 := by
  funext i
  fin_cases i <;> simp [basis3]

def levelCoordinates (f : V3 → ℝ) (i j : Fin 3) (x : V3) : V3 :=
  ![x i,x j,f x]

def levelLinear (A : V3 →L[ℝ] ℝ) (i j : Fin 3) : V3 →L[ℝ] V3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ![x i,x j,A x]
      map_add' := by intro x y; funext k; fin_cases k <;> simp
      map_smul' := by intro c x; funext k; fin_cases k <;> simp }

theorem levelCoordinates_smooth (f : V3 → ℝ) (i j : Fin 3) (U : Set V3)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (levelCoordinates f i j) U := by
  apply contDiffOn_pi.mpr
  intro k
  fin_cases k
  · change ContDiffOn ℝ ∞ (fun x : V3 => x i) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun x : V3 => x j) U
    fun_prop
  · exact hf

theorem levelCoordinates_derivative (f : V3 → ℝ) (i j : Fin 3) (p : V3)
    (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt (levelCoordinates f i j) (levelLinear (fderiv ℝ f p) i j) p := by
  let L : Fin 3 → V3 →L[ℝ] ℝ :=
    ![ContinuousLinearMap.proj i, ContinuousLinearMap.proj j, fderiv ℝ f p]
  have h : ∀ k : Fin 3, HasFDerivAt (fun x => levelCoordinates f i j x k) (L k) p := by
    intro k
    fin_cases k
    · exact (ContinuousLinearMap.proj i : V3 →L[ℝ] ℝ).hasFDerivAt
    · exact (ContinuousLinearMap.proj j : V3 →L[ℝ] ℝ).hasFDerivAt
    · exact hf.hasFDerivAt
  have hh := hasFDerivAt_pi.mpr h
  have he : ContinuousLinearMap.pi L = levelLinear (fderiv ℝ f p) i j := by
    ext x k
    fin_cases k <;> rfl
  rw [he] at hh
  exact hh

theorem nonzero_level_minor (A : V3 →L[ℝ] ℝ) (hA : A ≠ 0) :
    ∃ i j : Fin 3, i ≠ j ∧ Function.Injective (levelLinear A i j) := by
  have hcoord : ∃ k : Fin 3, A (basis3 k) ≠ 0 := by
    by_contra! h
    apply hA
    ext v
    rw [vector3_decomposition v,map_add,map_add,map_smul,map_smul,map_smul,
      h 0,h 1,h 2]
    simp
  obtain ⟨k,hk⟩ := hcoord
  have inj (i j k : Fin 3) (hcover : ∀ l : Fin 3, l=i ∨ l=j ∨ l=k)
      (hik : i≠k) (hjk : j≠k) (hk : A (basis3 k) ≠ 0) :
      Function.Injective (levelLinear A i j) := by
    intro x y hxy
    have h0 := congrFun hxy (0:Fin 3)
    have h1 := congrFun hxy (1:Fin 3)
    have h2 := congrFun hxy (2:Fin 3)
    change x i=y i at h0
    change x j=y j at h1
    change A x=A y at h2
    have hd : x-y = (x k-y k) • basis3 k := by
      funext l
      change x l-y l=(x k-y k)*basis3 k l
      rcases hcover l with rfl | rfl | rfl
      · simp [basis3,hik,h0]
      · simp [basis3,hjk,h1]
      · simp [basis3]
    have ha : A (x-y)=0 := by rw [map_sub,h2,sub_self]
    rw [hd,map_smul] at ha
    change (x k-y k)*A (basis3 k)=0 at ha
    have hk' := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hk)
    rw [hk',sub_self,zero_smul] at hd
    exact sub_eq_zero.mp hd
  fin_cases k
  · exact ⟨1,2,by decide,inj 1 2 0 (by intro l; fin_cases l <;> decide) (by decide) (by decide) hk⟩
  · exact ⟨2,0,by decide,inj 2 0 1 (by intro l; fin_cases l <;> decide) (by decide) (by decide) hk⟩
  · exact ⟨0,1,by decide,inj 0 1 2 (by intro l; fin_cases l <;> decide) (by decide) (by decide) hk⟩

def liftLevel (c : ℝ) (q : V2) : V3 := ![q 0,q 1,c]

theorem liftLevel_smooth (c : ℝ) : ContDiff ℝ ∞ (liftLevel c) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [liftLevel] <;> fun_prop

-- Local graph is a chart of a larger set when its image is relatively open.
theorem graph_chart_of_relativelyOpen (S : Set V3) (Y : V2 → V3) (B : Set V2)
    (i j : Fin 3) (hB : IsOpen B) (hY : ContDiffOn ℝ ∞ Y B)
    (hP : ∀ q ∈ B, rowProjection i j (Y q) = q)
    (O : Set V3) (hO : IsOpen O) (himg : Y '' B = S ∩ O) :
    ∃ C : SurfaceChart S, C.W = S ∩ O := by
  have hreg := graph_is_regular Y B i j hB hY hP
  -- Use the explicit graph and projection, not a choice of unrelated charts.
  let P := rowProjection i j
  have hmap : MapsTo P (Y '' B) B := by
    rintro p ⟨q,hq,rfl⟩
    change P (Y q) ∈ B
    rw [hP q hq]; exact hq
  have hi : InjOn Y B := by
    intro a ha b hb hab
    have h := congrArg P hab
    simpa only [P,hP a ha,hP b hb] using h
  have hr : ∀ q ∈ B, Function.Injective (fderiv ℝ Y q) := by
    intro q hq
    have hYd := (hY.contDiffAt (hB.mem_nhds hq)).differentiableAt (by simp)
    have he : (fun x => P (Y x)) =ᶠ[𝓝 q] id := by
      filter_upwards [hB.mem_nhds hq] with x hx
      exact hP x hx
    have hd := (P.hasFDerivAt.comp q hYd.hasFDerivAt).unique
      ((hasFDerivAt_id q).congr_of_eventuallyEq he)
    intro a b hab
    have h := congrArg P hab
    have ha := congrArg (fun L : V2 →L[ℝ] V2 => L a) hd
    have hb := congrArg (fun L : V2 →L[ℝ] V2 => L b) hd
    change P (fderiv ℝ Y q a) = a at ha
    change P (fderiv ℝ Y q b) = b at hb
    rw [ha,hb] at h
    exact h
  let C : SurfaceChart S :=
    { U := B
      W := Y '' B
      openU := hB
      W_subset := by rw [himg]; exact inter_subset_left
      relativelyOpen := ⟨O,hO,himg⟩
      X := Y
      mapsTo := fun q hq => ⟨q,hq,rfl⟩
      bijective := ⟨fun q hq => ⟨q,hq,rfl⟩,hi,fun p hp => hp⟩
      continuous := hY.continuousOn
      inverse := P
      inverseMapsTo := hmap
      leftInv := hP
      rightInv := by rintro p ⟨q,hq,rfl⟩; change Y (P (Y q))=Y q; rw [hP q hq]
      inverseContinuous := P.continuous.continuousOn
      smooth := hY
      rankTwo := hr }
  exact ⟨C,himg⟩

-- CUR-C-6.3: the exact regular-level theorem, not just the derivative
-- kernel inclusion. Nonemptiness is not necessary for the chart condition.
theorem c6_3_regular_level (f : V3 → ℝ) (U : Set V3) (c : ℝ)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hreg : ∀ p ∈ U, f p=c → fderiv ℝ f p ≠ 0) :
    RegularSurface {p ∈ U | f p=c} := by
  intro p hp
  obtain ⟨i,j,hij,hinj⟩ := nonzero_level_minor (fderiv ℝ f p) (hreg p hp.1 hp.2)
  let F := levelCoordinates f i j
  have hF := levelCoordinates_smooth f i j U hf
  have hd := levelCoordinates_derivative f i j p
    ((hf.contDiffAt (hU.mem_nhds hp.1)).differentiableAt (by simp))
  have hFi : Function.Injective (fderiv ℝ F p) := by rw [hd.fderiv]; exact hinj
  obtain ⟨W,B,g,hW,hpW,hWU,hB,hl,hr,hg⟩ :=
    local_smooth_inverse_same_dim F U p hU hp.1 hF hFi
  let D := liftLevel c ⁻¹' B
  let Y := g ∘ liftLevel c
  have hD : IsOpen D := hB.preimage (liftLevel_smooth c).continuous
  have hY : ContDiffOn ℝ ∞ Y D :=
    hg.comp (liftLevel_smooth c).contDiffOn (fun _ hx => hx)
  have hYp : ∀ q ∈ D, F (Y q)=liftLevel c q := fun q hq => (hr _ hq).2
  have hP : ∀ q ∈ D, rowProjection i j (Y q)=q := by
    intro q hq
    have h0 := congrFun (hYp q hq) (0:Fin 3)
    have h1 := congrFun (hYp q hq) (1:Fin 3)
    change Y q i=q 0 at h0
    change Y q j=q 1 at h1
    funext k
    fin_cases k
    · exact h0
    · exact h1
  have himg : Y '' D = {p ∈ U | f p=c} ∩ W := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hxW : Y q ∈ W := (hr _ hq).1
      have h2 := congrFun (hYp q hq) (2:Fin 3)
      change f (Y q)=c at h2
      exact ⟨⟨hWU hxW,h2⟩,hxW⟩
    · intro hx
      let q := rowProjection i j x
      have he : liftLevel c q=F x := by
        funext k
        fin_cases k
        · rfl
        · rfl
        · exact hx.1.2.symm
      have hqD : q ∈ D := by
        change liftLevel c q ∈ B
        rw [he]; exact (hl x hx.2).1
      refine ⟨q,hqD,?_⟩
      change g (liftLevel c q)=x
      rw [he,(hl x hx.2).2]
  obtain ⟨C,hC⟩ := graph_chart_of_relativelyOpen _ Y D i j hD hY hP W hW himg
  exact ⟨C,by rw [hC]; exact ⟨hp,hpW⟩⟩


/-! Local choice of normal and connectedness. -/

theorem cross_zero_collinear (u v : V3) (hu : u ≠ 0) (hc : cross u v = 0) :
    ∃ a : ℝ, v = a • u := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  have h0 := congrFun hc (0:Fin 3)
  have h1 := congrFun hc (1:Fin 3)
  have h2 := congrFun hc (2:Fin 3)
  change u 1*v 2-u 2*v 1=0 at h0
  change u 2*v 0-u 0*v 2=0 at h1
  change u 0*v 1-u 1*v 0=0 at h2
  refine ⟨v i/u i,?_⟩
  funext j
  change v j=(v i/u i)*u j
  field_simp [hi]
  fin_cases i <;> fin_cases j
  · change v 0 * u 0 = v 0 * u 0
    rfl
  · change v 1 * u 0 = v 0 * u 1
    nlinarith only [h0,h1,h2]
  · change v 2 * u 0 = v 0 * u 2
    nlinarith only [h0,h1,h2]
  · change v 0 * u 1 = v 1 * u 0
    nlinarith only [h0,h1,h2]
  · change v 1 * u 1 = v 1 * u 1
    rfl
  · change v 2 * u 1 = v 1 * u 2
    nlinarith only [h0,h1,h2]
  · change v 0 * u 2 = v 2 * u 0
    nlinarith only [h0,h1,h2]
  · change v 1 * u 2 = v 2 * u 1
    nlinarith only [h0,h1,h2]
  · change v 2 * u 2 = v 2 * u 2
    rfl

theorem sqnorm_smul {n : ℕ} (a : ℝ) (v : V n) :
    sqnorm (a • v) = a^2*sqnorm v := by
  unfold sqnorm
  rw [dot_smul_left,dot_smul_right]
  ring

theorem common_unit_normals (u v n m : V3) (hcross : cross u v ≠ 0)
    (hn : sqnorm n = 1) (hm : sqnorm m = 1)
    (hnu : dot n u=0) (hnv : dot n v=0)
    (hmu : dot m u=0) (hmv : dot m v=0) :
    m=n ∨ m= -n := by
  let w := cross u v
  have hcn : cross w n=0 := by
    dsimp [w]
    rw [cross_cross_right,dot_comm u n,dot_comm v n,hnu,hnv]
    simp
  have hcm : cross w m=0 := by
    dsimp [w]
    rw [cross_cross_right,dot_comm u m,dot_comm v m,hmu,hmv]
    simp
  obtain ⟨a,ha⟩ := cross_zero_collinear w n hcross hcn
  obtain ⟨b,hb⟩ := cross_zero_collinear w m hcross hcm
  rw [ha,sqnorm_smul] at hn
  rw [hb,sqnorm_smul] at hm
  have hw : sqnorm w ≠ 0 := by
    intro h; rw [h,mul_zero] at hn; norm_num at hn
  have hab : a^2=b^2 := by
    apply mul_right_cancel₀ hw
    exact hn.trans hm.symm
  have hfac : (b-a)*(b+a)=0 := by nlinarith only [hab]
  rcases mul_eq_zero.mp hfac with h | h
  · left
    rw [hb,ha,sub_eq_zero.mp h]
  · right
    have he : b = -a := by linarith
    rw [hb,ha,he,neg_smul]

theorem dot_unit_sign (n m : V3) (hn : sqnorm n=1)
    (h : m=n ∨ m= -n) : dot n m=1 ∨ dot n m= -1 := by
  rcases h with rfl | hm
  · exact Or.inl hn
  · right
    rw [hm,← neg_one_smul ℝ,dot_smul_right]
    change (-1:ℝ)*sqnorm n = -1
    rw [hn]
    ring

theorem dot_continuous {n : ℕ} : Continuous (fun x : V n × V n => dot x.1 x.2) := by
  unfold dot
  fun_prop

-- CUR-P-7.10: on a connected parameter domain, the two smooth normal
-- choices cannot change their relative sign. The derivative rank and
-- unit/orthogonality hypotheses are exactly the local normal conditions.
theorem p7_10_normal_sign (X : V2 → V3) (U : Set V2) (n m : V2 → V3)
    (hU : IsPreconnected U) (hnc : ContinuousOn n U) (hmc : ContinuousOn m U)
    (hRank : ∀ q ∈ U, Function.Injective (fderiv ℝ X q))
    (hn : ∀ q ∈ U, sqnorm (n q)=1) (hm : ∀ q ∈ U, sqnorm (m q)=1)
    (hnt : ∀ q ∈ U, ∀ a, dot (n q) (fderiv ℝ X q a)=0)
    (hmt : ∀ q ∈ U, ∀ a, dot (m q) (fderiv ℝ X q a)=0) :
    (∀ q ∈ U, m q=n q) ∨ (∀ q ∈ U, m q= -n q) := by
  have hp : ∀ q ∈ U, m q=n q ∨ m q= -n q := by
    intro q hq
    exact common_unit_normals _ _ _ _
      (rank_two_cross_ne_zero _ (hRank q hq)) (hn q hq) (hm q hq)
      (hnt q hq (coordinateBasis 0)) (hnt q hq (coordinateBasis 1))
      (hmt q hq (coordinateBasis 0)) (hmt q hq (coordinateBasis 1))
  let f := fun q => dot (n q) (m q)
  have hfc : ContinuousOn f U := dot_continuous.comp_continuousOn (hnc.prodMk hmc)
  have hsign : ∀ q ∈ U, f q=1 ∨ f q= -1 :=
    fun q hq => dot_unit_sign _ _ (hn q hq) (hp q hq)
  have hsub : f '' U ⊆ Ioi (0:ℝ) ∪ Iio 0 := by
    rintro y ⟨q,hq,rfl⟩
    rcases hsign q hq with h|h
    · left; rw [h]; norm_num
    · right; rw [h]; norm_num
  have hd : Disjoint (Ioi (0:ℝ)) (Iio 0) := by
    rw [Set.disjoint_left]
    intro x hx hy
    change 0 < x at hx
    change x < 0 at hy
    linarith
  rcases IsPreconnected.subset_or_subset isOpen_Ioi isOpen_Iio hd hsub
      (hU.image f hfc) with hpos | hneg
  · left
    intro q hq
    rcases hp q hq with h|h
    · exact h
    · have hh := hpos (show f q ∈ f '' U from ⟨q,hq,rfl⟩)
      change 0 < dot (n q) (m q) at hh
      rw [h,← neg_one_smul ℝ,dot_smul_right] at hh
      change 0 < (-1:ℝ)*sqnorm (n q) at hh
      rw [hn q hq] at hh
      norm_num at hh
  · right
    intro q hq
    rcases hp q hq with h|h
    · have hh := hneg (show f q ∈ f '' U from ⟨q,hq,rfl⟩)
      change dot (n q) (m q)<0 at hh
      rw [h] at hh
      change sqnorm (n q)<0 at hh
      rw [hn q hq] at hh
      norm_num at hh
    · exact h

-- CUR-P-10.7: on any connected open chart, vanishing normal derivative
-- implies that its image lies in an actual affine plane.
theorem p10_7_flat_chart (X n : V2 → V3) (U : Set V2)
    (hU : IsOpen U) (hconn : IsPreconnected U) (q₀ : V2) (hq₀ : q₀ ∈ U)
    (hX : DifferentiableOn ℝ X U) (hn : DifferentiableOn ℝ n U)
    (hzero : ∀ q ∈ U, fderiv ℝ n q=0)
    (hunit : ∀ q ∈ U, sqnorm (n q)=1)
    (horth : ∀ q ∈ U, ∀ a, dot (fderiv ℝ X q a) (n q)=0) :
    ∃ b : V3, ∃ c : ℝ, sqnorm b=1 ∧ ∀ q ∈ U, dot (X q) b=c := by
  have hnconst : ∀ q ∈ U, n q=n q₀ := by
    intro q hq
    exact hU.is_const_of_fderiv_eq_zero hconn hn hzero hq hq₀
  let b := n q₀
  let f := fun q => dot (X q) b
  have hfd : DifferentiableOn ℝ f U := by unfold f dot; fun_prop
  have hfzero : ∀ q ∈ U, fderiv ℝ f q=0 := by
    intro q hq
    ext a
    have hXd := (hX q hq).differentiableAt (hU.mem_nhds hq)
    have hfdq := (hfd q hq).differentiableAt (hU.mem_nhds hq)
    have hline : HasDerivAt (fun t : ℝ => q+t • a) a 0 :=
      hasDerivAt_affine_line q a
    have hXline : HasDerivAt (fun t : ℝ => X (q+t • a)) (fderiv ℝ X q a) 0 :=
      hXd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hfline : HasDerivAt (fun t : ℝ => f (q+t • a)) (fderiv ℝ f q a) 0 :=
      hfdq.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hother := hasDerivAt_dot hXline (hasDerivAt_const (0:ℝ) b)
    have horth' : dot (fderiv ℝ X q a) b=0 := by
      dsimp [b]
      rw [← hnconst q hq]
      exact horth q hq a
    have h0 : dot (X (q+(0:ℝ) • a)) (0:V3)=0 := by simp [dot]
    have hh : HasDerivAt (fun t : ℝ => f (q+t • a)) 0 0 := by
      rw [horth',h0,add_zero] at hother
      exact hother
    exact hfline.unique hh
  refine ⟨b,f q₀,hunit q₀ hq₀,?_⟩
  intro q hq
  exact hU.is_const_of_fderiv_eq_zero hconn hfd hfzero hq hq₀


/-! Euclidean norm bridge. The product norm on V n is not used in
the geometric length theorem. We transfer to Mathlib's L² norm. -/

def euclideanLift (n : ℕ) : V n ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm

theorem euclideanLift_norm {n : ℕ} (v : V n) :
    ‖euclideanLift n v‖ = enorm v := by
  rw [EuclideanSpace.norm_eq]
  unfold enorm sqnorm dot
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  change ‖v i‖ ^ 2 = v i * v i
  rw [Real.norm_eq_abs,sq_abs,pow_two]

theorem euclideanLift_deriv {n : ℕ} (γ : ℝ → V n) (t : ℝ)
    (h : DifferentiableAt ℝ γ t) :
    deriv (euclideanLift n ∘ γ) t = euclideanLift n (deriv γ t) :=
  ((euclideanLift n : V n →L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt.comp_hasDerivAt t
    h.hasDerivAt).deriv

-- Exact chord estimate in the Euclidean norm, with the actual speed
-- integral and no use of the length formula itself.
theorem chord_le_speedIntegral {n : ℕ} (γ : ℝ → V n) (a b : ℝ)
    (hab : a ≤ b) (hγ : Differentiable ℝ γ) (hd : Continuous (deriv γ)) :
    enorm (γ b-γ a) ≤ speedIntegral γ a b := by
  let e := euclideanLift n
  let f := e ∘ γ
  have hfd : Differentiable ℝ f := e.differentiable.comp hγ
  have hde : deriv f = e ∘ deriv γ := by
    funext t
    exact euclideanLift_deriv γ t (hγ t)
  have hdc : Continuous (deriv f) := hde ▸ e.continuous.comp hd
  have hFTC : (∫ t in a..b, deriv f t)=f b-f a :=
    intervalIntegral.integral_deriv_eq_sub (fun t _ => hfd t)
      (hdc.intervalIntegrable a b)
  have h := intervalIntegral.norm_integral_le_integral_norm
    (f := deriv f) (μ := MeasureTheory.volume) hab
  rw [hFTC] at h
  have hsub : f b-f a=e (γ b-γ a) := by simp [f,map_sub]
  rw [hsub,euclideanLift_norm] at h
  simpa only [hde,Function.comp_apply,e,euclideanLift_norm,speedIntegral] using h

theorem fin_telescope {m : ℕ} (F : Fin (m+1) → ℝ) :
    ∑ i : Fin m, (F i.succ-F i.castSucc) = F (Fin.last m)-F 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hh := ih (fun i : Fin (m+1) => F i.succ)
    rw [show (∑ i : Fin m, (F i.succ.succ-F i.succ.castSucc)) =
        ∑ i : Fin m, ((fun j : Fin (m+1) => F j.succ) i.succ -
          (fun j : Fin (m+1) => F j.succ) i.castSucc) by
          apply Finset.sum_congr rfl
          intro i _
          congr 2 <;> rfl]
    rw [hh]
    simp only [Fin.succ_last, Fin.castSucc_zero]
    ring

-- CUR-T-2.2: the polygonal supremum cannot exceed the speed integral.
theorem length_le_speedIntegral {n : ℕ} (γ : ℝ → V n) (a b : ℝ)
    (hγ : Differentiable ℝ γ) (hd : Continuous (deriv γ)) :
    curveLength γ a b ≤ ENNReal.ofReal (speedIntegral γ a b) := by
  unfold curveLength
  apply sSup_le
  rintro x ⟨P,rfl⟩
  apply ENNReal.ofReal_le_ofReal
  let F : ℝ → ℝ := fun t => speedIntegral γ a t
  have hsum : (∑ i : Fin P.m, speedIntegral γ (P.t i.castSucc) (P.t i.succ)) =
      speedIntegral γ a b := by
    have he (i : Fin P.m) : speedIntegral γ (P.t i.castSucc) (P.t i.succ) =
        F (P.t i.succ)-F (P.t i.castSucc) := by
      have h := speedIntegral_add γ a (P.t i.castSucc) (P.t i.succ) hd
      dsimp [F]
      linarith
    simp_rw [he]
    rw [fin_telescope (fun i => F (P.t i)),P.first,P.last]
    simp [F,speedIntegral]
  rw [← hsum]
  unfold polygonLength
  apply Finset.sum_le_sum
  intro i _
  exact chord_le_speedIntegral γ _ _ (le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))) hγ hd

-- A quantitative chord error for a short interval on which the derivative
-- varies by at most ε. This is the key lower-bound estimate for the
-- uniform-partition argument.
theorem short_chord_error {n : ℕ} (γ : ℝ → V n) (a b ε : ℝ)
    (hab : a ≤ b) (hγ : Differentiable ℝ γ) (hd : Continuous (deriv γ))
    (hosc : ∀ t ∈ Icc a b, enorm (deriv γ t-deriv γ a) ≤ ε) :
    speedIntegral γ a b ≤ enorm (γ b-γ a)+2*ε*(b-a) := by
  let e := euclideanLift n
  let f := e ∘ γ
  let g := e ∘ deriv γ
  have hg : Continuous g := e.continuous.comp hd
  have hfd : ∀ t, HasDerivAt f (g t) t := fun t =>
    (e : V n →L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt.comp_hasDerivAt t
      (hγ t).hasDerivAt
  have hFTC : (∫ t in a..b, g t)=f b-f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hfd t)
      (hg.intervalIntegrable a b)
  have hdiff : ∀ t ∈ Icc a b, ‖g t-g a‖ ≤ ε := by
    intro t ht
    rw [show g t-g a=e (deriv γ t-deriv γ a) by simp [g,map_sub],euclideanLift_norm]
    exact hosc t ht
  have herr : ‖(f b-f a)-(b-a) • g a‖ ≤ ε*(b-a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => g t-g a) (a := a) (b := b) (C := ε) (by
        intro t ht
        exact hdiff t (by
          rw [uIoc_of_le hab] at ht
          exact Ioc_subset_Icc_self ht))
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b),hFTC,intervalIntegral.integral_const,
      abs_of_nonneg (sub_nonneg.mpr hab)] at h
    exact h
  have hlow : (b-a)*‖g a‖ ≤ ‖f b-f a‖ + ε*(b-a) := by
    have h := norm_sub_le (f b-f a) ((f b-f a)-(b-a) • g a)
    rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at h
    linarith
  have hupper : (∫ t in a..b, ‖g t‖) ≤ (b-a)*(‖g a‖+ε) := by
    calc
      (∫ t in a..b, ‖g t‖) ≤ ∫ _t in a..b, (‖g a‖+ε) := by
        apply intervalIntegral.integral_mono_on hab (hg.norm.intervalIntegrable a b)
          (continuous_const.intervalIntegrable a b)
        intro t ht
        have h := norm_sub_le (g t-g a) (-g a)
        rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h
        linarith [hdiff t ht]
      _ = _ := by rw [intervalIntegral.integral_const]; rfl
  have hnorm : ‖f b-f a‖=enorm (γ b-γ a) := by
    rw [show f b-f a=e (γ b-γ a) by simp [f,map_sub],euclideanLift_norm]
  have hspeed : (∫ t in a..b, ‖g t‖)=speedIntegral γ a b := by
    simp [g,e,Function.comp_def,euclideanLift_norm,speedIntegral]
  rw [hnorm] at hlow
  rw [hspeed] at hupper
  nlinarith only [hlow,hupper]


/-! Uniform partitions and the lower length estimate. -/

def uniformPartition (a b : ℝ) (hab : a < b) (m : ℕ) (hm : 0 < m) :
    Partition a b where
  m := m
  t := fun i => a+(b-a)*(i.val:ℝ)/(m:ℝ)
  mono := by
    intro i j hij
    have hij' : (i.val:ℝ) < j.val := by exact_mod_cast hij
    have hba : 0 < b-a := sub_pos.mpr hab
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    exact add_lt_add_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hij' hba) hm') _
  first := by simp
  last := by
    have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    simp only [Fin.val_last]
    field_simp [hm']
    <;> ring

theorem partition_point_mem {a b : ℝ} (P : Partition a b) (i : Fin (P.m+1)) :
    P.t i ∈ Icc a b := by
  constructor
  · exact P.first.ge.trans (P.mono.monotone (Fin.zero_le i))
  · exact (P.mono.monotone (Fin.le_last i)).trans P.last.le

theorem uniformPartition_mesh (a b : ℝ) (hab : a < b) (m : ℕ) (hm : 0 < m)
    (i : Fin m) :
    let P := uniformPartition a b hab m hm
    P.t i.succ-P.t i.castSucc=(b-a)/(m:ℝ) := by
  dsimp [uniformPartition]
  push_cast
  ring

theorem partition_speed_sum {n : ℕ} (γ : ℝ → V n) {a b : ℝ}
    (P : Partition a b) (hd : Continuous (deriv γ)) :
    (∑ i : Fin P.m, speedIntegral γ (P.t i.castSucc) (P.t i.succ)) =
      speedIntegral γ a b := by
  let F : ℝ → ℝ := fun t => speedIntegral γ a t
  have he (i : Fin P.m) : speedIntegral γ (P.t i.castSucc) (P.t i.succ) =
      F (P.t i.succ)-F (P.t i.castSucc) := by
    have h := speedIntegral_add γ a (P.t i.castSucc) (P.t i.succ) hd
    dsimp [F]
    linarith
  simp_rw [he]
  rw [fin_telescope (fun i => F (P.t i)),P.first,P.last]
  simp [F,speedIntegral]

-- Lower bound on the supremum using actual fine uniform partitions, not
-- an identification of length with an integral by definition.
theorem speedIntegral_le_length {n : ℕ} (γ : ℝ → V n) (a b : ℝ)
    (hab : a < b) (hγ : Differentiable ℝ γ) (hd : Continuous (deriv γ)) :
    ENNReal.ofReal (speedIntegral γ a b) ≤ curveLength γ a b := by
  let e := euclideanLift n
  let g := e ∘ deriv γ
  have hg : Continuous g := e.continuous.comp hd
  have huc : UniformContinuousOn g (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  have hLtop : curveLength γ a b ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (length_le_speedIntegral γ a b hγ hd)
  have hSnonneg : 0 ≤ speedIntegral γ a b := by
    unfold speedIntegral
    exact intervalIntegral.integral_nonneg hab.le
      (fun t ht => Real.sqrt_nonneg _)
  have happrox (ε : ℝ) (hε : 0 < ε) :
      speedIntegral γ a b ≤ (curveLength γ a b).toReal+2*ε*(b-a) := by
    obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    obtain ⟨k,hk⟩ := exists_nat_gt ((b-a)/δ)
    let m := k+1
    have hm : 0 < m := Nat.succ_pos k
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    have hmesh : (b-a)/(m:ℝ) < δ := by
      apply (div_lt_iff₀ hm').2
      have hh := (div_lt_iff₀ hδ).mp hk
      dsimp [m]
      push_cast
      nlinarith
    let P := uniformPartition a b hab m hm
    have hlocal (i : Fin P.m) :
        speedIntegral γ (P.t i.castSucc) (P.t i.succ) ≤
        enorm (γ (P.t i.succ)-γ (P.t i.castSucc))+
        2*ε*(P.t i.succ-P.t i.castSucc) := by
      let u := P.t i.castSucc
      let v := P.t i.succ
      have huv : u ≤ v := le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))
      apply short_chord_error γ u v ε huv hγ hd
      intro t ht
      have hu : u ∈ Icc a b := partition_point_mem P i.castSucc
      have hv : v ∈ Icc a b := partition_point_mem P i.succ
      have ht' : t ∈ Icc a b := ⟨hu.1.trans ht.1,ht.2.trans hv.2⟩
      have hdist : dist t u < δ := by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have hstep : v-u=(b-a)/(m:ℝ) :=
          uniformPartition_mesh a b hab m hm i
        linarith [ht.2]
      have hh := hclose t ht' u hu hdist
      have heq : dist (g t) (g u)=enorm (deriv γ t-deriv γ u) := by
        rw [dist_eq_norm,show g t-g u=e (deriv γ t-deriv γ u) by simp [g,map_sub],
          euclideanLift_norm]
      rw [← heq]
      exact hh.le
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin P.m))) => hlocal i)
    rw [partition_speed_sum γ P hd,Finset.sum_add_distrib,← Finset.mul_sum,
      fin_telescope P.t,P.first,P.last] at hsum
    have hp : 0 ≤ polygonLength γ P := by
      unfold polygonLength
      exact Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
    have hpL : ENNReal.ofReal (polygonLength γ P) ≤ curveLength γ a b :=
      le_sSup (Set.mem_range_self P)
    have hreal := ENNReal.toReal_mono hLtop hpL
    rw [ENNReal.toReal_ofReal hp] at hreal
    change speedIntegral γ a b ≤ polygonLength γ P+2*ε*(b-a) at hsum
    linarith
  have hreal : speedIntegral γ a b ≤ (curveLength γ a b).toReal := by
    by_contra! h
    let ε := (speedIntegral γ a b-(curveLength γ a b).toReal)/(4*(b-a))
    have hε : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
    have hh := happrox ε hε
    have he : 2*ε*(b-a)=(speedIntegral γ a b-(curveLength γ a b).toReal)/2 := by
      dsimp [ε]
      have hba : b-a ≠ 0 := sub_ne_zero.mpr hab.ne'
      field_simp [hba]
      <;> ring
    rw [he] at hh
    linarith
  calc
    ENNReal.ofReal (speedIntegral γ a b) ≤ ENNReal.ofReal ((curveLength γ a b).toReal) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = _ := ENNReal.ofReal_toReal hLtop

-- CUR-T-2.2: actual polygonal length formula for globally C¹ curves.
-- The manuscript's interval-local smooth extension still needs a wrapper.
theorem t2_2_global_C1_length {n : ℕ} (γ : ℝ → V n) (a b : ℝ)
    (hab : a < b) (hγ : Differentiable ℝ γ) (hd : Continuous (deriv γ)) :
    curveLength γ a b = ENNReal.ofReal (speedIntegral γ a b) :=
  le_antisymm (length_le_speedIntegral γ a b hγ hd)
    (speedIntegral_le_length γ a b hab hγ hd)


/-! Taylor expansions of actual curves and normal sections. -/

open Asymptotics in
theorem taylor_three_curve {n : ℕ} (α : ℝ → V n) (s : ℝ)
    (hα : ContDiff ℝ 3 α) :
    (fun x => α x - (α s + (x-s) • deriv α s +
      ((x-s)^2/2) • deriv (deriv α) s +
      ((x-s)^3/6) • deriv (deriv (deriv α)) s))
      =o[𝓝 s] (fun x => (x-s)^3) := by
  have h := taylor_isLittleO_univ (x₀ := s) hα
  have he (x : ℝ) : taylorWithinEval α 3 univ s x =
      α s + (x-s) • deriv α s + ((x-s)^2/2) • deriv (deriv α) s +
        ((x-s)^3/6) • deriv (deriv (deriv α)) s := by
    rw [taylorWithinEval_succ α 2,taylorWithinEval_succ α 1,
      taylorWithinEval_succ α 0,taylor_within_zero_eval]
    simp only [iteratedDerivWithin_univ,iteratedDeriv_succ,iteratedDeriv_one]
    funext i
    norm_num [Nat.factorial]
    <;> ring
  simpa only [he] using h

-- CUR-P-4.5: the third derivative is derived by differentiating the
-- Frenet tangent equation, not postulated as a Taylor coefficient.
theorem frenet_third_derivative (α T N B : ℝ → V3) (κ τ : ℝ → ℝ)
    (s : ℝ) (hT : deriv α = T)
    (hTN : deriv T = fun x => κ x • N x)
    (hκ : DifferentiableAt ℝ κ s)
    (hN : HasDerivAt N ((-κ s) • T s + τ s • B s) s) :
    deriv (deriv (deriv α)) s =
      (-(κ s)^2) • T s + deriv κ s • N s + (κ s*τ s) • B s := by
  rw [hT,hTN]
  have h := (hκ.hasDerivAt.smul hN).deriv
  change deriv (fun x => κ x • N x) s = _ at h
  rw [h]
  funext i
  change κ s * (-κ s*T s i+τ s*B s i) + deriv κ s * N s i =
    -(κ s)^2*T s i+deriv κ s*N s i+(κ s*τ s)*B s i
  ring

open Asymptotics in
theorem p4_5_frenet_taylor (α T N B : ℝ → V3) (κ τ : ℝ → ℝ)
    (s : ℝ) (hα : ContDiff ℝ 3 α) (hT : deriv α=T)
    (hTN : deriv T=fun x => κ x • N x) (hκ : DifferentiableAt ℝ κ s)
    (hN : HasDerivAt N ((-κ s) • T s+τ s • B s) s) :
    (fun x => α x-(α s+(x-s) • T s+
      ((x-s)^2/2) • (κ s • N s)+((x-s)^3/6) •
      ((-(κ s)^2) • T s+deriv κ s • N s+(κ s*τ s) • B s)))
      =o[𝓝 s] (fun x => (x-s)^3) := by
  have h := taylor_three_curve α s hα
  have h2 : deriv (deriv α) s = κ s • N s := by rw [hT,hTN]
  rw [frenet_third_derivative α T N B κ τ s hT hTN hκ hN,h2,hT] at h
  exact h

open Asymptotics in
theorem taylor_two_scalar (f : ℝ → ℝ) (s : ℝ) (hf : ContDiff ℝ 2 f) :
    (fun x => f x-(f s+(x-s)*deriv f s+
      ((x-s)^2/2)*deriv (deriv f) s)) =o[𝓝 s] (fun x => (x-s)^2) := by
  have h := taylor_isLittleO_univ (x₀ := s) hf
  have he (x : ℝ) : taylorWithinEval f 2 univ s x =
      f s+(x-s)*deriv f s+((x-s)^2/2)*deriv (deriv f) s := by
    rw [taylorWithinEval_succ f 1,taylorWithinEval_succ f 0,taylor_within_zero_eval]
    simp only [iteratedDerivWithin_univ,iteratedDeriv_succ,iteratedDeriv_one,smul_eq_mul]
    norm_num [Nat.factorial] <;> ring <;> simp
  simpa only [he] using h

-- CUR-P-11.12: derive the actual scalar normal Taylor expansion from
-- the derivatives of a surface section.  The identification of the
-- second derivative with the second form in arbitrary charts is separate.
open Asymptotics in
theorem p11_12_section_taylor (γ : ℝ → V3) (n : V3)
    (hγ : ContDiff ℝ 2 γ) (horth : dot (deriv γ 0) n=0) :
    (fun t => dot (γ t-γ 0) n -
      (t^2/2)*dot (deriv (deriv γ) 0) n) =o[𝓝 (0:ℝ)] (fun t => t^2) := by
  let f := fun t => dot (γ t-γ 0) n
  have hf : ContDiff ℝ 2 f := by unfold f dot; fun_prop
  have hd : deriv f = fun t => dot (deriv γ t) n := by
    funext t
    have h := hasDerivAt_dot
      (((hγ.differentiable (by norm_num) t).hasDerivAt).sub_const (γ 0))
      (hasDerivAt_const t n)
    simpa [f,dot] using h.deriv
  have hdd : deriv (deriv f) 0=dot (deriv (deriv γ) 0) n := by
    rw [hd]
    have h := hasDerivAt_dot ((hγ.differentiable_deriv_two 0).hasDerivAt)
      (hasDerivAt_const (0:ℝ) n)
    simpa [dot] using h.deriv
  have h0 : f 0=0 := by simp [f,dot]
  have h1 : deriv f 0=0 := by rw [hd]; exact horth
  simpa only [h0,h1,hdd,sub_zero,mul_zero,zero_add,add_zero] using
    (taylor_two_scalar f 0 hf)

/-! Similarities. Use the determinant of a genuine orthogonal matrix
and derive the transformation of the triple product. -/

def columns3 (u v w : V3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ![u i,v i,w i] j

theorem triple_eq_det_columns (u v w : V3) :
    triple u v w = (columns3 u v w).det := by
  rw [Matrix.det_fin_three]
  simp [triple,dot3,cross,columns3]
  <;> ring

theorem columns3_mul (Q : Matrix (Fin 3) (Fin 3) ℝ) (u v w : V3) :
    columns3 (Q.mulVec u) (Q.mulVec v) (Q.mulVec w) = Q*columns3 u v w := by
  ext i j
  fin_cases j <;> simp [columns3,Matrix.mul_apply,Matrix.mulVec,dotProduct]

theorem triple_mulVec (Q : Matrix (Fin 3) (Fin 3) ℝ) (u v w : V3) :
    triple (Q.mulVec u) (Q.mulVec v) (Q.mulVec w) = Q.det*triple u v w := by
  rw [triple_eq_det_columns,columns3_mul,Matrix.det_mul,← triple_eq_det_columns]

theorem dot_mulVec_orthogonal (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose*Q=1) (u v : V3) :
    dot (Q.mulVec u) (Q.mulVec v)=dot u v := by
  change dotProduct (Q.mulVec u) (Q.mulVec v)=dotProduct u v
  rw [← Matrix.vecMul_transpose,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]
  rw [hQ]
  simp

theorem enorm_mulVec_orthogonal (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose*Q=1) (u : V3) :
    enorm (Q.mulVec u)=enorm u := by
  unfold enorm sqnorm
  rw [dot_mulVec_orthogonal Q hQ]

theorem cross_sqnorm_mulVec_orthogonal (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose*Q=1) (u v : V3) :
    sqnorm (cross (Q.mulVec u) (Q.mulVec v))=sqnorm (cross u v) := by
  rw [lagrange_identity,lagrange_identity]
  simp only [sqnorm,dot_mulVec_orthogonal Q hQ]

theorem cross_scale_both (a : ℝ) (u v : V3) :
    cross (a • u) (a • v)=a^2 • cross u v := by
  funext i
  fin_cases i <;> simp [cross] <;> ring

-- CUR-P-4.11: curvature and torsion of a transformed three-jet.
-- Translation has no derivative; the actual derivative bridge follows.
theorem p4_11_similarity_jet (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose*Q=1) (a : ℝ) (ha : 0<a) (v w z : V3) :
    spatialCurvature (a • Q.mulVec v) (a • Q.mulVec w)=
      a⁻¹*spatialCurvature v w ∧
    spatialTorsion (a • Q.mulVec v) (a • Q.mulVec w) (a • Q.mulVec z)=
      (a⁻¹*Q.det)*spatialTorsion v w z := by
  have hc := cross_sqnorm_mulVec_orthogonal Q hQ v w
  have hcn : enorm (cross (Q.mulVec v) (Q.mulVec w))=enorm (cross v w) :=
    congrArg Real.sqrt hc
  constructor
  · unfold spatialCurvature
    rw [cross_scale_both,enorm_smul,enorm_smul,hcn,enorm_mulVec_orthogonal Q hQ,
      abs_of_pos ha,abs_of_nonneg (sq_nonneg a),mul_pow]
    by_cases h : enorm v=0
    · simp [h]
    · field_simp [ha.ne',h] <;> ring
  · unfold spatialTorsion triple
    rw [cross_scale_both,dot_smul_left,dot_smul_right,sqnorm_smul,hc]
    change a^2*(a*triple (Q.mulVec v) (Q.mulVec w) (Q.mulVec z)) /
      ((a^2)^2*sqnorm (cross v w)) =
        a⁻¹*Q.det*(triple v w z/sqnorm (cross v w))
    rw [triple_mulVec]
    by_cases h : sqnorm (cross v w)=0
    · simp [h]
    · field_simp [ha.ne',h] <;> ring

def similarityLinear (Q : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) : V3 →L[ℝ] V3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => a • Q.mulVec v
      map_add' := by intro u v; simp [Matrix.mulVec_add,smul_add]
      map_smul' := by
        intro c v
        rw [Matrix.mulVec_smul,smul_smul,smul_smul,mul_comm a c]
        rfl }

theorem similarity_derivative (Q : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ)
    (b : V3) (γ : ℝ → V3) (t : ℝ) (hγ : DifferentiableAt ℝ γ t) :
    deriv (fun s => similarityLinear Q a (γ s)+b) t =
      similarityLinear Q a (deriv γ t) :=
  (((similarityLinear Q a).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).add_const b).deriv

/-! The coordinate equations are invariant under equal metric fields
in the same coordinate domain. Unlike just assuming equal Christoffel
symbols, here equality follows from the derivatives of the metric. -/

def chartChristoffel (X : V2 → V3) (q : V2) : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  christoffel (chartMetric X q)⁻¹
    (fun i j l => coordinateDerivative (fun x => chartMetric X x j l) i q)

theorem chartChristoffel_eq_of_metric_germ (X Y : V2 → V3) (q : V2)
    (h : chartMetric X =ᶠ[𝓝 q] chartMetric Y) :
    chartChristoffel X q = chartChristoffel Y q := by
  have h0 := h.self_of_nhds
  have h1 : (fun i j l => coordinateDerivative (fun x => chartMetric X x j l) i q) =
      (fun i j l => coordinateDerivative (fun x => chartMetric Y x j l) i q) := by
    funext i j l
    have he : (fun x => chartMetric X x j l) =ᶠ[𝓝 q] (fun x => chartMetric Y x j l) := by
      filter_upwards [h] with x hx
      rw [hx]
    unfold coordinateDerivative
    rw [he.fderiv_eq]
  unfold chartChristoffel
  rw [h0,h1]

-- CUR-C-15.6: equality of the actual coordinate metric fields implies
-- equality of the geodesic residuals at every point of the overlap.
theorem c15_6_equal_metric_residual (X Y : V2 → V3) (q v a : V2)
    (h : chartMetric X =ᶠ[𝓝 q] chartMetric Y) :
    geodesicResidual (chartChristoffel X q) v a=0 ↔
      geodesicResidual (chartChristoffel Y q) v a=0 := by
  rw [chartChristoffel_eq_of_metric_germ X Y q h]


/-! Linear systems on compact time intervals. A single Picard radius
estimate yields a time bound independent of the initial value.
Bisection and genuine derivative gluing then give existence on the
whole compact interval, without an a priori bounded solution. -/

section LinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def LinearSolutionOn (A : ℝ → E →L[ℝ] E) (I : Set ℝ)
    (y : ℝ → E) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt y (A t (y t)) I t

theorem linear_short_interval (A : ℝ → E →L[ℝ] E) (a b t₀ : ℝ)
    (ht₀ : t₀ ∈ Icc a b) (x₀ : E) (K : ℝ≥0)
    (hA : ContinuousOn A (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    (hshort : 2*(K:ℝ)*(b-a) ≤ 1) :
    ∃ y : ℝ → E, y t₀=x₀ ∧ LinearSolutionOn A (Icc a b) y := by
  let R : ℝ≥0 := ‖x₀‖₊+1
  let L : ℝ≥0 := 2*K*R
  let t : Icc a b := ⟨t₀,ht₀⟩
  have hp : IsPicardLindelof (fun s x => A s x) t x₀ R 0 L K := by
    constructor
    · intro s hs
      exact ((ContinuousLinearMap.opNorm_le_iff_lipschitzWith).mp (hK s hs)).lipschitzOnWith
    · intro x hx
      exact hA.clm_apply continuousOn_const
    · intro s hs x hx
      have hxr : ‖x-x₀‖ ≤ R := by simpa [Metric.mem_closedBall,dist_eq_norm] using hx
      have hxn : ‖x‖ ≤ 2*(R:ℝ) := by
        have hh := norm_add_le (x-x₀) x₀
        rw [sub_add_cancel] at hh
        have hR : (R:ℝ)=‖x₀‖+1 := by simp [R]
        linarith
      calc
        ‖A s x‖ ≤ ‖A s‖*‖x‖ := (A s).le_opNorm x
        _ ≤ (K:ℝ)*(2*(R:ℝ)) :=
          mul_le_mul (hK s hs) hxn (norm_nonneg _) K.coe_nonneg
        _ = (L:ℝ) := by simp [L]; ring
    · change (L:ℝ)*max (b-t₀) (t₀-a) ≤ (R:ℝ)-0
      have hmax : max (b-t₀) (t₀-a) ≤ b-a :=
        max_le (by linarith [ht₀.1]) (by linarith [ht₀.2])
      calc
        (L:ℝ)*max (b-t₀) (t₀-a) ≤ (L:ℝ)*(b-a) :=
          mul_le_mul_of_nonneg_left hmax L.coe_nonneg
        _ = (R:ℝ)*(2*(K:ℝ)*(b-a)) := by simp [L]; ring
        _ ≤ (R:ℝ)*1 := mul_le_mul_of_nonneg_left hshort R.coe_nonneg
        _ = _ := by ring
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

theorem linear_glue_intervals (A : ℝ → E →L[ℝ] E) {a c b : ℝ}
    (hac : a≤c) (hcb : c≤b) (y z : ℝ → E)
    (hy : LinearSolutionOn A (Icc a c) y)
    (hz : LinearSolutionOn A (Icc c b) z)
    (he : y c=z c) :
    ∃ w : ℝ → E, EqOn w y (Icc a c) ∧ EqOn w z (Icc c b) ∧
      LinearSolutionOn A (Icc a b) w := by
  let w := fun t => if t≤c then y t else z t
  have hwy : EqOn w y (Icc a c) := by
    intro t ht
    exact if_pos ht.2
  have hwz : EqOn w z (Icc c b) := by
    intro t ht
    dsimp [w]
    by_cases h : t≤c
    · have ht' : t=c := le_antisymm h ht.1
      subst t
      rw [if_pos le_rfl,he]
    · exact if_neg h
  refine ⟨w,hwy,hwz,?_⟩
  intro t ht
  rcases lt_trichotomy t c with hlt | heq | hgt
  · have htc : t ∈ Icc a c := ⟨ht.1,hlt.le⟩
    have hd := (hy t htc).congr_of_mem hwy htc
    rw [← hwy htc] at hd
    apply hd.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds hlt)] with s hs hsc
    exact ⟨hs.1,hsc.le⟩
  · subst t
    have htc₁ : c ∈ Icc a c := ⟨hac,le_rfl⟩
    have htc₂ : c ∈ Icc c b := ⟨le_rfl,hcb⟩
    have hd₁ := (hy c htc₁).congr_of_mem hwy htc₁
    have hd₂ := (hz c htc₂).congr_of_mem hwz htc₂
    rw [← hwy htc₁] at hd₁
    rw [← hwz htc₂] at hd₂
    have hh := hd₁.union hd₂
    apply hh.mono
    intro s hs
    by_cases hsc : s≤c
    · left; exact ⟨hs.1,hsc⟩
    · right; exact ⟨le_of_lt (lt_of_not_ge hsc),hs.2⟩
  · have htc : t ∈ Icc c b := ⟨hgt.le,ht.2⟩
    have hd := (hz t htc).congr_of_mem hwz htc
    rw [← hwz htc] at hd
    apply hd.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds hgt)] with s hs hsc
    exact ⟨hsc.le,hs.2⟩

theorem linear_interval_pow_bound (A : ℝ → E →L[ℝ] E) (K : ℝ≥0)
    (n : ℕ) (a b t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b) (x₀ : E)
    (hA : ContinuousOn A (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    (hlen : 2*(K:ℝ)*(b-a) ≤ (2:ℝ)^n) :
    ∃ y : ℝ → E, y t₀=x₀ ∧ LinearSolutionOn A (Icc a b) y := by
  induction n generalizing a b t₀ x₀ with
  | zero =>
    exact linear_short_interval A a b t₀ ht₀ x₀ K hA hK (by simpa using hlen)
  | succ n ih =>
    let c := (a+b)/2
    have hab : a≤b := ht₀.1.trans ht₀.2
    have hac : a≤c := by dsimp [c]; linarith
    have hcb : c≤b := by dsimp [c]; linarith
    have hl : Icc a c ⊆ Icc a b := fun t ht => ⟨ht.1,ht.2.trans hcb⟩
    have hr : Icc c b ⊆ Icc a b := fun t ht => ⟨hac.trans ht.1,ht.2⟩
    have hll : 2*(K:ℝ)*(c-a) ≤ (2:ℝ)^n := by
      rw [pow_succ] at hlen
      dsimp [c]
      nlinarith only [hlen]
    have hrr : 2*(K:ℝ)*(b-c) ≤ (2:ℝ)^n := by
      rw [pow_succ] at hlen
      dsimp [c]
      nlinarith only [hlen]
    by_cases htc : t₀≤c
    · have ht : t₀ ∈ Icc a c := ⟨ht₀.1,htc⟩
      obtain ⟨y,hy₀,hy⟩ := ih a c t₀ ht x₀ (hA.mono hl)
        (fun t ht => hK t (hl ht)) hll
      obtain ⟨z,hz₀,hz⟩ := ih c b c ⟨le_rfl,hcb⟩ (y c) (hA.mono hr)
        (fun t ht => hK t (hr ht)) hrr
      obtain ⟨w,hwy,hwz,hw⟩ := linear_glue_intervals A hac hcb y z hy hz hz₀.symm
      exact ⟨w,(hwy ht).trans hy₀,hw⟩
    · have ht : t₀ ∈ Icc c b := ⟨le_of_lt (lt_of_not_ge htc),ht₀.2⟩
      obtain ⟨z,hz₀,hz⟩ := ih c b t₀ ht x₀ (hA.mono hr)
        (fun t ht => hK t (hr ht)) hrr
      obtain ⟨y,hy₀,hy⟩ := ih a c c ⟨hac,le_rfl⟩ (z c) (hA.mono hl)
        (fun t ht => hK t (hl ht)) hll
      obtain ⟨w,hwy,hwz,hw⟩ := linear_glue_intervals A hac hcb y z hy hz hy₀
      exact ⟨w,(hwz ht).trans hz₀,hw⟩

-- CUR-P-5.2: existence on an arbitrary compact interval for a continuous
-- linear operator coefficient. No restriction on the size of the interval.
theorem p5_2_compact_linear_exists (A : ℝ → E →L[ℝ] E) (a b t₀ : ℝ)
    (ht₀ : t₀ ∈ Icc a b) (x₀ : E) (hA : ContinuousOn A (Icc a b)) :
    ∃ y : ℝ → E, y t₀=x₀ ∧ LinearSolutionOn A (Icc a b) y := by
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc a b).Nonempty from ⟨t₀,ht₀⟩) hA.norm
  let K := ‖A p‖₊
  have hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K := fun t ht => hmax ht
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*(K:ℝ)*(b-a)) (by norm_num : (1:ℝ)<2)
  exact linear_interval_pow_bound A K n a b t₀ ht₀ x₀ hA hK hn.le

-- Uniqueness in the relative interior, using the compact-interval bound
-- on the operator norm. Endpoints follow by continuous extension.
theorem p5_2_open_linear_unique (A : ℝ → E →L[ℝ] E) (a b t₀ : ℝ)
    (ht₀ : t₀ ∈ Ioo a b) (hA : ContinuousOn A (Icc a b))
    (y z : ℝ → E)
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (A t (y t)) t)
    (hz : ∀ t ∈ Ioo a b, HasDerivAt z (A t (z t)) t)
    (h₀ : y t₀=z t₀) : EqOn y z (Ioo a b) := by
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc a b).Nonempty from ⟨t₀,Ioo_subset_Icc_self ht₀⟩) hA.norm
  let K := ‖A p‖₊
  apply ODE_solution_unique_of_mem_Ioo
    (v := fun t x => A t x) (s := fun _ => univ) (K := K) _ ht₀ _ _ h₀
  · intro t ht
    exact ((ContinuousLinearMap.opNorm_le_iff_lipschitzWith).mp
      (hmax (Ioo_subset_Icc_self ht))).lipschitzOnWith
  · exact fun t ht => ⟨hy t ht,trivial⟩
  · exact fun t ht => ⟨hz t ht,trivial⟩

-- The actual matrix differential equation is a linear system on Mat3.
def rightMatrixOperator (A : Mat3) : Mat3 →L[ℝ] Mat3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => matProd Y A
      map_add' := by intro Y Z; funext i j; simp [matProd,Fin.sum_univ_succ]; ring
      map_smul' := by intro c Y; funext i j; simp [matProd,Fin.sum_univ_succ]; ring }

theorem rightMatrixOperator_continuous : Continuous rightMatrixOperator := by
  let L : Mat3 →ₗ[ℝ] (Mat3 →L[ℝ] Mat3) :=
    { toFun := rightMatrixOperator
      map_add' := by intro A B; ext Y i j; exact congrFun (congrFun (matProd_add_right Y A B) i) j
      map_smul' := by intro c A; ext Y i j; simp [rightMatrixOperator,matProd,Fin.sum_univ_succ]; ring }
  exact L.continuous_of_finiteDimensional

theorem p5_2_matrix_compact_exists (A : ℝ → Mat3) (a b t₀ : ℝ)
    (ht₀ : t₀ ∈ Icc a b) (Y₀ : Mat3) (hA : ContinuousOn A (Icc a b)) :
    ∃ Y : ℝ → Mat3, Y t₀=Y₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt Y (matProd (Y t) (A t)) (Icc a b) t := by
  exact p5_2_compact_linear_exists (rightMatrixOperator ∘ A) a b t₀ ht₀ Y₀
    (rightMatrixOperator_continuous.comp_continuousOn hA)

end LinearODE

-- CUR-P-15.3: local existence in addition to previously proved uniqueness.
theorem local_smooth_system_exists {n : ℕ} (f : V n → V n) (y₀ : V n)
    (hf : ContDiffAt ℝ 1 f y₀) :
    ∃ y : ℝ → V n, y 0=y₀ ∧ ∃ ε>0,
      ∀ t ∈ Ioo (-ε) ε, HasDerivAt y (f (y t)) t := by
  obtain ⟨y,hy,ε,hε,h⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (0:ℝ)
  exact ⟨y,hy,ε,hε,by simpa using h⟩


/-! Coherent gluing of compact linear solutions to an arbitrary real
interval, including its possible finite endpoints. -/

section LinearODEGlobal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem linearSolutionOn_mono (A : ℝ → E →L[ℝ] E) {I J : Set ℝ}
    (y : ℝ → E) (h : LinearSolutionOn A I y) (hJI : J⊆I) :
    LinearSolutionOn A J y :=
  fun t ht => (h t (hJI ht)).mono hJI

theorem linear_compact_unique (A : ℝ → E →L[ℝ] E) (a b t₀ : ℝ)
    (ht₀ : t₀ ∈ Icc a b) (hA : ContinuousOn A (Icc a b))
    (y z : ℝ → E) (hy : LinearSolutionOn A (Icc a b) y)
    (hz : LinearSolutionOn A (Icc a b) z) (h₀ : y t₀=z t₀) :
    EqOn y z (Icc a b) := by
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc a b).Nonempty from ⟨t₀,ht₀⟩) hA.norm
  let K := ‖A p‖₊
  have hLip : ∀ t ∈ Icc a b, LipschitzOnWith K (A t) univ := by
    intro t ht
    exact ((ContinuousLinearMap.opNorm_le_iff_lipschitzWith).mp
      (hmax ht)).lipschitzOnWith
  have hyc : ContinuousOn y (Icc a b) := HasDerivWithinAt.continuousOn hy
  have hzc : ContinuousOn z (Icc a b) := HasDerivWithinAt.continuousOn hz
  have hright : Icc t₀ b⊆Icc a b := fun t ht => ⟨ht₀.1.trans ht.1,ht.2⟩
  have hleft : Icc a t₀⊆Icc a b := fun t ht => ⟨ht.1,ht.2.trans ht₀.2⟩
  have hr (f : ℝ → E) (hf : LinearSolutionOn A (Icc a b) f) :
      ∀ t ∈ Ico t₀ b, HasDerivWithinAt f (A t (f t)) (Ici t) t := by
    intro t ht
    have htI : t ∈ Icc a b := ⟨ht₀.1.trans ht.1,ht.2.le⟩
    apply (hf t htI).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds ht.2)] with s hs hsb
    exact ⟨htI.1.trans hs,hsb.le⟩
  have hl (f : ℝ → E) (hf : LinearSolutionOn A (Icc a b) f) :
      ∀ t ∈ Ioc a t₀, HasDerivWithinAt f (A t (f t)) (Iic t) t := by
    intro t ht
    have htI : t ∈ Icc a b := ⟨ht.1.le,ht.2.trans ht₀.2⟩
    apply (hf t htI).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds ht.1)] with s hs hsa
    exact ⟨hsa.le,hs.trans htI.2⟩
  have heR : EqOn y z (Icc t₀ b) := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun t x => A t x) (s := fun _ => univ) (K := K)
      (fun t ht => hLip t (hright ⟨ht.1,ht.2.le⟩))
      (hyc.mono hright) (hr y hy) (fun _ _ => trivial)
      (hzc.mono hright) (hr z hz) (fun _ _ => trivial) h₀
  have heL : EqOn y z (Icc a t₀) := by
    apply ODE_solution_unique_of_mem_Icc_left
      (v := fun t x => A t x) (s := fun _ => univ) (K := K)
      (fun t ht => hLip t (hleft ⟨ht.1.le,ht.2⟩))
      (hyc.mono hleft) (hl y hy) (fun _ _ => trivial)
      (hzc.mono hleft) (hl z hz) (fun _ _ => trivial) h₀
  intro t ht
  by_cases h : t≤t₀
  · exact heL ⟨ht.1,h⟩
  · exact heR ⟨le_of_lt (lt_of_not_ge h),ht.2⟩

-- Every point of an interval has a compact subinterval containing that
-- point and the initial point, and forming a relative neighborhood.
theorem interval_compact_nhds (I : Set ℝ)
    (hI : ∀ a ∈ I, ∀ b ∈ I, Icc a b ⊆ I)
    (s t : ℝ) (hs : s∈I) (ht : t∈I) :
    ∃ a b : ℝ, a∈I ∧ b∈I ∧ s∈Icc a b ∧ t∈Icc a b ∧
      Icc a b ⊆ I ∧ Icc a b ∈ 𝓝[I] t := by
  have ha : ∃ a∈I, a ≤ s ∧ a ≤ t ∧ Ici a ∈ 𝓝[I] t := by
    by_cases h : ∃ a∈I, a<t
    · obtain ⟨u,hu,hut⟩ := h
      let a := min u s
      have haI : a∈I := by
        rcases min_choice u s with h|h
        · rw [show a=u from h]; exact hu
        · rw [show a=s from h]; exact hs
      have hat : a<t := lt_of_le_of_lt (min_le_left _ _) hut
      exact ⟨a,haI,min_le_right _ _,hat.le,
        mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hat)⟩
    · have hle : ∀ x∈I, t ≤ x := by
        intro x hx
        exact le_of_not_gt (fun hxt => h ⟨x,hx,hxt⟩)
      exact ⟨t,ht,hle s hs,le_rfl,
        mem_of_superset self_mem_nhdsWithin (fun x hx => hle x hx)⟩
  have hb : ∃ b∈I, s ≤ b ∧ t ≤ b ∧ Iic b ∈ 𝓝[I] t := by
    by_cases h : ∃ b∈I, t<b
    · obtain ⟨u,hu,htu⟩ := h
      let b := max u s
      have hbI : b∈I := by
        rcases max_choice u s with h|h
        · rw [show b=u from h]; exact hu
        · rw [show b=s from h]; exact hs
      have htb : t<b := lt_of_lt_of_le htu (le_max_left _ _)
      exact ⟨b,hbI,le_max_right _ _,htb.le,
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htb)⟩
    · have hle : ∀ x∈I, x ≤ t := by
        intro x hx
        exact le_of_not_gt (fun htx => h ⟨x,hx,htx⟩)
      exact ⟨t,ht,hle s hs,le_rfl,
        mem_of_superset self_mem_nhdsWithin (fun x hx => hle x hx)⟩
  obtain ⟨a,ha,has,hat,hna⟩ := ha
  obtain ⟨b,hb,hsb,htb,hnb⟩ := hb
  exact ⟨a,b,ha,hb,⟨has,hsb⟩,⟨hat,htb⟩,hI a ha b hb,inter_mem hna hnb⟩

-- The pointwise chosen compact solutions agree on every compact
-- subinterval containing the initial point. This is the global
-- solution, not merely the assertion of local existence.
theorem p5_2_interval_linear_exists_unique (A : ℝ → E →L[ℝ] E)
    (I : Set ℝ) (hI : ∀ a ∈ I, ∀ b ∈ I, Icc a b ⊆ I)
    (s : ℝ) (hs : s∈I) (x₀ : E) (hA : ContinuousOn A I) :
    ∃ y : ℝ → E, y s=x₀ ∧ LinearSolutionOn A I y ∧
      ∀ z : ℝ → E, z s=x₀ → LinearSolutionOn A I z → EqOn z y I := by
  classical
  have hsub (t : I) : Icc (min s (t:ℝ)) (max s (t:ℝ)) ⊆ I := by
    rcases min_choice s (t:ℝ) with hl|hl <;>
      rcases max_choice s (t:ℝ) with hr|hr <;>
      rw [hl,hr] <;> apply hI <;> first | exact hs | exact t.property
  have hsol (t : I) : ∃ y : ℝ → E, y s=x₀ ∧
      LinearSolutionOn A (Icc (min s (t:ℝ)) (max s (t:ℝ))) y :=
    p5_2_compact_linear_exists A _ _ s ⟨min_le_left _ _,le_max_left _ _⟩ x₀
      (hA.mono (hsub t))
  choose u hu₀ hu using hsol
  let y : ℝ → E := fun t => if ht : t∈I then u ⟨t,ht⟩ t else 0
  have hys : y s=x₀ := by
    simp only [y,dif_pos hs,hu₀]
  have hcohere (a b : ℝ) (hJ : Icc a b ⊆ I) (hsJ : s∈Icc a b)
      (w : ℝ → E) (hw₀ : w s=x₀) (hw : LinearSolutionOn A (Icc a b) w) :
      EqOn y w (Icc a b) := by
    intro t ht
    have htI := hJ ht
    have hJt : Icc (min s t) (max s t) ⊆ Icc a b := by
      intro x hx
      exact ⟨(le_min hsJ.1 ht.1).trans hx.1,hx.2.trans (max_le hsJ.2 ht.2)⟩
    have he := linear_compact_unique A (min s t) (max s t) s
      ⟨min_le_left _ _,le_max_left _ _⟩ (hA.mono (hsub ⟨t,htI⟩))
      (u ⟨t,htI⟩) w (hu ⟨t,htI⟩)
      (linearSolutionOn_mono A w hw hJt) ((hu₀ ⟨t,htI⟩).trans hw₀.symm)
    simp only [y,dif_pos htI]
    exact he ⟨min_le_right _ _,le_max_right _ _⟩
  refine ⟨y,hys,?_,?_⟩
  · intro t ht
    obtain ⟨a,b,ha,hb,hsJ,htJ,hJ,hn⟩ := interval_compact_nhds I hI s t hs ht
    obtain ⟨w,hw₀,hw⟩ := p5_2_compact_linear_exists A a b s hsJ x₀ (hA.mono hJ)
    have he := hcohere a b hJ hsJ w hw₀ hw
    have hd := (hw t htJ).congr_of_mem he htJ
    rw [← he htJ] at hd
    exact hd.mono_of_mem_nhdsWithin hn
  · intro z hz₀ hz t ht
    let a := min s t
    let b := max s t
    have hJ : Icc a b ⊆ I := hsub ⟨t,ht⟩
    have hJ₀ : s∈Icc a b := ⟨min_le_left _ _,le_max_left _ _⟩
    have he := hcohere a b hJ hJ₀ z hz₀ (linearSolutionOn_mono A z hz hJ)
    exact (he ⟨min_le_right _ _,le_max_right _ _⟩).symm

-- CUR-P-5.2: the whole interval matrix system, with uniqueness as EqOn
-- (values outside the interval are intentionally not constrained).
theorem p5_2_matrix_interval (A : ℝ → Mat3) (I : Set ℝ)
    (hI : ∀ a ∈ I, ∀ b ∈ I, Icc a b ⊆ I)
    (s : ℝ) (hs : s∈I) (Y₀ : Mat3) (hA : ContinuousOn A I) :
    ∃ Y : ℝ → Mat3, Y s=Y₀ ∧
      (∀ t ∈ I, HasDerivWithinAt Y (matProd (Y t) (A t)) I t) ∧
      ∀ Z : ℝ → Mat3, Z s=Y₀ →
        (∀ t ∈ I, HasDerivWithinAt Z (matProd (Z t) (A t)) I t) →
        EqOn Z Y I := by
  exact p5_2_interval_linear_exists_unique (rightMatrixOperator ∘ A) I hI s hs Y₀
    (rightMatrixOperator_continuous.comp_continuousOn hA)

end LinearODEGlobal


/-! Reconstruction of Frenet frames and curves on an open interval.
Orthogonality and positive orientation are conclusions of the ODE,
not additional assumptions on the chosen solution. -/

def frenetCoefficients (k τ : ℝ) : Mat3 := fun i j => frenetMatrix k τ i j

def asMatrix3 (F : Mat3) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of F

def transpose3 (F : Mat3) : Mat3 := fun i j => F j i

def frameColumn (F : Mat3) (j : Fin 3) : V3 := fun i => F i j

def identity3 : Mat3 := (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem frenetMatrix_smooth (κ τ : ℝ → ℝ) (I : Set ℝ)
    (hκ : ContDiffOn ℝ ∞ κ I) (hτ : ContDiffOn ℝ ∞ τ I) :
    ContDiffOn ℝ ∞ (fun t => frenetCoefficients (κ t) (τ t)) I := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [frenetCoefficients,frenetMatrix] <;> fun_prop

theorem frame_matrix_smooth (F A : ℝ → Mat3) (I : Set ℝ) (hI : IsOpen I)
    (hA : ContDiffOn ℝ ∞ A I)
    (hF : ∀ t∈I, HasDerivAt F (matProd (F t) (A t)) t) :
    ContDiffOn ℝ ∞ F I := by
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
  | succ n ih =>
    have hd : DifferentiableOn ℝ F I :=
      fun t ht => (hF t ht).differentiableAt.differentiableWithinAt
    have hp : ContDiffOn ℝ n (fun t => matProd (F t) (A t)) I := by
      have hAn := hA.of_le (show (n:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)
      unfold matProd
      fun_prop
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_deriv_of_isOpen hI).mpr
    refine ⟨hd,by simp,?_⟩
    exact hp.congr (fun t ht => (hF t ht).deriv)

theorem frenet_rowGram_derivative (F : ℝ → Mat3) (t : ℝ)
    (k l : ℝ) (h : HasDerivAt F (matProd (F t) (frenetCoefficients k l)) t)
    (i j : Fin 3) :
    HasDerivAt (fun s => matProd (F s) (transpose3 (F s)) i j) 0 t := by
  have h' := hasDerivAt_pi.mp h
  have hd := hasDerivAt_frameProduct
    (fun a b => (hasDerivAt_pi.mp (h' a)) b)
    (fun a b => (hasDerivAt_pi.mp (h' b)) a) i j
  apply hd.congr_deriv
  change matProd (matProd (F t) (frenetCoefficients k l)) (transpose3 (F t)) i j +
    matProd (F t) (transpose3 (matProd (F t) (frenetCoefficients k l))) i j = 0
  simp [matProd,transpose3,frenetCoefficients,frenetMatrix,Fin.sum_univ_succ]
  <;> ring

theorem frenet_rowGram_constant (F : ℝ → Mat3) (κ τ : ℝ → ℝ)
    (I : Set ℝ) (hI : IsOpen I) (hconn : IsPreconnected I)
    (s : ℝ) (hs : s∈I) (h₀ : F s=identity3)
    (hF : ∀ t∈I, HasDerivAt F (matProd (F t) (frenetCoefficients (κ t) (τ t))) t) :
    ∀ t∈I, matProd (F t) (transpose3 (F t))=identity3 := by
  intro t ht
  funext i j
  let f := fun t => matProd (F t) (transpose3 (F t)) i j
  have hd : ∀ t∈I, HasDerivAt f 0 t :=
    fun t ht => frenet_rowGram_derivative F t (κ t) (τ t) (hF t ht) i j
  have he := hI.is_const_of_deriv_eq_zero hconn (f := f)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) ht hs
  change matProd (F t) (transpose3 (F t)) i j = _
  change matProd (F t) (transpose3 (F t)) i j =
    matProd (F s) (transpose3 (F s)) i j at he
  rw [he,h₀]
  fin_cases i <;> fin_cases j <;>
    simp [identity3,matProd,transpose3,Fin.sum_univ_succ,Matrix.one_apply]

theorem rowGram_to_columnGram (F : Mat3)
    (hF : matProd F (transpose3 F)=identity3) :
    matProd (transpose3 F) F=identity3 := by
  change asMatrix3 F * (asMatrix3 F).transpose=1 at hF
  change (asMatrix3 F).transpose * asMatrix3 F=1
  exact mul_eq_one_comm.mp hF

theorem frameColumn_orthonormal (F : Mat3)
    (hF : matProd (transpose3 F) F=identity3) (i j : Fin 3) :
    dot (frameColumn F i) (frameColumn F j)=identity3 i j :=
  congrFun (congrFun hF i) j

theorem connected_sign_constant {E : Type*} [TopologicalSpace E]
    (I : Set E) (hI : IsPreconnected I) (f : E → ℝ)
    (hf : ContinuousOn f I) (hsgn : ∀ t∈I, f t=1 ∨ f t= -1)
    (s : E) (hs : s∈I) (h₀ : f s=1) :
    ∀ t∈I, f t=1 := by
  have hsub : f '' I⊆Ioi (0:ℝ) ∪ Iio 0 := by
    rintro y ⟨t,ht,rfl⟩
    rcases hsgn t ht with h|h
    · left; rw [h]; norm_num
    · right; rw [h]; norm_num
  have hdis : Disjoint (Ioi (0:ℝ)) (Iio 0) := by
    rw [Set.disjoint_left]
    intro x hx hy
    change 0<x at hx
    change x<0 at hy
    linarith
  rcases IsPreconnected.subset_or_subset isOpen_Ioi isOpen_Iio hdis hsub
      (hI.image f hf) with hp|hn
  · intro t ht
    have hh := hp (show f t∈f '' I from ⟨t,ht,rfl⟩)
    change 0<f t at hh
    rcases hsgn t ht with h|h
    · exact h
    · linarith
  · have hh := hn (show f s∈f '' I from ⟨s,hs,rfl⟩)
    change f s<0 at hh
    linarith

theorem frenet_det_one (F : ℝ → Mat3) (I : Set ℝ) (hI : IsPreconnected I)
    (hf : ContinuousOn F I) (s : ℝ) (hs : s∈I) (h₀ : F s=identity3)
    (hrow : ∀ t∈I, matProd (F t) (transpose3 (F t))=identity3) :
    ∀ t∈I, Matrix.det (asMatrix3 (F t))=1 := by
  let f := fun t => Matrix.det (asMatrix3 (F t))
  have hfc : ContinuousOn f I := by unfold f; simp_rw [Matrix.det_fin_three,asMatrix3,Matrix.of_apply]; fun_prop
  have hs' : f s=1 := by
    change (asMatrix3 (F s)).det=1
    rw [h₀]
    exact Matrix.det_one
  apply connected_sign_constant I hI f hfc _ s hs hs'
  intro t ht
  have h := hrow t ht
  change asMatrix3 (F t) * (asMatrix3 (F t)).transpose=1 at h
  have hh := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at hh
  change f t*f t=1 at hh
  have hfac : (f t-1)*(f t+1)=0 := by nlinarith only [hh]
  rcases mul_eq_zero.mp hfac with h|h
  · left; linarith
  · right; linarith

theorem oriented_columns_cross (F : Mat3)
    (hF : matProd (transpose3 F) F=identity3)
    (hdet : Matrix.det (asMatrix3 F)=1) :
    cross (frameColumn F 0) (frameColumn F 1)=frameColumn F 2 := by
  let T := frameColumn F 0
  let N := frameColumn F 1
  let B := frameColumn F 2
  have hT : sqnorm T=1 := by simpa [T,sqnorm,identity3] using frameColumn_orthonormal F hF 0 0
  have hN : sqnorm N=1 := by simpa [N,sqnorm,identity3] using frameColumn_orthonormal F hF 1 1
  have hB : sqnorm B=1 := by simpa [B,sqnorm,identity3] using frameColumn_orthonormal F hF 2 2
  have hTN : dot T N=0 := by simpa [T,N,identity3,Matrix.one_apply] using frameColumn_orthonormal F hF 0 1
  have hc : sqnorm (cross T N)=1 := by rw [lagrange_identity,hT,hN,hTN]; norm_num
  have he : columns3 T N B=asMatrix3 F := by
    ext i j
    fin_cases j <;> rfl
  have hd : dot (cross T N) B=1 := by
    change triple T N B=1
    rw [triple_eq_det_columns,he,hdet]
  have hz : sqnorm (cross T N-B)=0 := by
    unfold sqnorm
    rw [dot_sub_left,dot_comm (cross T N) (cross T N-B),dot_sub_left,
      dot_comm B (cross T N-B),dot_sub_left,dot_comm B (cross T N)]
    change sqnorm (cross T N)-dot (cross T N) B-
      (dot (cross T N) B-sqnorm B)=0
    rw [hc,hB,hd]
    ring
  exact sub_eq_zero.mp ((sqnorm_eq_zero_iff _).mp hz)

theorem frameColumn_derivative (F : ℝ → Mat3) (t : ℝ) (dF : Mat3)
    (h : HasDerivAt F dF t) (j : Fin 3) :
    HasDerivAt (fun s => frameColumn (F s) j) (frameColumn dF j) t := by
  apply hasDerivAt_pi.mpr
  intro i
  exact (hasDerivAt_pi.mp ((hasDerivAt_pi.mp h) i)) j

theorem frenetColumn_equations (F : Mat3) (k τ : ℝ) :
    frameColumn (matProd F (frenetCoefficients k τ)) 0 = k • frameColumn F 1 ∧
    frameColumn (matProd F (frenetCoefficients k τ)) 1 =
      (-k) • frameColumn F 0+τ • frameColumn F 2 ∧
    frameColumn (matProd F (frenetCoefficients k τ)) 2=(-τ) • frameColumn F 1 := by
  constructor
  · funext i; simp [matProd,frameColumn,frenetCoefficients,frenetMatrix,Fin.sum_univ_succ] <;> ring
  constructor
  · funext i; simp [matProd,frameColumn,frenetCoefficients,frenetMatrix,Fin.sum_univ_succ]; ring
  · funext i; simp [matProd,frameColumn,frenetCoefficients,frenetMatrix,Fin.sum_univ_succ] <;> ring

-- Frame reconstruction on an arbitrary open connected interval from
-- prescribed smooth curvature and torsion, with orientation fixed.
theorem frenet_frame_exists (κ τ : ℝ → ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hconn : IsPreconnected I)
    (hint : ∀ a∈I, ∀ b∈I, Icc a b⊆I)
    (s : ℝ) (hs : s∈I) (hκ : ContDiffOn ℝ ∞ κ I)
    (hτ : ContDiffOn ℝ ∞ τ I) :
    ∃ F : ℝ → Mat3, F s=identity3 ∧ ContDiffOn ℝ ∞ F I ∧
      (∀ t∈I, HasDerivAt F (matProd (F t) (frenetCoefficients (κ t) (τ t))) t) ∧
      (∀ t∈I, matProd (transpose3 (F t)) (F t)=identity3) ∧
      (∀ t∈I, cross (frameColumn (F t) 0) (frameColumn (F t) 1)=frameColumn (F t) 2) := by
  let A := fun t => frenetCoefficients (κ t) (τ t)
  have hA : ContDiffOn ℝ ∞ A I := frenetMatrix_smooth κ τ I hκ hτ
  obtain ⟨F,h₀,hFw,huniq⟩ := p5_2_matrix_interval A I hint s hs identity3 hA.continuousOn
  have hF : ∀ t∈I, HasDerivAt F (matProd (F t) (A t)) t :=
    fun t ht => (hFw t ht).hasDerivAt (hI.mem_nhds ht)
  have hsm := frame_matrix_smooth F A I hI hA hF
  have hrow := frenet_rowGram_constant F κ τ I hI hconn s hs h₀ hF
  have hcol : ∀ t∈I, matProd (transpose3 (F t)) (F t)=identity3 :=
    fun t ht => rowGram_to_columnGram (F t) (hrow t ht)
  have hdet := frenet_det_one F I hconn hsm.continuousOn s hs h₀ hrow
  exact ⟨F,h₀,hsm,hF,hcol,fun t ht => oriented_columns_cross (F t) (hcol t ht) (hdet t ht)⟩

-- CUR-T-5.3, existence part: integrate the actual tangent of the
-- reconstructed frame. The curvature and torsion use their geometric
-- definitions (unit-speed acceleration and derivative of the binormal).
theorem t5_3_curve_exists_open (κ τ : ℝ → ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hconn : IsPreconnected I)
    (hint : ∀ a∈I, ∀ b∈I, Icc a b⊆I)
    (s : ℝ) (hs : s∈I) (p : V3)
    (hκ : ContDiffOn ℝ ∞ κ I) (hτ : ContDiffOn ℝ ∞ τ I)
    (hpos : ∀ t∈I, 0<κ t) :
    ∃ α : ℝ → V3, α s=p ∧ ContDiffOn ℝ ∞ α I ∧
      (∀ t∈I, sqnorm (deriv α t)=1 ∧ enorm (deriv (deriv α) t)=κ t ∧
        torsionFromFrame
          (deriv (fun u => cross (deriv α u) (principalNormal (deriv (deriv α) u))) t)
          (principalNormal (deriv (deriv α) t))=τ t) := by
  obtain ⟨F,h₀,hsm,hF,hcol,hcross⟩ :=
    frenet_frame_exists κ τ I hI hconn hint s hs hκ hτ
  let T := fun t => frameColumn (F t) 0
  let N := fun t => frameColumn (F t) 1
  let B := fun t => frameColumn (F t) 2
  have hTsm : ContDiffOn ℝ ∞ T I := by
    apply contDiffOn_pi.mpr
    intro i
    exact (contDiffOn_pi.mp ((contDiffOn_pi.mp hsm) i)) 0
  have hTd : ∀ t∈I, HasDerivAt T (κ t • N t) t := by
    intro t ht
    exact (frameColumn_derivative F t _ (hF t ht) 0).congr_deriv
      (frenetColumn_equations (F t) (κ t) (τ t)).1
  have hBd : ∀ t∈I, HasDerivAt B ((-τ t) • N t) t := by
    intro t ht
    exact (frameColumn_derivative F t _ (hF t ht) 2).congr_deriv
      (frenetColumn_equations (F t) (κ t) (τ t)).2.2
  have hTunit : ∀ t∈I, sqnorm (T t)=1 := by
    intro t ht
    simpa [T,sqnorm,identity3] using frameColumn_orthonormal (F t) (hcol t ht) 0 0
  have hNunit : ∀ t∈I, sqnorm (N t)=1 := by
    intro t ht
    simpa [N,sqnorm,identity3] using frameColumn_orthonormal (F t) (hcol t ht) 1 1
  let α : ℝ → V3 := fun t => p + ∫ u in s..t, T u
  have hαd : ∀ t∈I, HasDerivAt α (T t) t := by
    intro t ht
    have hsub : uIcc s t⊆I := by
      rw [uIcc]
      rcases min_choice s t with ha|ha <;> rcases max_choice s t with hb|hb <;>
        rw [ha,hb] <;> apply hint <;> assumption
    have hTc := hTsm.continuousOn
    exact (intervalIntegral.integral_hasDerivAt_right
      ((hTc.mono hsub).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter hI hTc t ht)
      (hTc.continuousAt (hI.mem_nhds ht))).const_add p
  have hαsm : ContDiffOn ℝ ∞ α I := by
    apply (contDiffOn_infty_iff_deriv_of_isOpen hI).mpr
    exact ⟨fun t ht => (hαd t ht).differentiableAt.differentiableWithinAt,
      hTsm.congr (fun t ht => (hαd t ht).deriv)⟩
  have hacc : ∀ t∈I, deriv (deriv α) t=κ t • N t := by
    intro t ht
    have he : deriv α =ᶠ[𝓝 t] T := by
      filter_upwards [hI.mem_nhds ht] with u hu
      exact (hαd u hu).deriv
    rw [he.deriv_eq,(hTd t ht).deriv]
  have hnormal : ∀ t∈I, principalNormal (deriv (deriv α) t)=N t := by
    intro t ht
    have hN : enorm (N t)=1 := by simp [enorm,hNunit t ht]
    unfold principalNormal
    rw [hacc t ht,enorm_smul,abs_of_pos (hpos t ht),hN,mul_one,smul_smul,
      inv_mul_cancel₀ (hpos t ht).ne',one_smul]
  refine ⟨α,by simp [α],hαsm,?_⟩
  intro t ht
  refine ⟨by rw [(hαd t ht).deriv]; exact hTunit t ht,?_,?_⟩
  · rw [hacc t ht,enorm_smul,abs_of_pos (hpos t ht)]
    simp [enorm,hNunit t ht]
  · have he : (fun u => cross (deriv α u) (principalNormal (deriv (deriv α) u))) =ᶠ[𝓝 t] B := by
      filter_upwards [hI.mem_nhds ht] with u hu
      rw [(hαd u hu).deriv,hnormal u hu]
      exact hcross u hu
    rw [he.deriv_eq, (hBd t ht).deriv, hnormal t ht]
    unfold torsionFromFrame
    rw [dot_smul_left,show dot (N t) (N t)=1 from hNunit t ht]
    ring


/-! Geometric Frenet data of a given curve and congruence uniqueness. -/

def curveKappa (α : ℝ → V3) (t : ℝ) : ℝ := enorm (deriv (deriv α) t)
def curveNormal (α : ℝ → V3) (t : ℝ) : V3 := principalNormal (deriv (deriv α) t)
def curveBinormal (α : ℝ → V3) (t : ℝ) : V3 := cross (deriv α t) (curveNormal α t)
def curveTau (α : ℝ → V3) (t : ℝ) : ℝ := torsionFromFrame (deriv (curveBinormal α) t) (curveNormal α t)
def curveFrame (α : ℝ → V3) (t : ℝ) : Mat3 :=
  columns3 (deriv α t) (curveNormal α t) (curveBinormal α t)

theorem positive_curvature_normal_smooth (α : ℝ → V3) (I : Set ℝ)
    (hI : IsOpen I) (hα : ContDiffOn ℝ ∞ α I)
    (hpos : ∀ t∈I, 0<curveKappa α t) :
    ContDiffOn ℝ ∞ (curveNormal α) I ∧ ContDiffOn ℝ ∞ (curveKappa α) I := by
  have hT := hα.deriv_of_isOpen hI (m:=∞) (by simp)
  have ha := hT.deriv_of_isOpen hI (m:=∞) (by simp)
  have hs : ContDiffOn ℝ ∞ (fun t => sqnorm (deriv (deriv α) t)) I := by
    unfold sqnorm dot
    fun_prop
  have hsne : ∀ t∈I, sqnorm (deriv (deriv α) t)≠0 := by
    intro t ht hz
    have hp := hpos t ht
    simp [curveKappa,enorm,hz] at hp
  have hk := hs.sqrt hsne
  have hkne : ∀ t∈I, curveKappa α t ≠ 0 := fun t ht => (hpos t ht).ne'
  have hk' : ContDiffOn ℝ ∞ (curveKappa α) I := hk
  refine ⟨?_,hk'⟩
  exact (hk'.inv hkne).smul ha

theorem curveFrame_actual_ode (α : ℝ → V3) (I : Set ℝ)
    (hI : IsOpen I) (hα : ContDiffOn ℝ ∞ α I)
    (hunit : ∀ t∈I, sqnorm (deriv α t)=1)
    (hpos : ∀ t∈I, 0<curveKappa α t) :
    (∀ t∈I, matProd (transpose3 (curveFrame α t)) (curveFrame α t)=identity3) ∧
    (∀ t∈I, Matrix.det (asMatrix3 (curveFrame α t))=1) ∧
    (∀ t∈I, HasDerivAt (curveFrame α)
      (matProd (curveFrame α t) (frenetCoefficients (curveKappa α t) (curveTau α t))) t) := by
  let T := deriv α
  let N := curveNormal α
  let B := curveBinormal α
  have hTsm := hα.deriv_of_isOpen hI (m:=∞) (by simp)
  obtain ⟨hNsm,hκsm⟩ := positive_curvature_normal_smooth α I hI hα hpos
  have hTder : ∀ t∈I, HasDerivAt T (curveKappa α t • N t) t := by
    intro t ht
    have h := ((hTsm.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    apply h.congr_deriv
    change deriv (deriv α) t = curveKappa α t • curveNormal α t
    unfold curveNormal principalNormal curveKappa
    have hk : enorm (deriv (deriv α) t) ≠ 0 := (hpos t ht).ne'
    rw [smul_smul,mul_inv_cancel₀ hk,one_smul]
  have hNunit : ∀ t∈I, sqnorm (N t)=1 := by
    intro t ht
    have ha : deriv (deriv α) t≠0 := by
      intro h
      have hp := hpos t ht
      simp [curveKappa,enorm,sqnorm,dot,h] at hp
    exact normalizing_unit _ ha
  have hTN : ∀ t∈I, dot (T t) (N t)=0 := by
    intro t ht
    have he : (fun u => sqnorm (T u)) =ᶠ[𝓝 t] (fun _ => (1:ℝ)) := by
      filter_upwards [hI.mem_nhds ht] with u hu
      exact hunit u hu
    have hd := (hasDerivAt_sqnorm (hTder t ht)).unique
      ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq he)
    rw [dot_smul_left,dot_comm (N t) (T t)] at hd
    have hh : 2*curveKappa α t*dot (T t) (N t)=0 := by linarith
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) (hpos t ht).ne')
  have hBunit : ∀ t∈I, sqnorm (B t)=1 := by
    intro t ht
    change sqnorm (cross (T t) (N t))=1
    rw [lagrange_identity,hunit t ht,hNunit t ht,hTN t ht]
    norm_num
  have hBt : ∀ t, dot (B t) (T t)=0 := fun t => cross_left_orthogonal _ _
  have hBn : ∀ t, dot (B t) (N t)=0 := fun t => cross_right_orthogonal _ _
  have hcols : ∀ t∈I, matProd (transpose3 (curveFrame α t)) (curveFrame α t)=identity3 := by
    intro t ht
    funext i j
    have htu : dot (T t) (T t)=1 := hunit t ht
    have hnu : dot (N t) (N t)=1 := hNunit t ht
    have hbu : dot (B t) (B t)=1 := hBunit t ht
    have htn := hTN t ht
    have hnt : dot (N t) (T t)=0 := by rwa [dot_comm]
    have hbt := hBt t
    have htb : dot (T t) (B t)=0 := by rwa [dot_comm]
    have hbn := hBn t
    have hnb : dot (N t) (B t)=0 := by rwa [dot_comm]
    fin_cases i <;> fin_cases j
    · change dot (T t) (T t) = 1
      exact htu
    · change dot (T t) (N t) = 0
      exact htn
    · change dot (T t) (B t) = 0
      exact htb
    · change dot (N t) (T t) = 0
      exact hnt
    · change dot (N t) (N t) = 1
      exact hnu
    · change dot (N t) (B t) = 0
      exact hnb
    · change dot (B t) (T t) = 0
      exact hbt
    · change dot (B t) (N t) = 0
      exact hbn
    · change dot (B t) (B t) = 1
      exact hbu
  have hdet : ∀ t∈I, Matrix.det (asMatrix3 (curveFrame α t))=1 := by
    intro t ht
    change (columns3 (T t) (N t) (B t)).det=1
    rw [← triple_eq_det_columns]
    exact hBunit t ht
  refine ⟨hcols,hdet,?_⟩
  intro t ht
  have hTd := hTder t ht
  have hNd := ((hNsm.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hTu : ∀ᶠ u in 𝓝 t, sqnorm (T u)=1 := by
    filter_upwards [hI.mem_nhds ht] with u hu using hunit u hu
  have hNu : ∀ᶠ u in 𝓝 t, sqnorm (N u)=1 := by
    filter_upwards [hI.mem_nhds ht] with u hu using hNunit u hu
  have hTNu : ∀ᶠ u in 𝓝 t, dot (T u) (N u)=0 := by
    filter_upwards [hI.mem_nhds ht] with u hu using hTN u hu
  have hNB := t5_1_actual_frame T N t (curveKappa α t) _ hTd hNd hTu hNu hTNu
  have hN' : HasDerivAt N ((-curveKappa α t) • T t+curveTau α t • B t) t := hNB.1
  have hB' : HasDerivAt B ((-curveTau α t) • N t) t := hNB.2
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · have he := (frenetColumn_equations (curveFrame α t) (curveKappa α t) (curveTau α t)).1
    have h := (hasDerivAt_pi.mp hTd) i
    exact h.congr_deriv (congrFun he i).symm
  · have he := (frenetColumn_equations (curveFrame α t) (curveKappa α t) (curveTau α t)).2.1
    have h := (hasDerivAt_pi.mp hN') i
    exact h.congr_deriv (congrFun he i).symm
  · have he := (frenetColumn_equations (curveFrame α t) (curveKappa α t) (curveTau α t)).2.2
    have h := (hasDerivAt_pi.mp hB') i
    exact h.congr_deriv (congrFun he i).symm

theorem hasDerivAt_leftMatrix (Q : Mat3) (F : ℝ → Mat3) (dF : Mat3) (t : ℝ)
    (hF : HasDerivAt F dF t) :
    HasDerivAt (fun u => matProd Q (F u)) (matProd Q dF) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  change HasDerivAt (fun u => ∑ k : Fin 3, Q i k * F u k j)
    (∑ k : Fin 3, Q i k*dF k j) t
  exact HasDerivAt.fun_sum (fun k _ => ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hF) k)) j).const_mul _)

-- CUR-P-5.7 and uniqueness in CUR-T-5.3: exact congruence statement
-- for actual smooth unit-speed curves on an open interval.
theorem p5_7_congruence_open (α β : ℝ → V3) (I : Set ℝ)
    (hI : IsOpen I) (hconn : IsPreconnected I)
    (hint : ∀ a∈I, ∀ b∈I, Icc a b⊆I)
    (s : ℝ) (hs : s∈I) (hα : ContDiffOn ℝ ∞ α I) (hβ : ContDiffOn ℝ ∞ β I)
    (hαunit : ∀ t∈I, sqnorm (deriv α t)=1)
    (hβunit : ∀ t∈I, sqnorm (deriv β t)=1)
    (hαpos : ∀ t∈I, 0<curveKappa α t)
    (hβpos : ∀ t∈I, 0<curveKappa β t)
    (hk : EqOn (curveKappa α) (curveKappa β) I)
    (hτ : EqOn (curveTau α) (curveTau β) I) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : V3),
      Q.transpose*Q=1 ∧ Q.det=1 ∧
      ∀ t∈I, β t=Q.mulVec (α t)+b := by
  obtain ⟨hαcol,hαdet,hαF⟩ := curveFrame_actual_ode α I hI hα hαunit hαpos
  obtain ⟨hβcol,hβdet,hβF⟩ := curveFrame_actual_ode β I hI hβ hβunit hβpos
  let P := asMatrix3 (curveFrame α s)
  let R := asMatrix3 (curveFrame β s)
  have hP : P.transpose*P=1 := hαcol s hs
  have hR : R.transpose*R=1 := hβcol s hs
  have hP' : P*P.transpose=1 := mul_eq_one_comm.mp hP
  let Q := R*P.transpose
  have hQ : Q.transpose*Q=1 := by
    dsimp [Q]
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,
      Matrix.mul_assoc,← Matrix.mul_assoc R.transpose, hR,Matrix.one_mul,hP']
  have hQdet : Q.det=1 := by
    change (R*P.transpose).det=1
    rw [Matrix.det_mul,Matrix.det_transpose,show R.det=1 from hβdet s hs,
      show P.det=1 from hαdet s hs,mul_one]
  have hinit : matProd Q (curveFrame α s)=curveFrame β s := by
    change Q*P=R
    dsimp [Q]
    rw [Matrix.mul_assoc,hP,Matrix.mul_one]
  let A := fun t => frenetCoefficients (curveKappa α t) (curveTau α t)
  have hκsm := (positive_curvature_normal_smooth α I hI hα hαpos).2
  have hTsm := hα.deriv_of_isOpen hI (m:=∞) (by simp)
  have hNsm := (positive_curvature_normal_smooth α I hI hα hαpos).1
  have hBsm : ContDiffOn ℝ ∞ (curveBinormal α) I := by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i <;> simp [curveBinormal,cross] <;> fun_prop
  have hτsm : ContDiffOn ℝ ∞ (curveTau α) I := by
    have hd := hBsm.deriv_of_isOpen hI (m:=∞) (by simp)
    unfold curveTau torsionFromFrame dot
    fun_prop
  have hA : ContinuousOn A I := (frenetMatrix_smooth _ _ I hκsm hτsm).continuousOn
  have hL : ∀ t∈I, HasDerivWithinAt (fun u => matProd Q (curveFrame α u))
      (matProd (matProd Q (curveFrame α t)) (A t)) I t := by
    intro t ht
    have h := hasDerivAt_leftMatrix Q _ _ t (hαF t ht)
    exact (h.congr_deriv (matProd_assoc (show Mat3 from Q) (curveFrame α t) (A t)).symm).hasDerivWithinAt
  have hR' : ∀ t∈I, HasDerivWithinAt (curveFrame β)
      (matProd (curveFrame β t) (A t)) I t := by
    intro t ht
    have h := hβF t ht
    rw [← hk ht,← hτ ht] at h
    exact h.hasDerivWithinAt
  obtain ⟨Y,hY₀,hY,huniq⟩ := p5_2_matrix_interval A I hint s hs (curveFrame β s) hA
  have hEq : EqOn (fun t => matProd Q (curveFrame α t)) (curveFrame β) I :=
    (huniq _ hinit hL).trans (huniq _ rfl hR').symm
  let L := similarityLinear Q 1
  have hLapply : ∀ v, L v=Q.mulVec v := by intro v; change (1:ℝ) • Q.mulVec v=_; simp
  let d := fun t => β t-L (α t)
  have hd : ∀ t∈I, HasDerivAt d 0 t := by
    intro t ht
    have hαd := ((hα.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    have hβd := ((hβ.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    have h := hβd.sub (L.hasFDerivAt.comp_hasDerivAt t hαd)
    apply h.congr_deriv
    rw [hLapply]
    apply sub_eq_zero.mpr
    have he := congrArg (fun F : Mat3 => frameColumn F 0) (hEq ht)
    exact he.symm
  refine ⟨Q,d s,hQ,hQdet,?_⟩
  intro t ht
  have he := hI.is_const_of_deriv_eq_zero hconn (f:=d)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) ht hs
  change β t-L (α t)=d s at he
  rw [hLapply] at he
  exact sub_eq_iff_eq_add'.mp he

/-! Local shape from a quadratic Taylor remainder. The exact analytic
estimate is stated separately from the chart Hessian identification. -/

open Asymptotics in
theorem positive_quadratic_remainder_sign {E : Type*} [NormedAddCommGroup E]
    (h Q : E → ℝ) (m : ℝ) (hm : 0 < m)
    (hQ : ∀ x, m * ‖x‖^2 ≤ Q x)
    (hTaylor : (fun x => h x-Q x/2) =o[𝓝 (0:E)] (fun x => ‖x‖^2)) :
    ∀ᶠ x in 𝓝 (0:E), x ≠ 0 → 0 < h x := by
  filter_upwards [hTaylor.bound (show 0 < m/4 from by linarith)] with x hx
  intro hne
  have hn : 0<‖x‖ := norm_pos_iff.mpr hne
  change ‖h x-Q x/2‖ ≤ m/4 * ‖‖x‖^2‖ at hx
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖x‖)] at hx
  have hlo := (abs_le.mp hx).1
  have hmp : 0 < m * ‖x‖^2 := mul_pos hm (sq_pos_of_pos hn)
  linarith [hQ x]

open Asymptotics in
theorem negative_quadratic_remainder_sign {E : Type*} [NormedAddCommGroup E]
    (h Q : E → ℝ) (m : ℝ) (hm : 0 < m)
    (hQ : ∀ x, Q x ≤ -m * ‖x‖^2)
    (hTaylor : (fun x => h x-Q x/2) =o[𝓝 (0:E)] (fun x => ‖x‖^2)) :
    ∀ᶠ x in 𝓝 (0:E), x ≠ 0 → h x < 0 := by
  filter_upwards [hTaylor.bound (show 0 < m/4 from by linarith)] with x hx
  intro hne
  have hn : 0<‖x‖ := norm_pos_iff.mpr hne
  change ‖h x-Q x/2‖ ≤ m/4 * ‖‖x‖^2‖ at hx
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖x‖)] at hx
  have hhi := (abs_le.mp hx).2
  have hmp : 0 < m * ‖x‖^2 := mul_pos hm (sq_pos_of_pos hn)
  linarith [hQ x]

-- CUR-P-12.4: actual signed heights along positive and negative
-- Hessian directions via the one-variable Taylor formula.
open Asymptotics in
theorem directional_height_sign (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (h₀ : f 0=0) (h₁ : deriv f 0=0) (h₂ : deriv (deriv f) 0>0) :
    ∀ᶠ t in 𝓝 (0:ℝ), t≠0 → 0<f t := by
  let c := deriv (deriv f) 0
  have h := taylor_two_scalar f 0 hf
  have hT : (fun t => f t-(t^2*c)/2) =o[𝓝 (0:ℝ)] (fun t => ‖t‖^2) := by
    convert h using 1
    · funext t
      rw [h₀,h₁]
      dsimp [c]
      ring
    · funext t
      simp [Real.norm_eq_abs,sq_abs]
  exact positive_quadratic_remainder_sign f (fun t => t^2*c) c h₂
    (fun t => by simp [Real.norm_eq_abs,sq_abs]; ring_nf; rfl) hT


/-! First variations: differentiation under a compact-domain integral,
graph area and the length functional of a smooth two-parameter family. -/

section Variations
open MeasureTheory

-- A compact-domain differentiation lemma with actual pointwise
-- derivatives. The bound follows from compactness, not an assumed
-- interchange of derivative and integral.
theorem compact_setIntegral_hasDerivAt {E : Type*} [TopologicalSpace E]
    [T2Space E] [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    (D : Set E) (hD : IsCompact D) (r : ℝ) (hr : 0<r)
    (F G : ℝ → E → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc (-r) r ×ˢ D))
    (hG : ContinuousOn (Function.uncurry G) (Icc (-r) r ×ˢ D))
    (hder : ∀ e ∈ Ioo (-r) r, ∀ q ∈ D, HasDerivAt (fun x => F x q) (G e q) e) :
    HasDerivAt (fun e => ∫ q in D, F e q) (∫ q in D, G 0 q) 0 := by
  have h0 : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith,hr⟩
  let K := Icc (-r) r ×ˢ D
  have hK : IsCompact K := isCompact_Icc.prod hD
  have hGc : ContinuousOn (fun x : ℝ × E => ‖G x.1 x.2‖) K := hG.norm
  obtain ⟨C,hC⟩ := hK.bddAbove_image hGc
  have hbound : ∀ e ∈ Ioo (-r) r, ∀ q ∈ D, ‖G e q‖≤C := by
    intro e he q hq
    exact hC ⟨(e,q),⟨Ioo_subset_Icc_self he,hq⟩,rfl⟩
  have hFslice (e : ℝ) (he : e ∈ Icc (-r) r) : ContinuousOn (F e) D :=
    hF.uncurry_left e he
  have hGslice : ContinuousOn (G 0) D := hG.uncurry_left 0 (Ioo_subset_Icc_self h0)
  have hDm : MeasurableSet D := hD.measurableSet
  have hfin : volume D ≠ ⊤ := hD.measure_lt_top.ne
  have hM : ∀ᶠ e in 𝓝 (0:ℝ), AEStronglyMeasurable (F e) (volume.restrict D) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with e he
    exact (hFslice e (Ioo_subset_Icc_self he)).aestronglyMeasurable hDm
  have hFi : Integrable (F 0) (volume.restrict D) :=
    (hFslice 0 (Ioo_subset_Icc_self h0)).integrableOn_compact hD
  have hGi : AEStronglyMeasurable (G 0) (volume.restrict D) :=
    hGslice.aestronglyMeasurable hDm
  have hB : ∀ᵐ q ∂(volume.restrict D), ∀ e ∈ Ioo (-r) r, ‖G e q‖ ≤ (fun _ : E => C) q := by
    filter_upwards [ae_restrict_mem hDm] with q hq
    exact fun e he => hbound e he q hq
  have hBi : Integrable (fun _ : E => C) (volume.restrict D) := integrableOn_const hfin
  have hdiff : ∀ᵐ q ∂(volume.restrict D), ∀ e ∈ Ioo (-r) r,
      HasDerivAt (fun x => F x q) (G e q) e := by
    filter_upwards [ae_restrict_mem hDm] with q hq
    exact fun e he => hder e he q hq
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds h0) hM hFi hGi hB hBi hdiff).2

-- The normalized compactly supported bump detects any nonzero
-- continuous function at an interior point.
theorem fundamental_variation_lemma {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)]
    [Measure.IsOpenPosMeasure (volume : Measure E)] [HasContDiffBump E]
    (D : Set E) (hD : IsCompact D) (f : E → ℝ) (hf : ContinuousOn f D)
    (hzero : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ interior D →
      (∫ x in D, f x*φ x)=0) :
    ∀ x∈interior D, f x=0 := by
  intro x hx
  have hxD := interior_subset hx
  by_contra hne
  let g := if 0<f x then f else fun y => -f y
  have hg : ContinuousOn g D := by
    dsimp [g]
    split
    · exact hf
    · exact hf.neg
  have hgx : 0<g x := by
    dsimp [g]
    split
    · assumption
    · rename_i hneg
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hneg) hne)
  have hgp : {y | 0<g y} ∈ 𝓝 x := by
    have hgc := hg.continuousAt (mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset)
    exact hgc (Ioi_mem_nhds hgx)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_interior.mem_nhds hx) hgp)
  let φ : ContDiffBump x :=
    ⟨r/4,r/2,by linarith,by linarith⟩
  have hs : tsupport (φ : E → ℝ) ⊆ interior D := by
    rw [φ.tsupport_eq]
    intro y hy
    have hh : y∈Metric.ball x r := by
      change dist y x≤r/2 at hy
      exact Metric.mem_ball.mpr (by linarith)
    exact (hball hh).1
  have hsign : ∀ y∈D, 0≤g y*φ y := by
    intro y hy
    by_cases hφ : φ y=0
    · simp [hφ]
    · have hsupp : y∈Function.support (φ:E→ℝ) := hφ
      rw [φ.support_eq] at hsupp
      have hsmall : y∈Metric.ball x r := by
        have hy' := Metric.mem_ball.mp hsupp
        change dist y x<r/2 at hy'
        exact Metric.mem_ball.mpr (by linarith)
      exact mul_nonneg (hball hsmall).2.le (φ.nonneg' y)
  have hInt : Integrable (fun y => g y*φ y) (volume.restrict D) :=
    (hg.mul φ.continuous.continuousOn).integrableOn_compact hD
  have hnonneg : 0 ≤ᵐ[volume.restrict D] fun y => g y*φ y := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with y hy
    exact hsign y hy
  have hbsub : Metric.ball x (r/2)⊆Function.support (fun y => g y*φ y) := by
    intro y hy
    have hy' := Metric.mem_ball.mp hy
    have hsmall : y∈Metric.ball x r := Metric.mem_ball.mpr (by linarith)
    have hφ : 0<φ y := φ.pos_of_mem_ball hy
    exact (mul_pos (hball hsmall).2 hφ).ne'
  have hbD : Metric.ball x (r/2)⊆D := by
    intro y hy
    have hsmall : y∈Metric.ball x r :=
      Metric.mem_ball.mpr (by have hh:=Metric.mem_ball.mp hy; linarith)
    exact interior_subset (hball hsmall).1
  have hμ : 0 < (volume.restrict D) (Metric.ball x (r/2)) := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,inter_eq_left.mpr hbD]
    exact Metric.measure_ball_pos volume x (by linarith)
  have hpos : 0 < ∫ y in D, g y*φ y :=
    (integral_pos_iff_support_of_nonneg_ae hnonneg hInt).mpr
      (hμ.trans_le (measure_mono hbsub))
  have hz := hzero (φ:E→ℝ) φ.contDiff hs
  dsimp [g] at hpos
  split at hpos
  · linarith
  · simp_rw [neg_mul,integral_neg,hz,neg_zero] at hpos
    exact (lt_irrefl 0) hpos

def gradientComponents (h : V2 → ℝ) (q : V2) : V2 :=
  fun i => coordinateDerivative h i q

def graphAreaDensity (h : V2 → ℝ) (q : V2) : ℝ :=
  Real.sqrt (1+sqnorm (gradientComponents h q))

def graphAreaVariation (h φ : V2 → ℝ) (D : Set V2) (ε : ℝ) : ℝ :=
  ∫ q in D, graphAreaDensity (fun x => h x+ε*φ x) q

theorem gradientComponents_smooth (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (gradientComponents h) := by
  have hd := hh.fderiv_right (m:=∞) (by simp)
  apply contDiff_pi.mpr
  intro i
  exact hd.clm_apply contDiff_const

theorem gradientComponents_variation (h φ : V2 → ℝ) (ε : ℝ)
    (hh : Differentiable ℝ h) (hφ : Differentiable ℝ φ) (q : V2) :
    gradientComponents (fun x => h x+ε*φ x) q =
      gradientComponents h q+ε • gradientComponents φ q := by
  funext i
  have hd := ((hh q).hasFDerivAt.add ((hφ q).hasFDerivAt.const_mul ε)).fderiv
  unfold gradientComponents coordinateDerivative
  change (fderiv ℝ (h + fun y => ε * φ y) q) (coordinateBasis i) = _
  rw [hd]
  rfl

theorem graphAreaDensity_parameter_derivative (u v : V2) (ε : ℝ) :
    HasDerivAt (fun e => Real.sqrt (1+sqnorm (u+e • v)))
      (dot (u+ε • v) v / Real.sqrt (1+sqnorm (u+ε • v))) ε := by
  have hd : HasDerivAt (fun e : ℝ => u+e • v) v ε := by
    simpa using ((hasDerivAt_id ε).smul_const v).const_add u
  have hnonzero : 1+sqnorm (u+ε • v)≠0 := by linarith [sqnorm_nonneg (u+ε • v)]
  have hs := ((hasDerivAt_sqnorm hd).const_add 1).sqrt hnonzero
  apply hs.congr_deriv
  have hp : Real.sqrt (1+sqnorm (u+ε • v))≠0 :=
    (Real.sqrt_pos.2 (by linarith [sqnorm_nonneg (u+ε • v)])).ne'
  rw [dot_comm v (u+ε • v)]
  field_simp [hp]
  <;> ring

-- CUR-T-12.12: actual derivative of the graph area as an integral,
-- before integration by parts.
theorem graphArea_firstVariation_gradient (h φ : V2 → ℝ) (D : Set V2)
    (hD : IsCompact D) (hh : ContDiff ℝ ∞ h) (hφ : ContDiff ℝ ∞ φ) :
    HasDerivAt (graphAreaVariation h φ D)
      (∫ q in D, dot (gradientComponents h q) (gradientComponents φ q)/graphAreaDensity h q) 0 := by
  let u := gradientComponents h
  let v := gradientComponents φ
  let F := fun (e:ℝ) q => Real.sqrt (1+sqnorm (u q+e • v q))
  let G := fun (e:ℝ) q => dot (u q+e • v q) (v q)/F e q
  have hu := (gradientComponents_smooth h hh).continuous
  have hv := (gradientComponents_smooth φ hφ).continuous
  have hFc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F sqnorm dot
    fun_prop
  have hGc : Continuous (Function.uncurry G) := by
    unfold Function.uncurry G
    apply Continuous.div
    · exact dot_continuous.comp (show Continuous (fun a : ℝ × V2 => (u a.2+a.1 • v a.2,v a.2)) by fun_prop)
    · exact hFc
    · intro q
      change Real.sqrt (1+sqnorm (u q.2+q.1 • v q.2))≠0
      exact (Real.sqrt_pos.2 (by linarith [sqnorm_nonneg (u q.2+q.1 • v q.2)])).ne'
  have hD' := compact_setIntegral_hasDerivAt D hD 1 (by norm_num) F G
    hFc.continuousOn hGc.continuousOn
    (fun e he q hq => graphAreaDensity_parameter_derivative (u q) (v q) e)
  have he : graphAreaVariation h φ D = fun e => ∫ q in D, F e q := by
    funext e
    unfold graphAreaVariation
    congr 1
    funext q
    unfold graphAreaDensity F
    rw [gradientComponents_variation h φ e (hh.differentiable (by simp))
      (hφ.differentiable (by simp))]
  rw [he]
  simpa [G,F,u,v,graphAreaDensity] using hD'

-- Actual integration by parts for the Euclidean inner product, using
-- the interval fundamental theorem and explicit endpoint conditions.
theorem interval_dot_integrationByParts {n : ℕ} (T V : ℝ → V n) (a b : ℝ)
    (hT : ContDiff ℝ 1 T) (hV : ContDiff ℝ 1 V)
    (ha : V a=0) (hb : V b=0) :
    (∫ t in a..b, dot (T t) (deriv V t)) =
      -∫ t in a..b, dot (deriv T t) (V t) := by
  have h₁ : Continuous (fun t => dot (deriv T t) (V t)) :=
    dot_continuous.comp ((hT.continuous_deriv_one).prodMk hV.continuous)
  have h₂ : Continuous (fun t => dot (T t) (deriv V t)) :=
    dot_continuous.comp (hT.continuous.prodMk hV.continuous_deriv_one)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => dot (T t) (V t))
    (f' := fun t => dot (deriv T t) (V t)+dot (T t) (deriv V t))
    (a := a) (b := b)
    (fun t _ => hasDerivAt_dot ((hT.differentiable (by norm_num) t).hasDerivAt)
      ((hV.differentiable (by norm_num) t).hasDerivAt))
    ((h₁.add h₂).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable a b) (h₂.intervalIntegrable a b),ha,hb] at h
  have hz (v : Tokuron.CUR.V n) : dot v (0:Tokuron.CUR.V n)=0 := by simp [dot]
  rw [hz,hz,sub_self] at h
  linarith

def velocityLengthVariation (v : ℝ → ℝ → V3) (a b : ℝ) (e : ℝ) : ℝ :=
  ∫ t in a..b, enorm (v e t)

-- Actual first derivative of the length integral for a family of
-- velocities; at zero its velocity is unit and its parameter
-- derivative is the time derivative of the variation vector.
theorem length_firstVariation_velocity (v w : ℝ → ℝ → V3)
    (T V : ℝ → V3) (a b : ℝ) (hab : a≤b)
    (hv : Continuous (Function.uncurry v)) (hw : Continuous (Function.uncurry w))
    (hder : ∀ e t, HasDerivAt (fun x => v x t) (w e t) e)
    (hT : ContDiff ℝ 1 T) (hV : ContDiff ℝ 1 V)
    (hzero : ∀ t∈Icc a b, v 0 t=T t)
    (hvar : ∀ t∈Icc a b, w 0 t=deriv V t)
    (hunit : ∀ t∈Icc a b, sqnorm (T t)=1)
    (ha : V a=0) (hb : V b=0) :
    HasDerivAt (velocityLengthVariation v a b)
      (-∫ t in a..b, dot (deriv T t) (V t)) 0 := by
  let O : Set (ℝ×ℝ) := {q | v q.1 q.2≠0}
  have hO : IsOpen O := isClosed_singleton.isOpen_compl.preimage hv
  have hsub : ({0}:Set ℝ) ×ˢ Icc a b⊆O := by
    rintro ⟨e,t⟩ ⟨he,ht⟩
    have he' : e=0 := he
    subst e
    change v 0 t≠0
    rw [hzero t ht]
    intro hz
    have hh := hunit t ht
    simp [hz,sqnorm,dot] at hh
  obtain ⟨U,W,hU,hW,h0,hD,hUW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hO hsub
  have h0U : (0:ℝ)∈U := h0 (by simp)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  let δ := r/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hne : ∀ e∈Icc (-δ) δ, ∀ t∈Icc a b, v e t≠0 := by
    intro e he t ht
    have heU : e∈U := hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq,sub_zero]
      apply abs_lt.mpr
      dsimp [δ] at he
      exact ⟨by linarith [he.1],by linarith [he.2]⟩))
    exact hUW (show (e,t) ∈ U ×ˢ W from ⟨heU,hD ht⟩)
  let F := fun e t => enorm (v e t)
  let G := fun e t => dot (w e t) (v e t)/F e t
  have hFc : Continuous (Function.uncurry F) := enorm_continuous.comp hv
  have hGc : ContinuousOn (Function.uncurry G) (Icc (-δ) δ ×ˢ Icc a b) := by
    apply ContinuousOn.div
    · exact (dot_continuous.comp (hw.prodMk hv)).continuousOn
    · exact hFc.continuousOn
    · rintro ⟨e,t⟩ ⟨he,ht⟩
      exact (enorm_pos (hne e he t ht)).ne'
  have h := compact_setIntegral_hasDerivAt (Icc a b) isCompact_Icc δ hδ F G
    hFc.continuousOn hGc (fun e he t ht =>
      hasDerivAt_enorm (hder e t) (hne e (Ioo_subset_Icc_self he) t ht))
  have hI : (∫ t in Icc a b, G 0 t) = ∫ t in Icc a b, dot (T t) (deriv V t) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp [G,F]
    rw [hzero t ht,hvar t ht,dot_comm]
    simp [enorm,hunit t ht]
  rw [hI] at h
  have he : velocityLengthVariation v a b = fun e => ∫ t in Icc a b, F e t := by
    funext e
    unfold velocityLengthVariation F
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  rw [he]
  have hparts := interval_dot_integrationByParts T V a b hT hV ha hb
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at hparts
  rw [hparts] at h
  exact h

end Variations

/-! Semantic completion work: genuine tangent-space endomorphisms
for a smooth local unit normal, not arbitrary ambient linear maps. -/

def normalFunctional (n : V3) : V3 →ₗ[ℝ] ℝ where
  toFun := fun v => dot v n
  map_add' := fun u v => dot_add_left u v n
  map_smul' := by
    intro a v
    exact dot_smul_left a v n

theorem chartTangent_eq_normalKernel {S : Set V3} (C : SurfaceChart S)
    (q : V2) (hq : q ∈ C.U) (n : V3) (hn : sqnorm n = 1)
    (ho : ∀ a, dot (fderiv ℝ C.X q a) n = 0) :
    chartTangent C.X q = (normalFunctional n).ker := by
  have hle : chartTangent C.X q ≤ (normalFunctional n).ker := by
    rintro v ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (ho a)
  have hsurj : Function.Surjective (normalFunctional n) := by
    intro x
    refine ⟨x • n,?_⟩
    change dot (x • n) n = x
    rw [dot_smul_left,show dot n n = 1 from hn,mul_one]
  have hr := (normalFunctional n).finrank_range_add_finrank_ker
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ ℝ) = 1 := by simp
  rw [LinearMap.range_eq_top.mpr hsurj,htop] at hr
  have h3 : Module.finrank ℝ V3 = 3 := by simp [V3,V,Module.finrank_pi]
  rw [h3] at hr
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [t7_2_dimension C q hq]
  omega

-- Normal is a chartwise geometric normal field, with the hypotheses of
-- the manuscript (not a hypothesis on its derivative or shape operator).
structure ChartUnitNormal {S : Set V3} (C : SurfaceChart S) where
  field : V2 → V3
  smooth : ContDiffOn ℝ ∞ field C.U
  unit : ∀ q ∈ C.U, sqnorm (field q) = 1
  orthogonal : ∀ q ∈ C.U, ∀ a, dot (fderiv ℝ C.X q a) (field q) = 0

theorem chartNormalDerivative_orthogonal {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (a : V2) :
    dot (fderiv ℝ N.field q a) (N.field q) = 0 := by
  have hnd := (N.smooth.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)
  let c : ℝ → V2 := fun t => q+t • a
  have hc : HasDerivAt c a 0 := hasDerivAt_affine_line q a
  have hc0 : c 0 = q := by simp [c]
  have hn : HasDerivAt (N.field ∘ c) (fderiv ℝ N.field q a) 0 :=
    hnd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm
  have hmem : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ C.U :=
    hc.continuousAt (C.openU.mem_nhds (hc0.symm ▸ hq))
  have hu : (fun t => sqnorm ((N.field ∘ c) t)) =ᶠ[𝓝 (0:ℝ)] fun _ => (1:ℝ) := by
    filter_upwards [hmem] with t ht
    exact N.unit _ ht
  simpa [Function.comp_apply,hc0] using p10_2_normal_derivative hn hu

theorem chartNormalDerivative_tangent {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (a : V2) :
    fderiv ℝ N.field q a ∈ chartTangent C.X q := by
  rw [chartTangent_eq_normalKernel C q hq (N.field q) (N.unit q hq) (N.orthogonal q hq)]
  exact LinearMap.mem_ker.mpr (chartNormalDerivative_orthogonal N q hq a)

def chartTangentEquiv {S : Set V3} (C : SurfaceChart S) (q : V2)
    (hq : q ∈ C.U) : V2 ≃ₗ[ℝ] chartTangent C.X q :=
  LinearEquiv.ofInjective (fderiv ℝ C.X q).toLinearMap (C.rankTwo q hq)

-- The derivative of a chartwise normal, transported to the tangent space.
-- Its range is proved to lie in the same tangent space.
def chartShapeOperator {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) :
    chartTangent C.X q →ₗ[ℝ] chartTangent C.X q :=
  -( (fderiv ℝ N.field q).toLinearMap.codRestrict (chartTangent C.X q)
      (chartNormalDerivative_tangent N q hq)).comp
      (chartTangentEquiv C q hq).symm.toLinearMap

theorem chartShapeOperator_apply {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (a : V2) :
    (chartShapeOperator N q hq (chartTangentEquiv C q hq a) : V3) =
      -fderiv ℝ N.field q a := by
  simp [chartShapeOperator]

-- Differentiate orthogonality of the normal and an actual coordinate
-- tangent vector; mixed derivatives are identified by Schwarz's theorem.
theorem chartNormalDerivative_symmetric {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (a b : V2) :
    dot (fderiv ℝ N.field q a) (fderiv ℝ C.X q b) =
      dot (fderiv ℝ N.field q b) (fderiv ℝ C.X q a) := by
  have hX : ContDiffAt ℝ 2 C.X q :=
    (C.smooth.contDiffAt (C.openU.mem_nhds hq)).of_le (by simp)
  have hn := (N.smooth.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)
  have hDX : DifferentiableAt ℝ (fderiv ℝ C.X) q :=
    (hX.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hsym : fderiv ℝ (fderiv ℝ C.X) q a b =
      fderiv ℝ (fderiv ℝ C.X) q b a :=
    (hX.isSymmSndFDerivAt (by
      rw [minSmoothness,if_pos (show IsRCLikeNormedField ℝ from inferInstance)])).eq _ _
  have hdiff (u v : V2) :
      dot (fderiv ℝ N.field q u) (fderiv ℝ C.X q v) =
        -dot (N.field q) (fderiv ℝ (fderiv ℝ C.X) q u v) := by
    let c : ℝ → V2 := fun t => q+t • u
    have hc : HasDerivAt c u 0 := hasDerivAt_affine_line q u
    have hc0 : c 0 = q := by simp [c]
    have hN : HasDerivAt (N.field ∘ c) (fderiv ℝ N.field q u) 0 :=
      hn.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm
    have hD : HasDerivAt (fun t => fderiv ℝ C.X (c t) v)
        (fderiv ℝ (fderiv ℝ C.X) q u v) 0 := by
      simpa using (hDX.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm).clm_apply
        (hasDerivAt_const (0:ℝ) v)
    have hmem : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ C.U :=
      hc.continuousAt (C.openU.mem_nhds (hc0.symm ▸ hq))
    have hzero : (fun t => dot ((N.field ∘ c) t) (fderiv ℝ C.X (c t) v))
        =ᶠ[𝓝 (0:ℝ)] fun _ => (0:ℝ) := by
      filter_upwards [hmem] with t ht
      exact (dot_comm _ _).trans (N.orthogonal (c t) ht v)
    have h := (hasDerivAt_dot hN hD).unique
      ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hzero)
    simp only [Function.comp_apply,hc0] at h
    linarith
  rw [hdiff a b,hdiff b a,hsym]

-- CUR-T-10.4 at every point of a chart, for the actual tangent-space
-- operator. No symmetry premise is imposed on that operator.
theorem t10_4_chartShape_selfAdjoint {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U)
    (v w : chartTangent C.X q) :
    dot (chartShapeOperator N q hq v : V3) (w : V3) =
      dot (v : V3) (chartShapeOperator N q hq w : V3) := by
  obtain ⟨a,rfl⟩ := (chartTangentEquiv C q hq).surjective v
  obtain ⟨b,rfl⟩ := (chartTangentEquiv C q hq).surjective w
  rw [chartShapeOperator_apply,chartShapeOperator_apply]
  change dot (-fderiv ℝ N.field q a) (fderiv ℝ C.X q b) =
    dot (fderiv ℝ C.X q a) (-fderiv ℝ N.field q b)
  simp only [show -fderiv ℝ N.field q a = (-1:ℝ) • fderiv ℝ N.field q a by simp,
    show -fderiv ℝ N.field q b = (-1:ℝ) • fderiv ℝ N.field q b by simp,
    dot_smul_left,dot_smul_right]
  rw [dot_comm (fderiv ℝ C.X q a) (fderiv ℝ N.field q b),
    chartNormalDerivative_symmetric N q hq a b]

def chartSecondForm {S : Set V3} {C : SurfaceChart S} (N : ChartUnitNormal C)
    (q : V2) (hq : q ∈ C.U) (v w : chartTangent C.X q) : ℝ :=
  dot (chartShapeOperator N q hq v : V3) (w : V3)

theorem chartSecondForm_symmetric {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U)
    (v w : chartTangent C.X q) :
    chartSecondForm N q hq v w = chartSecondForm N q hq w v := by
  unfold chartSecondForm
  rw [t10_4_chartShape_selfAdjoint N q hq v w,dot_comm]

/-! Full uniqueness of the globally defined planar curve, not merely
uniqueness of its tangent. Interval-local smoothness remains separate. -/
theorem t3_3_curve_unique_global (k : ℝ → ℝ) (α β T U : ℝ → V2) (s₀ : ℝ)
    (hα : ∀ s, HasDerivAt α (T s) s) (hβ : ∀ s, HasDerivAt β (U s) s)
    (hT : ∀ s, HasDerivAt T (k s • J (T s)) s)
    (hU : ∀ s, HasDerivAt U (k s • J (U s)) s)
    (hp : α s₀ = β s₀) (ht : T s₀ = U s₀) : α = β := by
  have he := t3_3_tangent_unique k T U s₀ hT hU ht
  have hz : ∀ s, HasDerivAt (fun t => α t-β t) 0 s := by
    intro s
    have h := (hα s).sub (hβ s)
    rw [he,sub_self] at h
    convert h using 1
  funext s
  have h := is_const_of_deriv_eq_zero
    (fun t => (hz t).differentiableAt) (fun t => (hz t).deriv) s s₀
  exact sub_eq_zero.mp (by simpa [hp] using h)


/-! The metric-only curvature expression is constructed from the actual
first fundamental form. Equality of metric germs now implies equality
of that expression, including the differentiated Christoffel terms.
Identification with the geometric determinant of the shape operator
still requires the geometric Gauss equation. -/

def chartRiemann (X : V2 → V3) (q : V2) (l k i j : Fin 2) : ℝ :=
  coordinateDerivative (fun x => chartChristoffel X x l j k) i q -
  coordinateDerivative (fun x => chartChristoffel X x l i k) j q +
  ∑ m : Fin 2, (chartChristoffel X q m j k * chartChristoffel X q l i m -
      chartChristoffel X q m i k * chartChristoffel X q l j m)

def metricGaussCurvature (X : V2 → V3) (q : V2) : ℝ :=
  (∑ l : Fin 2, chartMetric X q 0 l * chartRiemann X q l 1 0 1) /
    (chartMetric X q).det

theorem chartRiemann_eq_of_metric_on_open (X Y : V2 → V3)
    (U : Set V2) (hU : IsOpen U) (q : V2) (hq : q ∈ U)
    (h : EqOn (chartMetric X) (chartMetric Y) U) (l k i j : Fin 2) :
    chartRiemann X q l k i j = chartRiemann Y q l k i j := by
  have hΓ (x : V2) (hx : x ∈ U) :
      chartChristoffel X x = chartChristoffel Y x := by
    apply chartChristoffel_eq_of_metric_germ
    filter_upwards [hU.mem_nhds hx] with y hy
    exact h hy
  have hd (a b c d : Fin 2) :
      coordinateDerivative (fun x => chartChristoffel X x a b c) d q =
      coordinateDerivative (fun x => chartChristoffel Y x a b c) d q := by
    have he : (fun x => chartChristoffel X x a b c) =ᶠ[𝓝 q]
        (fun x => chartChristoffel Y x a b c) := by
      filter_upwards [hU.mem_nhds hq] with x hx
      rw [hΓ x hx]
    unfold coordinateDerivative
    rw [he.fderiv_eq]
  unfold chartRiemann
  rw [hd,hd,hΓ q hq]

theorem metricGaussCurvature_eq_of_metric_on_open (X Y : V2 → V3)
    (U : Set V2) (hU : IsOpen U) (q : V2) (hq : q ∈ U)
    (h : EqOn (chartMetric X) (chartMetric Y) U) :
    metricGaussCurvature X q = metricGaussCurvature Y q := by
  have hnum : (∑ l : Fin 2, chartMetric X q 0 l * chartRiemann X q l 1 0 1) =
      (∑ l : Fin 2, chartMetric Y q 0 l * chartRiemann Y q l 1 0 1) := by
    apply Finset.sum_congr rfl
    intro l _
    rw [h hq,chartRiemann_eq_of_metric_on_open X Y U hU q hq h l 1 0 1]
  unfold metricGaussCurvature
  rw [hnum,h hq]

-- If the geometric Gauss equation has been established, its contraction
-- identifies the two curvature expressions. This is an explicit bridge,
-- not an unconditional proof of the Gauss equation.
theorem metricGaussCurvature_eq_shapeEntries (X : V2 → V3) (q : V2)
    (E F H L N P : ℝ)
    (hG : chartMetric X q = !![E,F;F,H])
    (hdet : E*H-F^2 ≠ 0)
    (hGauss : (∑ l : Fin 2, chartMetric X q 0 l * chartRiemann X q l 1 0 1)
      = L*P-N^2) :
    metricGaussCurvature X q = gaussian (shapeEntries E F H L N P) := by
  unfold metricGaussCurvature
  rw [hGauss,hG,Matrix.det_fin_two,p12_10_det E F H L N P hdet]
  simp
  <;> ring

/-! Tangent space of a regular level set: the reverse inclusion follows
from rank-nullity, not from assuming all kernel vectors are velocities. -/
theorem chartTangent_eq_levelKernel {S : Set V3} (C : SurfaceChart S)
    (q : V2) (hq : q ∈ C.U) (f : V3 → ℝ) (c : ℝ)
    (hf : DifferentiableAt ℝ f (C.X q))
    (hreg : fderiv ℝ f (C.X q) ≠ 0)
    (hlevel : ∀ x ∈ C.U, f (C.X x) = c) :
    chartTangent C.X q = (fderiv ℝ f (C.X q)).toLinearMap.ker := by
  let D := (fderiv ℝ f (C.X q)).toLinearMap
  have hle : chartTangent C.X q ≤ D.ker := by
    rintro v ⟨a,rfl⟩
    let γ : ℝ → V3 := fun t => C.X (q+t • a)
    have hdX := (C.smooth.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)
    have hγ : HasDerivAt γ (fderiv ℝ C.X q a) 0 :=
      hdX.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_affine_line q a) (by simp)
    have hγ0 : γ 0 = C.X q := by simp [γ]
    have hmem : ∀ᶠ t in 𝓝 (0:ℝ), q+t • a ∈ C.U :=
      (hasDerivAt_affine_line q a).continuousAt (C.openU.mem_nhds (by simpa using hq))
    have he : f ∘ γ =ᶠ[𝓝 (0:ℝ)] (fun _ => c) := by
      filter_upwards [hmem] with t ht
      exact hlevel _ ht
    have hf' : DifferentiableAt ℝ f (γ 0) := by rw [hγ0]; exact hf
    have hh := c7_3_kernel f γ (fderiv ℝ C.X q a) c 0 hγ hf' he
    rw [hγ0] at hh
    exact LinearMap.mem_ker.mpr hh
  have hD : D ≠ 0 := by
    intro h
    apply hreg
    ext v
    exact congrArg (fun L : V3 →ₗ[ℝ] ℝ => L v) h
  have hn : ∃ v : V3, D v ≠ 0 := by
    by_contra! hz
    apply hD
    apply LinearMap.ext
    intro v
    exact hz v
  obtain ⟨v,hv⟩ := hn
  have hsurj : Function.Surjective D := by
    intro x
    refine ⟨(x / D v) • v,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
  have hr := D.finrank_range_add_finrank_ker
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ ℝ) = 1 := by simp
  rw [LinearMap.range_eq_top.mpr hsurj,htop] at hr
  have h3 : Module.finrank ℝ V3 = 3 := by simp [V3,V,Module.finrank_pi]
  rw [h3] at hr
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [t7_2_dimension C q hq]
  omega

theorem levelTangent_eq_kernel {S : Set V3} (C : SurfaceChart S)
    (q : V2) (hq : q ∈ C.U) (f : V3 → ℝ) (c : ℝ)
    (hf : DifferentiableAt ℝ f (C.X q))
    (hreg : fderiv ℝ f (C.X q) ≠ 0)
    (hlevel : ∀ x ∈ C.U, f (C.X x) = c) :
    tangentVelocities S (C.X q) =
      ((fderiv ℝ f (C.X q)).toLinearMap.ker : Set V3) := by
  rw [t7_2_tangent_range C q hq,chartTangent_eq_levelKernel C q hq f c hf hreg hlevel]


/-! Connect the tangent-space construction to a genuine Gauss map on
the surface. The input normal is the smooth unit normal of the notes. -/

def chartNormalOfGlobal {S : Set V3} (C : SurfaceChart S)
    (n : V3 → V3) (hn : GlobalNormal S n) : ChartUnitNormal C where
  field := n ∘ C.X
  smooth := hn.1 C
  unit := fun q hq => (hn.2 _ (C.W_subset (C.mapsTo hq))).1
  orthogonal := by
    intro q hq a
    have ht : fderiv ℝ C.X q a ∈ tangentVelocities S (C.X q) := by
      rw [t7_2_tangent_range C q hq]
      exact ⟨a,rfl⟩
    exact (dot_comm _ _).trans
      ((hn.2 _ (C.W_subset (C.mapsTo hq))).2 _ ht)

-- The derivative of the Gauss map along an actual coordinate curve
-- is minus the shape operator applied to the velocity.
theorem chartShapeOperator_along_curve {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (c : ℝ → V2) (t : ℝ)
    (hc : DifferentiableAt ℝ c t) (ht : c t ∈ C.U) :
    HasDerivAt (N.field ∘ c)
      (-(chartShapeOperator N (c t) ht
        (chartTangentEquiv C (c t) ht (deriv c t)) : V3)) t := by
  rw [chartShapeOperator_apply,neg_neg]
  exact ((N.smooth.contDiffAt (C.openU.mem_nhds ht)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt

-- Normal curvature identity for an actual twice-differentiable
-- chart curve, with the second form of the genuine shape operator.
theorem t11_3_chart_normal_acceleration {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (c : ℝ → V2) (t : ℝ)
    (hc : ContDiffAt ℝ 2 c t) (ht : c t ∈ C.U) :
    dot (deriv (deriv (C.X ∘ c)) t) (N.field (c t)) =
      chartSecondForm N (c t) ht
        (chartTangentEquiv C (c t) ht (deriv c t))
        (chartTangentEquiv C (c t) ht (deriv c t)) := by
  have hcd := hc.differentiableAt (by norm_num)
  have hX : ContDiffAt ℝ 2 C.X (c t) :=
    (C.smooth.contDiffAt (C.openU.mem_nhds ht)).of_le (by simp)
  have hγ := hX.comp t hc
  have hT : HasDerivAt (deriv (C.X ∘ c)) (deriv (deriv (C.X ∘ c)) t) t :=
    (hγ.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num) |>.hasDerivAt
  have hn := chartShapeOperator_along_curve N c t hcd ht
  have hmem : ∀ᶠ s in 𝓝 t, c s ∈ C.U :=
    hcd.continuousAt (C.openU.mem_nhds ht)
  have hdiff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ c s :=
    by
      filter_upwards [(hc.of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)).eventually (by norm_num)] with s hs
      exact hs.differentiableAt (by norm_num)
  have ho : (fun s => dot (deriv (C.X ∘ c) s) ((N.field ∘ c) s)) =ᶠ[𝓝 t]
      fun _ => (0:ℝ) := by
    filter_upwards [hmem,hdiff] with s hs hds
    have hXs := (C.smooth.contDiffAt (C.openU.mem_nhds hs)).differentiableAt (by simp)
    rw [(hXs.hasFDerivAt.comp_hasDerivAt s hds.hasDerivAt).deriv]
    exact N.orthogonal _ hs _
  have h := t11_3_derivative_normal hT hn ho
  have hvel : deriv (C.X ∘ c) t = fderiv ℝ C.X (c t) (deriv c t) :=
    (hX.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hcd.hasDerivAt |>.deriv
  rw [hvel] at h
  simp only [Function.comp_apply] at h
  change dot (deriv (deriv (C.X ∘ c)) t) (N.field (c t)) =
    dot (chartShapeOperator N (c t) ht (chartTangentEquiv C (c t) ht (deriv c t)) : V3)
      (fderiv ℝ C.X (c t) (deriv c t))
  rw [h,show -(chartShapeOperator N (c t) ht (chartTangentEquiv C (c t) ht (deriv c t)) : V3) =
      (-1:ℝ) • (chartShapeOperator N (c t) ht (chartTangentEquiv C (c t) ht (deriv c t)) : V3) by simp,
    dot_smul_right,dot_comm (fderiv ℝ C.X (c t) (deriv c t))]
  ring


/-! Principal directions via Mathlib's finite-dimensional spectral theorem.
Transport to EuclideanSpace explicitly; the Pi sup norm is not treated
as a Hilbert norm. -/

theorem euclideanLift_inner {n : ℕ} (v w : V n) :
    inner ℝ (euclideanLift n v) (euclideanLift n w) = dot v w := by
  rw [PiLp.inner_apply]
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (v i) (w i) = v i * w i
  simp [RCLike.inner_apply, mul_comm]

theorem t12_1_chart_principal_basis {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) :
    ∃ b : Module.Basis (Fin 2) ℝ (chartTangent C.X q), ∃ k : Fin 2 → ℝ,
      (∀ i, chartShapeOperator N q hq (b i) = k i • b i) ∧
      (∀ i j, dot (b i : V3) (b j : V3) = if i = j then 1 else 0) := by
  let T := chartTangent C.X q
  let L : T →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (euclideanLift 3).toLinearEquiv.toLinearMap.comp T.subtype
  have hi : Function.Injective L := by
    intro v w h
    apply Subtype.ext
    exact (euclideanLift 3).injective h
  let e := LinearEquiv.ofInjective L hi
  let A := chartShapeOperator N q hq
  let B : L.range →ₗ[ℝ] L.range :=
    e.toLinearMap.comp (A.comp e.symm.toLinearMap)
  have hd : Module.finrank ℝ L.range = 2 :=
    e.finrank_eq.symm.trans (t7_2_dimension C q hq)
  have hinner (u v : T) : inner ℝ (e u) (e v) = dot (u : V3) (v : V3) := by
    change inner ℝ (euclideanLift 3 (u : V3)) (euclideanLift 3 (v : V3)) = _
    exact euclideanLift_inner _ _
  have hB : B.IsSymmetric := by
    intro x y
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    change inner ℝ (e (A (e.symm (e u)))) (e v) =
      inner ℝ (e u) (e (A (e.symm (e v))))
    rw [e.symm_apply_apply,e.symm_apply_apply,hinner,hinner]
    exact t10_4_chartShape_selfAdjoint N q hq u v
  let b₀ := hB.eigenvectorBasis hd
  let b := b₀.toBasis.map e.symm
  have hb (i : Fin 2) : e (b i) = b₀ i := by simp [b]
  refine ⟨b,hB.eigenvalues hd,?_,?_⟩
  · intro i
    apply e.injective
    have he := hB.apply_eigenvectorBasis hd i
    change e (A (e.symm (b₀ i))) = _ at he
    rw [← hb i,e.symm_apply_apply] at he
    simpa [map_smul] using he
  · intro i j
    rw [← hinner,hb,hb]
    exact (orthonormal_iff_ite.mp b₀.orthonormal) i j

theorem t12_1_chart_euler {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) :
    ∃ b : Module.Basis (Fin 2) ℝ (chartTangent C.X q), ∃ k : Fin 2 → ℝ,
      (∀ i, chartShapeOperator N q hq (b i) = k i • b i) ∧
      (∀ i j, dot (b i : V3) (b j : V3) = if i = j then 1 else 0) ∧
      ∀ θ : ℝ, chartSecondForm N q hq
        (Real.cos θ • b 0 + Real.sin θ • b 1)
        (Real.cos θ • b 0 + Real.sin θ • b 1) =
          k 0 * (Real.cos θ)^2 + k 1 * (Real.sin θ)^2 := by
  obtain ⟨b,k,hk,hb⟩ := t12_1_chart_principal_basis N q hq
  refine ⟨b,k,hk,hb,?_⟩
  intro θ
  unfold chartSecondForm
  rw [map_add,map_smul,map_smul,hk 0,hk 1]
  change dot (Real.cos θ • (k 0 • (b 0 : V3)) +
      Real.sin θ • (k 1 • (b 1 : V3)))
    (Real.cos θ • (b 0 : V3) + Real.sin θ • (b 1 : V3)) = _
  simp only [dot_add_left,dot_add_right,dot_smul_left,dot_smul_right,hb]
  norm_num <;> ring


/-! Independence of the shape operator from the chart for a fixed
geometric normal field. The actual local inverse of the second chart
lifts the same surface curve, so no equality of derivatives is assumed. -/

theorem chartTangent_eq_of_same_point {S : Set V3} (C D : SurfaceChart S)
    (q r : V2) (hq : q ∈ C.U) (hr : r ∈ D.U) (hp : C.X q = D.X r) :
    chartTangent C.X q = chartTangent D.X r := by
  apply SetLike.coe_injective
  rw [← t7_2_tangent_range C q hq, hp, t7_2_tangent_range D r hr]

theorem chartNormalDerivative_chart_independent {S : Set V3}
    (C D : SurfaceChart S) (q r : V2) (hq : q ∈ C.U) (hr : r ∈ D.U)
    (hp : C.X q = D.X r) (n : V3 → V3) (hn : GlobalNormal S n)
    (a b : V2) (hv : fderiv ℝ C.X q a = fderiv ℝ D.X r b) :
    fderiv ℝ (n ∘ C.X) q a = fderiv ℝ (n ∘ D.X) r b := by
  let c : ℝ → V2 := fun t => q+t • a
  let γ : ℝ → V3 := C.X ∘ c
  have hc : HasDerivAt c a 0 := hasDerivAt_affine_line q a
  have hc0 : c 0 = q := by simp [c]
  have hγ0 : γ 0 = C.X q := by simp [γ,hc0]
  have hC := (C.smooth.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)
  have hγ : HasDerivAt γ (fderiv ℝ C.X q a) 0 :=
    hC.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm
  obtain ⟨O,g,hO,hpO,hg,he⟩ := chart_inverse_local_extension D r hr
  have hγO : γ 0 ∈ O := by rw [hγ0,hp]; exact hpO
  have hmem : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ S ∩ O := by
    filter_upwards [hc.continuousAt (C.openU.mem_nhds (hc0.symm ▸ hq)),
      hγ.continuousAt (hO.mem_nhds hγO)] with t ht ho
    exact ⟨C.W_subset (C.mapsTo ht),ho⟩
  let δ : ℝ → V2 := g ∘ γ
  have hdg := (hg.contDiffAt (hO.mem_nhds hγO)).differentiableAt (by simp)
  have hδ := hdg.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hδ0 : δ 0 = r := by
    change g (γ 0) = r
    rw [hγ0,hp,(he _ ⟨D.W_subset (D.mapsTo hr),hpO⟩).2,D.leftInv r hr]
  have hcurve : γ =ᶠ[𝓝 (0:ℝ)] D.X ∘ δ := by
    filter_upwards [hmem] with t ht
    have h := he (γ t) ht
    change γ t = D.X (g (γ t))
    rw [h.2,D.rightInv _ h.1]
  have hD := (D.smooth.contDiffAt (D.openU.mem_nhds hr)).differentiableAt (by simp)
  have hDγ := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hδ hδ0.symm
  have hvel := hγ.unique (hDγ.congr_of_eventuallyEq hcurve)
  have hδb : fderiv ℝ g (γ 0) (fderiv ℝ C.X q a) = b := by
    apply D.rankTwo r hr
    exact hvel.symm.trans hv
  have hN := ((hn.1 C).contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)
  have hM := ((hn.1 D).contDiffAt (D.openU.mem_nhds hr)).differentiableAt (by simp)
  have hleft := hN.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm
  have hright := hM.hasFDerivAt.comp_hasDerivAt_of_eq 0 hδ hδ0.symm
  have hnormal : (n ∘ C.X) ∘ c =ᶠ[𝓝 (0:ℝ)] (n ∘ D.X) ∘ δ := by
    filter_upwards [hcurve] with t ht
    exact congrArg n ht
  rw [hδb] at hright
  exact hleft.unique (hright.congr_of_eventuallyEq hnormal)

theorem chartShapeOperator_chart_independent {S : Set V3}
    (C D : SurfaceChart S) (q r : V2) (hq : q ∈ C.U) (hr : r ∈ D.U)
    (hp : C.X q = D.X r) (n : V3 → V3) (hn : GlobalNormal S n)
    (v : chartTangent C.X q) (w : chartTangent D.X r)
    (hvw : (v : V3) = (w : V3)) :
    (chartShapeOperator (chartNormalOfGlobal C n hn) q hq v : V3) =
      (chartShapeOperator (chartNormalOfGlobal D n hn) r hr w : V3) := by
  obtain ⟨a,rfl⟩ := (chartTangentEquiv C q hq).surjective v
  obtain ⟨b,rfl⟩ := (chartTangentEquiv D r hr).surjective w
  rw [chartShapeOperator_apply,chartShapeOperator_apply]
  change -fderiv ℝ (n ∘ C.X) q a = -fderiv ℝ (n ∘ D.X) r b
  rw [chartNormalDerivative_chart_independent C D q r hq hr hp n hn a b hvw]


/-! Gauss and Weingarten equations: decompose actual ambient derivatives
using the nondegenerate metric and the unit normal, then identify the
tangential coefficients with Christoffel's metric formula. -/

def chartHessian (X : V2 → V3) (q : V2) (i j : Fin 2) : V3 :=
  fderiv ℝ (fderiv ℝ X) q (coordinateBasis i) (coordinateBasis j)

theorem chartHessian_symm {S : Set V3} (C : SurfaceChart S)
    (q : V2) (hq : q ∈ C.U) (i j : Fin 2) :
    chartHessian C.X q i j = chartHessian C.X q j i := by
  have hX : ContDiffAt ℝ 2 C.X q :=
    (C.smooth.contDiffAt (C.openU.mem_nhds hq)).of_le (by simp)
  exact (hX.isSymmSndFDerivAt (by
    rw [minSmoothness,if_pos (show IsRCLikeNormedField ℝ from inferInstance)])).eq _ _

theorem chartMetric_entry (X : V2 → V3) (q : V2) (i j : Fin 2) :
    chartMetric X q i j =
      dot (coordinateDerivative X i q) (coordinateDerivative X j q) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem chartMetric_det_ne_zero {S : Set V3} (C : SurfaceChart S)
    (q : V2) (hq : q ∈ C.U) : (chartMetric C.X q).det ≠ 0 := by
  unfold chartMetric
  rw [p8_2_det]
  intro h
  exact rank_two_cross_ne_zero _ (C.rankTwo q hq) ((sqnorm_eq_zero_iff _).mp h)

-- Metric pairing with the coordinate columns is matrix multiplication.
theorem chartMetric_mulVec (X : V2 → V3) (q a : V2) :
    (chartMetric X q).mulVec a =
      fun i => dot (coordinateDerivative X i q) (fderiv ℝ X q a) := by
  funext i
  rw [linearMap2_columns (fderiv ℝ X q) a]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,chartMetric_entry,
    coordinateDerivative,dot_add_right,dot_smul_right]
  ring

def chartTangentCoefficients (X : V2 → V3) (q : V2) (v : V3) : V2 :=
  (chartMetric X q)⁻¹ |>.mulVec (fun i => dot (coordinateDerivative X i q) v)

theorem chartFrame_decompose {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (v : V3) :
    v = fderiv ℝ C.X q (chartTangentCoefficients C.X q v) +
      dot v (N.field q) • N.field q := by
  let z := v - dot v (N.field q) • N.field q
  have hz : z ∈ chartTangent C.X q := by
    rw [chartTangent_eq_normalKernel C q hq (N.field q) (N.unit q hq) (N.orthogonal q hq)]
    apply LinearMap.mem_ker.mpr
    change dot z (N.field q) = 0
    dsimp [z]
    rw [dot_sub_left,dot_smul_left,show dot (N.field q) (N.field q) = 1 from N.unit q hq]
    ring
  obtain ⟨a,ha⟩ := hz
  change fderiv ℝ C.X q a = z at ha
  have hpair : (chartMetric C.X q).mulVec a =
      fun i => dot (coordinateDerivative C.X i q) v := by
    rw [chartMetric_mulVec,ha]
    funext i
    dsimp [z]
    have hs : dot (coordinateDerivative C.X i q) (N.field q) = 0 :=
      N.orthogonal q hq (coordinateBasis i)
    have he : dot (coordinateDerivative C.X i q) (v - dot v (N.field q) • N.field q) =
        dot (coordinateDerivative C.X i q) v := by
      rw [dot_comm (coordinateDerivative C.X i q),dot_sub_left,dot_smul_left,
        dot_comm (N.field q),hs,mul_zero,sub_zero,dot_comm]
    exact he
  have ha' : chartTangentCoefficients C.X q v = a := by
    unfold chartTangentCoefficients
    rw [← hpair,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (chartMetric_det_ne_zero C q hq)),
      Matrix.one_mulVec]
  rw [ha',ha]
  exact (sub_add_cancel v _).symm

-- The derivative of each metric entry is the product rule for the
-- actual coordinate vector fields of the immersion.
theorem chartMetric_derivative {S : Set V3} (C : SurfaceChart S)
    (q : V2) (hq : q ∈ C.U) (i j k : Fin 2) :
    coordinateDerivative (fun x => chartMetric C.X x j k) i q =
      dot (chartHessian C.X q i j) (coordinateDerivative C.X k q) +
      dot (coordinateDerivative C.X j q) (chartHessian C.X q i k) := by
  have hX : ContDiffAt ℝ 2 C.X q :=
    (C.smooth.contDiffAt (C.openU.mem_nhds hq)).of_le (by simp)
  have hDX : ContDiffAt ℝ 1 (fderiv ℝ C.X) q :=
    hX.fderiv_right (m:=1) (by norm_num)
  have hD (j : Fin 2) : HasDerivAt
      (fun t : ℝ => coordinateDerivative C.X j (q+t • coordinateBasis i))
      (chartHessian C.X q i j) 0 := by
    have hd := (hasDerivAt_direction (fderiv ℝ C.X) i q
      (hDX.differentiableAt (by norm_num))).clm_apply
      (hasDerivAt_const (0:ℝ) (coordinateBasis j))
    simpa [coordinateDerivative,chartHessian] using hd
  have hmetric : DifferentiableAt ℝ (fun x => chartMetric C.X x j k) q := by
    simp only [chartMetric_entry,coordinateDerivative,dot]
    fun_prop
  have hh := hasDerivAt_direction _ i q hmetric
  have hd := hasDerivAt_dot (hD j) (hD k)
  rw [show (fun t : ℝ => chartMetric C.X (q+t • coordinateBasis i) j k) =
      (fun t : ℝ => dot (coordinateDerivative C.X j (q+t • coordinateBasis i))
        (coordinateDerivative C.X k (q+t • coordinateBasis i))) by
        funext t; exact chartMetric_entry _ _ _ _] at hh
  simpa using hh.unique hd

theorem chartChristoffel_eq_hessian_coeff {S : Set V3} (C : SurfaceChart S)
    (q : V2) (hq : q ∈ C.U) (l i j : Fin 2) :
    chartChristoffel C.X q l i j =
      chartTangentCoefficients C.X q (chartHessian C.X q i j) l := by
  have h (k : Fin 2) :
      coordinateDerivative (fun x => chartMetric C.X x j k) i q +
      coordinateDerivative (fun x => chartMetric C.X x i k) j q -
      coordinateDerivative (fun x => chartMetric C.X x i j) k q =
        2 * dot (coordinateDerivative C.X k q) (chartHessian C.X q i j) := by
    rw [chartMetric_derivative C q hq i j k,chartMetric_derivative C q hq j i k,
      chartMetric_derivative C q hq k i j,chartHessian_symm C q hq j i,
      chartHessian_symm C q hq k i,chartHessian_symm C q hq k j,
      dot_comm (chartHessian C.X q i j) (coordinateDerivative C.X k q),
      dot_comm (chartHessian C.X q i k) (coordinateDerivative C.X j q)]
    ring
  unfold chartChristoffel christoffel chartTangentCoefficients Matrix.mulVec dotProduct
  simp only [h,Fin.sum_univ_succ]
  ring

def chartSecondCoefficient {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (i j : Fin 2) : ℝ :=
  dot (chartHessian C.X q i j) (N.field q)

theorem p13_1_actual_gauss_formula {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (i j : Fin 2) :
    chartHessian C.X q i j =
      fderiv ℝ C.X q (fun l => chartChristoffel C.X q l i j) +
        chartSecondCoefficient N q i j • N.field q := by
  have he : (fun l => chartChristoffel C.X q l i j) =
      chartTangentCoefficients C.X q (chartHessian C.X q i j) := by
    funext l
    exact chartChristoffel_eq_hessian_coeff C q hq l i j
  rw [he]
  exact chartFrame_decompose N q hq (chartHessian C.X q i j)

theorem chartNormalDerivative_pairing {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (i j : Fin 2) :
    dot (coordinateDerivative N.field i q) (coordinateDerivative C.X j q) =
      -chartSecondCoefficient N q i j := by
  have hX : ContDiffAt ℝ 2 C.X q :=
    (C.smooth.contDiffAt (C.openU.mem_nhds hq)).of_le (by simp)
  have hDX := (hX.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hn := (N.smooth.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)
  have hN := hasDerivAt_direction N.field i q hn
  have hD : HasDerivAt (fun t : ℝ =>
      coordinateDerivative C.X j (q+t • coordinateBasis i))
      (chartHessian C.X q i j) 0 := by
    simpa [coordinateDerivative,chartHessian] using
      (hasDerivAt_direction (fderiv ℝ C.X) i q hDX).clm_apply
        (hasDerivAt_const (0:ℝ) (coordinateBasis j))
  have hc := hasDerivAt_affine_line q (coordinateBasis i)
  have ho : (fun t : ℝ => dot (N.field (q+t • coordinateBasis i))
      (coordinateDerivative C.X j (q+t • coordinateBasis i))) =ᶠ[𝓝 (0:ℝ)]
      fun _ => (0:ℝ) := by
    filter_upwards [hc.continuousAt (C.openU.mem_nhds (by simpa using hq))] with t ht
    exact (dot_comm _ _).trans (N.orthogonal _ ht _)
  have hh := (hasDerivAt_dot hN hD).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ho)
  simp only [zero_smul,add_zero] at hh
  unfold chartSecondCoefficient
  rw [dot_comm (chartHessian C.X q i j) (N.field q)]
  linarith

def chartShapeCoefficients {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (i : Fin 2) : V2 :=
  (chartMetric C.X q)⁻¹ |>.mulVec (fun j => chartSecondCoefficient N q i j)

theorem p13_1_actual_weingarten_formula {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (i : Fin 2) :
    coordinateDerivative N.field i q =
      -fderiv ℝ C.X q (chartShapeCoefficients N q i) := by
  have h := chartFrame_decompose N q hq (coordinateDerivative N.field i q)
  have hzero : dot (coordinateDerivative N.field i q) (N.field q) = 0 :=
    chartNormalDerivative_orthogonal N q hq (coordinateBasis i)
  rw [hzero,zero_smul,add_zero] at h
  have he : chartTangentCoefficients C.X q (coordinateDerivative N.field i q) =
      -chartShapeCoefficients N q i := by
    funext l
    unfold chartTangentCoefficients chartShapeCoefficients
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.neg_apply]
    rw [dot_comm (coordinateDerivative C.X 0 q),dot_comm (coordinateDerivative C.X 1 q),
      chartNormalDerivative_pairing N q hq i 0,chartNormalDerivative_pairing N q hq i 1]
    ring
  rw [h,he,map_neg]


/-! The geometric moving frame and its differentiated equations.
Smoothness of the coefficient fields follows from the nonzero metric
determinant; it is not an extra hypothesis on the surface. -/

theorem chartCoordinateDerivative_smoothAt {S : Set V3} (C : SurfaceChart S)
    (q : V2) (hq : q ∈ C.U) (i : Fin 2) :
    ContDiffAt ℝ ∞ (coordinateDerivative C.X i) q := by
  exact ((C.smooth.contDiffAt (C.openU.mem_nhds hq)).fderiv_right (m:=∞)
    (by simp)).clm_apply contDiffAt_const

theorem chartHessian_smoothAt {S : Set V3} (C : SurfaceChart S)
    (q : V2) (hq : q ∈ C.U) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun x => chartHessian C.X x i j) q := by
  have h := (C.smooth.contDiffAt (C.openU.mem_nhds hq)).fderiv_right (m:=∞) (by simp)
  exact (((h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).clm_apply contDiffAt_const)

theorem chartMetric_entry_smoothAt {S : Set V3} (C : SurfaceChart S)
    (q : V2) (hq : q ∈ C.U) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun x => chartMetric C.X x i j) q := by
  have hi := chartCoordinateDerivative_smoothAt C q hq i
  have hj := chartCoordinateDerivative_smoothAt C q hq j
  simp only [chartMetric_entry,dot]
  fun_prop

theorem chartMetric_inv_entry_smoothAt {S : Set V3} (C : SurfaceChart S)
    (q : V2) (hq : q ∈ C.U) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun x => (chartMetric C.X x)⁻¹ i j) q := by
  have h (a b : Fin 2) := chartMetric_entry_smoothAt C q hq a b
  have hd : ContDiffAt ℝ ∞ (fun x => (chartMetric C.X x).det) q := by
    simp only [Matrix.det_fin_two]
    fun_prop
  have hdet := chartMetric_det_ne_zero C q hq
  have hi : ContDiffAt ℝ ∞ (fun x => (chartMetric C.X x).det⁻¹) q := hd.inv hdet
  simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.adjugate_fin_two,Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp
  · exact hi.mul (h 1 1)
  · exact (hi.mul (h 0 1)).neg
  · exact (hi.mul (h 1 0)).neg
  · exact hi.mul (h 0 0)

theorem chartSecondCoefficient_smoothAt {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun x => chartSecondCoefficient N x i j) q := by
  have h := chartHessian_smoothAt C q hq i j
  have hn := N.smooth.contDiffAt (C.openU.mem_nhds hq)
  unfold chartSecondCoefficient dot
  fun_prop

theorem chartShapeCoefficients_smoothAt {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (i l : Fin 2) :
    ContDiffAt ℝ ∞ (fun x => chartShapeCoefficients N x i l) q := by
  have hg (a b : Fin 2) := chartMetric_inv_entry_smoothAt C q hq a b
  have hb (a b : Fin 2) := chartSecondCoefficient_smoothAt N q hq a b
  simp only [chartShapeCoefficients,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  exact ((hg l 0).mul (hb i 0)).add ((hg l 1).mul (hb i 1))

theorem chartChristoffel_smoothAt {S : Set V3} (C : SurfaceChart S)
    (q : V2) (hq : q ∈ C.U) (l i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun x => chartChristoffel C.X x l i j) q := by
  have hg (a b : Fin 2) := chartMetric_inv_entry_smoothAt C q hq a b
  have hm (a b c : Fin 2) :
      ContDiffAt ℝ ∞ (coordinateDerivative (fun x => chartMetric C.X x a b) c) q :=
    ((chartMetric_entry_smoothAt C q hq a b).fderiv_right (m:=∞)
      (by simp)).clm_apply contDiffAt_const
  simp only [chartChristoffel,christoffel,Fin.sum_univ_two]
  exact (((hg l 0).mul (((hm j 0 i).add (hm i 0 j)).sub (hm i j 0))).add
    ((hg l 1).mul (((hm j 1 i).add (hm i 1 j)).sub (hm i j 1)))).div_const 2

def chartMovingFrame {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) : Mat3 :=
  fun l k => ![coordinateDerivative C.X 0 q l,
    coordinateDerivative C.X 1 q l,N.field q l] k

def chartMovingConnection {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (i : Fin 2) (q : V2) : Mat3 :=
  frameConnection (chartChristoffel C.X q) (chartSecondCoefficient N q)
    (fun l k => chartShapeCoefficients N q k l) i

theorem chartMovingFrame_smoothAt {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) :
    ContDiffAt ℝ ∞ (chartMovingFrame N) q := by
  apply contDiffAt_pi.mpr
  intro l
  apply contDiffAt_pi.mpr
  intro k
  have h0 := chartCoordinateDerivative_smoothAt C q hq 0
  have h1 := chartCoordinateDerivative_smoothAt C q hq 1
  have hn := N.smooth.contDiffAt (C.openU.mem_nhds hq)
  fin_cases k <;> simp [chartMovingFrame] <;> fun_prop

theorem chartMovingConnection_smoothAt {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (i : Fin 2) :
    ContDiffAt ℝ ∞ (chartMovingConnection N i) q := by
  apply contDiffAt_pi.mpr
  intro l
  apply contDiffAt_pi.mpr
  intro k
  have hΓ (a b c : Fin 2) := chartChristoffel_smoothAt C q hq a b c
  have hb (a b : Fin 2) := chartSecondCoefficient_smoothAt N q hq a b
  have hS (a b : Fin 2) := chartShapeCoefficients_smoothAt N q hq a b
  fin_cases l <;> fin_cases k <;> simp [chartMovingConnection,frameConnection] <;> fun_prop

-- A coordinate basis and a unit normal form an actual basis of R^3.
-- Prove injectivity of left multiplication using orthogonality and rank.
theorem chartMovingFrame_left_injective {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) :
    Function.Injective (matProd (chartMovingFrame N q)) := by
  intro A B hab
  have hcol (j : Fin 3) :
      fderiv ℝ C.X q (![A 0 j,A 1 j]:V2) + A 2 j • N.field q =
        fderiv ℝ C.X q (![B 0 j,B 1 j]:V2) + B 2 j • N.field q := by
    funext l
    have hh := congrFun (congrFun hab l) j
    rw [linearMap2_columns (fderiv ℝ C.X q) (![A 0 j,A 1 j]:V2),
      linearMap2_columns (fderiv ℝ C.X q) (![B 0 j,B 1 j]:V2)]
    simpa [matProd,chartMovingFrame,coordinateDerivative,Fin.sum_univ_succ,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm,add_assoc] using hh
  have hlast (j : Fin 3) : A 2 j = B 2 j := by
    have h := congrArg (fun x => dot x (N.field q)) (hcol j)
    simp only [dot_add_left,dot_smul_left,N.orthogonal q hq,
      show dot (N.field q) (N.field q) = 1 from N.unit q hq,
      mul_one,zero_add] at h
    exact h
  have hab2 (j : Fin 3) : (![A 0 j,A 1 j]:V2) = ![B 0 j,B 1 j] := by
    apply C.rankTwo q hq
    have hh := hcol j
    rw [hlast j] at hh
    exact add_right_cancel hh
  funext i j
  fin_cases i
  · exact congrFun (hab2 j) 0
  · exact congrFun (hab2 j) 1
  · exact hlast j

theorem chartMovingFrame_derivative {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (i : Fin 2) :
    coordinateDerivative (chartMovingFrame N) i q =
      matProd (chartMovingFrame N q) (chartMovingConnection N i q) := by
  have hF := (chartMovingFrame_smoothAt N q hq).differentiableAt (by simp)
  have hfd := hasDerivAt_direction (chartMovingFrame N) i q hF
  have hX : ContDiffAt ℝ 2 C.X q :=
    (C.smooth.contDiffAt (C.openU.mem_nhds hq)).of_le (by simp)
  have hDX := (hX.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hcol (k : Fin 2) :
      HasDerivAt (fun t : ℝ => coordinateDerivative C.X k (q+t • coordinateBasis i))
        (chartHessian C.X q i k) 0 := by
    simpa [chartHessian,coordinateDerivative] using
      (hasDerivAt_direction (fderiv ℝ C.X) i q hDX).clm_apply
        (hasDerivAt_const (0:ℝ) (coordinateBasis k))
  have hn := hasDerivAt_direction N.field i q
    ((N.smooth.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp))
  have hG (k : Fin 2) := p13_1_actual_gauss_formula N q hq i k
  have hW := p13_1_actual_weingarten_formula N q hq i
  funext l k
  have h' := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hfd) l)) k
  fin_cases k
  · have hv := h'.unique (by
        simpa [chartMovingFrame] using (hasDerivAt_pi.mp (hcol 0)) l)
    rw [hv]
    have he := congrFun (hG 0) l
    rw [linearMap2_columns] at he
    simpa [chartMovingFrame,chartMovingConnection,frameConnection,matProd,
      Fin.sum_univ_succ,coordinateDerivative,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,mul_comm,add_assoc] using he
  · have hv := h'.unique (by
        simpa [chartMovingFrame] using (hasDerivAt_pi.mp (hcol 1)) l)
    rw [hv]
    have he := congrFun (hG 1) l
    rw [linearMap2_columns] at he
    simpa [chartMovingFrame,chartMovingConnection,frameConnection,matProd,
      Fin.sum_univ_succ,coordinateDerivative,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,mul_comm,add_assoc] using he
  · have hv := h'.unique (by
        simpa [chartMovingFrame] using (hasDerivAt_pi.mp hn) l)
    rw [hv]
    have he := congrFun hW l
    rw [linearMap2_columns] at he
    simp [chartMovingFrame,chartMovingConnection,frameConnection,matProd,
      Fin.sum_univ_succ,coordinateDerivative,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul] at he ⊢
    linarith only [he]

-- Actual mixed-derivative compatibility, with no assumed Gauss identity.
theorem chartMovingConnection_compatible {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) :
    coordinateDerivative (chartMovingConnection N 1) 0 q -
      coordinateDerivative (chartMovingConnection N 0) 1 q +
      matProd (chartMovingConnection N 0 q) (chartMovingConnection N 1 q) -
      matProd (chartMovingConnection N 1 q) (chartMovingConnection N 0 q) = 0 := by
  apply frameCompatibility_of_derivatives (chartMovingFrame N)
  · exact (chartMovingFrame_smoothAt N q hq).of_le (by simp)
  · exact (chartMovingConnection_smoothAt N q hq 0).differentiableAt (by simp)
  · exact (chartMovingConnection_smoothAt N q hq 1).differentiableAt (by simp)
  · exact chartMovingFrame_left_injective N q hq
  · filter_upwards [C.openU.mem_nhds hq] with x hx
    exact chartMovingFrame_derivative N x hx 0
  · filter_upwards [C.openU.mem_nhds hq] with x hx
    exact chartMovingFrame_derivative N x hx 1


/-! Gauss-Codazzi equations for the actual geometric coefficient fields.
The residual is derived from mixed derivatives of the moving frame. -/

theorem chartMovingConnection_partial {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (i j : Fin 2) :
    coordinateDerivative (chartMovingConnection N j) i q =
      frameConnection
        (fun l a b => coordinateDerivative (fun x => chartChristoffel C.X x l a b) i q)
        (fun a b => coordinateDerivative (fun x => chartSecondCoefficient N x a b) i q)
        (fun l a => coordinateDerivative (fun x => chartShapeCoefficients N x a l) i q) j := by
  have hF := hasDerivAt_direction (chartMovingConnection N j) i q
    ((chartMovingConnection_smoothAt N q hq j).differentiableAt (by simp))
  have hΓ (a b c : Fin 2) := hasDerivAt_direction
    (fun x => chartChristoffel C.X x a b c) i q
    ((chartChristoffel_smoothAt C q hq a b c).differentiableAt (by simp))
  have hb (a b : Fin 2) := hasDerivAt_direction
    (fun x => chartSecondCoefficient N x a b) i q
    ((chartSecondCoefficient_smoothAt N q hq a b).differentiableAt (by simp))
  have hS (a b : Fin 2) := hasDerivAt_direction
    (fun x => chartShapeCoefficients N x a b) i q
    ((chartShapeCoefficients_smoothAt N q hq a b).differentiableAt (by simp))
  funext l k
  have hh := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hF) l)) k
  fin_cases l <;> fin_cases k <;>
    simp [chartMovingConnection,frameConnection] at hh ⊢
  all_goals first
    | exact hh.unique (hΓ _ _ _)
    | exact hh.unique (hb _ _)
    | exact hh.unique ((hS _ _).neg)
    | exact hh.unique (hasDerivAt_const (0:ℝ) (0:ℝ))

theorem chartSecondCoefficient_symm {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (i j : Fin 2) :
    chartSecondCoefficient N q i j = chartSecondCoefficient N q j i := by
  unfold chartSecondCoefficient
  rw [chartHessian_symm C q hq i j]

theorem chartChristoffel_lower_symm {S : Set V3} (C : SurfaceChart S)
    (q : V2) (hq : q ∈ C.U) (l i j : Fin 2) :
    chartChristoffel C.X q l i j = chartChristoffel C.X q l j i := by
  rw [chartChristoffel_eq_hessian_coeff C q hq l i j,
    chartChristoffel_eq_hessian_coeff C q hq l j i,chartHessian_symm C q hq i j]

theorem chartConnectionResidual_zero {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) :
    connectionResidual (chartChristoffel C.X q)
      (fun l a b => coordinateDerivative (fun x => chartChristoffel C.X x l a b) 0 q)
      (fun l a b => coordinateDerivative (fun x => chartChristoffel C.X x l a b) 1 q)
      (chartSecondCoefficient N q)
      (fun a b => coordinateDerivative (fun x => chartSecondCoefficient N x a b) 0 q)
      (fun a b => coordinateDerivative (fun x => chartSecondCoefficient N x a b) 1 q)
      (fun l a => chartShapeCoefficients N q a l)
      (fun l a => coordinateDerivative (fun x => chartShapeCoefficients N x a l) 0 q)
      (fun l a => coordinateDerivative (fun x => chartShapeCoefficients N x a l) 1 q) = 0 := by
  have h := chartMovingConnection_compatible N q hq
  rw [chartMovingConnection_partial N q hq 0 1,
    chartMovingConnection_partial N q hq 1 0] at h
  exact h

theorem t13_2_actual_gauss_01 {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (l k : Fin 2) :
    chartRiemann C.X q l k 0 1 =
      chartSecondCoefficient N q 1 k * chartShapeCoefficients N q 0 l -
      chartSecondCoefficient N q 0 k * chartShapeCoefficients N q 1 l := by
  exact t13_2_gauss_coeff _ _ _ _ _ _ _ _ _ (chartConnectionResidual_zero N q hq) l k

theorem t13_2_actual_gauss {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (l k i j : Fin 2) :
    chartRiemann C.X q l k i j =
      chartSecondCoefficient N q j k * chartShapeCoefficients N q i l -
      chartSecondCoefficient N q i k * chartShapeCoefficients N q j l := by
  fin_cases i <;> fin_cases j
  · simp [chartRiemann]
  · exact t13_2_actual_gauss_01 N q hq l k
  · change chartRiemann C.X q l k 1 0 =
      chartSecondCoefficient N q 0 k * chartShapeCoefficients N q 1 l -
      chartSecondCoefficient N q 1 k * chartShapeCoefficients N q 0 l
    have h := t13_2_actual_gauss_01 N q hq l k
    simp only [chartRiemann,Fin.sum_univ_two] at h ⊢
    linear_combination -h
  · simp [chartRiemann]

def chartCovariantSecond {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (i j k : Fin 2) : ℝ :=
  coordinateDerivative (fun x => chartSecondCoefficient N x j k) i q -
    ∑ m : Fin 2, (chartChristoffel C.X q m i j * chartSecondCoefficient N q m k +
      chartChristoffel C.X q m i k * chartSecondCoefficient N q j m)

theorem t13_2_actual_codazzi_01 {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (k : Fin 2) :
    chartCovariantSecond N q 0 1 k = chartCovariantSecond N q 1 0 k := by
  exact t13_2_codazzi_coeff _ _ _ _ _ _ _ _ _ (chartConnectionResidual_zero N q hq)
    (fun m => chartChristoffel_lower_symm C q hq m 0 1) k

theorem t13_2_actual_codazzi {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (i j k : Fin 2) :
    chartCovariantSecond N q i j k = chartCovariantSecond N q j i k := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact t13_2_actual_codazzi_01 N q hq k
  · exact (t13_2_actual_codazzi_01 N q hq k).symm
  · rfl

-- Contract the actual Gauss equation; the inverse metric cancels in
-- each column. No geometric curvature relation is added as a premise.
theorem chartMetric_shapeCoefficients {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (i : Fin 2) :
    (chartMetric C.X q).mulVec (chartShapeCoefficients N q i) =
      fun j => chartSecondCoefficient N q i j := by
  unfold chartShapeCoefficients
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (chartMetric_det_ne_zero C q hq)),
    Matrix.one_mulVec]

theorem actual_gauss_contraction {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) :
    (∑ l : Fin 2, chartMetric C.X q 0 l * chartRiemann C.X q l 1 0 1) =
      chartSecondCoefficient N q 0 0 * chartSecondCoefficient N q 1 1 -
      (chartSecondCoefficient N q 0 1)^2 := by
  have h (i : Fin 2) :
      (∑ l : Fin 2, chartMetric C.X q 0 l * chartShapeCoefficients N q i l) =
        chartSecondCoefficient N q i 0 :=
    congrFun (chartMetric_shapeCoefficients N q hq i) 0
  simp only [t13_2_actual_gauss_01 N q hq]
  calc
    _ = chartSecondCoefficient N q 1 1 *
        (∑ l : Fin 2, chartMetric C.X q 0 l * chartShapeCoefficients N q 0 l) -
        chartSecondCoefficient N q 0 1 *
        (∑ l : Fin 2, chartMetric C.X q 0 l * chartShapeCoefficients N q 1 l) := by
          simp only [Fin.sum_univ_two]; ring
    _ = _ := by
      rw [h 0,h 1,chartSecondCoefficient_symm N q hq 1 0]
      ring

theorem metricGaussCurvature_eq_second_determinant {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) :
    metricGaussCurvature C.X q =
      (chartSecondCoefficient N q 0 0 * chartSecondCoefficient N q 1 1 -
        (chartSecondCoefficient N q 0 1)^2) / (chartMetric C.X q).det := by
  unfold metricGaussCurvature
  rw [actual_gauss_contraction N q hq]


/-! Identify the contracted metric curvature with the determinant of the
genuine tangent-space shape operator. This is the geometric content of
Theorema Egregium, rather than a definition of extrinsic curvature by
the metric expression. -/

def chartSecondMatrix {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => chartSecondCoefficient N q i j

def chartShapeMatrix {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun l i => chartShapeCoefficients N q i l

theorem chartShapeMatrix_eq_inv_metric_mul_second {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) :
    chartShapeMatrix N q = (chartMetric C.X q)⁻¹ * chartSecondMatrix N q := by
  ext l i
  unfold chartShapeMatrix chartShapeCoefficients
  simp only [Matrix.mulVec,dotProduct,Matrix.mul_apply,chartSecondMatrix]
  apply Finset.sum_congr rfl
  intro j _
  rw [chartSecondCoefficient_symm N q hq i j]

theorem chartShapeOperator_coordinates {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (i : Fin 2) :
    (chartTangentEquiv C q hq).symm
      (chartShapeOperator N q hq (chartTangentEquiv C q hq (coordinateBasis i))) =
      chartShapeCoefficients N q i := by
  apply (chartTangentEquiv C q hq).injective
  apply Subtype.ext
  rw [LinearEquiv.apply_symm_apply,chartShapeOperator_apply]
  change -fderiv ℝ N.field q (coordinateBasis i) =
    fderiv ℝ C.X q (chartShapeCoefficients N q i)
  have h := p13_1_actual_weingarten_formula N q hq i
  change fderiv ℝ N.field q (coordinateBasis i) =
    -fderiv ℝ C.X q (chartShapeCoefficients N q i) at h
  rw [h,neg_neg]

theorem chartShapeMatrix_is_matrix_of_operator {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) :
    let b := (Pi.basisFun ℝ (Fin 2)).map (chartTangentEquiv C q hq)
    LinearMap.toMatrix b b (chartShapeOperator N q hq) = chartShapeMatrix N q := by
  dsimp only
  ext l i
  rw [LinearMap.toMatrix_apply]
  have h := chartShapeOperator_coordinates N q hq i
  have hb : Pi.basisFun ℝ (Fin 2) i = coordinateBasis i := by
    funext j
    simp [Pi.basisFun_apply,coordinateBasis,Pi.single_apply]
  rw [Module.Basis.map_apply,hb]
  change (Pi.basisFun ℝ (Fin 2)).repr ((chartTangentEquiv C q hq).symm
    (chartShapeOperator N q hq (chartTangentEquiv C q hq (coordinateBasis i)))) l = _
  rw [h]
  simp [chartShapeMatrix]

theorem chartShapeOperator_det {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) :
    LinearMap.det (chartShapeOperator N q hq) = (chartShapeMatrix N q).det := by
  let b := (Pi.basisFun ℝ (Fin 2)).map (chartTangentEquiv C q hq)
  rw [← LinearMap.det_toMatrix b]
  exact congrArg Matrix.det (chartShapeMatrix_is_matrix_of_operator N q hq)

theorem t14_1_actual_curvature_identity {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) :
    LinearMap.det (chartShapeOperator N q hq) = metricGaussCurvature C.X q := by
  rw [chartShapeOperator_det N q hq,chartShapeMatrix_eq_inv_metric_mul_second N q hq,
    Matrix.det_mul,metricGaussCurvature_eq_second_determinant N q hq]
  have hG := chartMetric_det_ne_zero C q hq
  have hI := Matrix.det_nonsing_inv_mul_det (chartMetric C.X q) (isUnit_iff_ne_zero.mpr hG)
  rw [Matrix.det_fin_two (chartSecondMatrix N q)]
  change ((chartMetric C.X q)⁻¹).det *
      (chartSecondCoefficient N q 0 0 * chartSecondCoefficient N q 1 1 -
       chartSecondCoefficient N q 0 1 * chartSecondCoefficient N q 1 0) = _
  rw [chartSecondCoefficient_symm N q hq 1 0]
  apply (eq_div_iff hG).2
  calc
    _ = (((chartMetric C.X q)⁻¹).det * (chartMetric C.X q).det) *
      (chartSecondCoefficient N q 0 0 * chartSecondCoefficient N q 1 1 -
       (chartSecondCoefficient N q 0 1)^2) := by ring
    _ = _ := by rw [hI,one_mul]

-- Two locally isometric coordinate immersions have equal extrinsic
-- Gauss curvature because their metric fields agree on the overlap.
theorem t14_1_actual_metric_invariance {S T : Set V3}
    {C : SurfaceChart S} {D : SurfaceChart T}
    (N : ChartUnitNormal C) (M : ChartUnitNormal D)
    (U : Set V2) (hU : IsOpen U) (q : V2) (hq : q ∈ U)
    (hC : U ⊆ C.U) (hD : U ⊆ D.U)
    (h : EqOn (chartMetric C.X) (chartMetric D.X) U) :
    LinearMap.det (chartShapeOperator N q (hC hq)) =
      LinearMap.det (chartShapeOperator M q (hD hq)) := by
  rw [t14_1_actual_curvature_identity N q (hC hq),
    t14_1_actual_curvature_identity M q (hD hq)]
  exact metricGaussCurvature_eq_of_metric_on_open C.X D.X U hU q hq h


/-! Covariant differentiation and the geometric geodesic equation.
The tangential and normal parts are computed from the actual derivative
of a vector field along a chart curve. -/

def chartNormalComponent {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q a v : V2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, a i * v j * chartSecondCoefficient N q i j

theorem chartHessian_bilinear_decompose {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (q : V2) (hq : q ∈ C.U) (a v : V2) :
    fderiv ℝ (fderiv ℝ C.X) q a v =
      fderiv ℝ C.X q (fun l => ∑ i : Fin 2, ∑ j : Fin 2,
        chartChristoffel C.X q l i j * a i * v j) +
      chartNormalComponent N q a v • N.field q := by
  let B := fderiv ℝ (fderiv ℝ C.X) q
  let A := fderiv ℝ C.X q
  have hB : B a v =
      (a 0 * v 0) • chartHessian C.X q 0 0 +
      (a 0 * v 1) • chartHessian C.X q 0 1 +
      (a 1 * v 0) • chartHessian C.X q 1 0 +
      (a 1 * v 1) • chartHessian C.X q 1 1 := by
    calc
      B a v = B (a 0 • coordinateBasis 0 + a 1 • coordinateBasis 1)
          (v 0 • coordinateBasis 0 + v 1 • coordinateBasis 1) :=
        congrArg₂ (fun x y => B x y) (vector2_decomposition a) (vector2_decomposition v)
      _ = _ := by
        simp only [map_add,map_smul,ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply,smul_add,smul_smul,chartHessian,B]
        simp only [mul_comm (v 0) (a 0),mul_comm (v 0) (a 1),
          mul_comm (v 1) (a 0),mul_comm (v 1) (a 1)]
        abel
  change B a v = _
  rw [hB,p13_1_actual_gauss_formula N q hq 0 0,
    p13_1_actual_gauss_formula N q hq 0 1,
    p13_1_actual_gauss_formula N q hq 1 0,
    p13_1_actual_gauss_formula N q hq 1 1]
  have hA : (a 0 * v 0) • A (fun l => chartChristoffel C.X q l 0 0) +
      (a 0 * v 1) • A (fun l => chartChristoffel C.X q l 0 1) +
      (a 1 * v 0) • A (fun l => chartChristoffel C.X q l 1 0) +
      (a 1 * v 1) • A (fun l => chartChristoffel C.X q l 1 1) =
      A (fun l => ∑ i : Fin 2, ∑ j : Fin 2,
        chartChristoffel C.X q l i j * a i * v j) := by
    calc
      _ = A ((a 0 * v 0) • (fun l => chartChristoffel C.X q l 0 0) +
        (a 0 * v 1) • (fun l => chartChristoffel C.X q l 0 1) +
        (a 1 * v 0) • (fun l => chartChristoffel C.X q l 1 0) +
        (a 1 * v 1) • (fun l => chartChristoffel C.X q l 1 1)) := by
          simp only [map_add,map_smul]
      _ = _ := by
        apply congrArg A
        funext l
        simp only [Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
  have hN : (a 0 * v 0 * chartSecondCoefficient N q 0 0) +
      (a 0 * v 1 * chartSecondCoefficient N q 0 1) +
      (a 1 * v 0 * chartSecondCoefficient N q 1 0) +
      (a 1 * v 1 * chartSecondCoefficient N q 1 1) =
      chartNormalComponent N q a v := by
    simp only [chartNormalComponent,Fin.sum_univ_two]
    ring
  change _ = A _ + _
  simp only [smul_add,smul_smul]
  calc
    _ = ((a 0 * v 0) • A (fun l => chartChristoffel C.X q l 0 0) +
      (a 0 * v 1) • A (fun l => chartChristoffel C.X q l 0 1) +
      (a 1 * v 0) • A (fun l => chartChristoffel C.X q l 1 0) +
      (a 1 * v 1) • A (fun l => chartChristoffel C.X q l 1 1)) +
      ((a 0 * v 0 * chartSecondCoefficient N q 0 0) +
      (a 0 * v 1 * chartSecondCoefficient N q 0 1) +
      (a 1 * v 0 * chartSecondCoefficient N q 1 0) +
      (a 1 * v 1 * chartSecondCoefficient N q 1 1)) • N.field q := by
        simp only [add_smul]; abel
    _ = _ := by rw [hA,hN]

theorem p13_4_actual_covariant_derivative {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (c v : ℝ → V2) (t : ℝ)
    (hc : DifferentiableAt ℝ c t) (hv : DifferentiableAt ℝ v t)
    (ht : c t ∈ C.U) :
    HasDerivAt (fun s => fderiv ℝ C.X (c s) (v s))
      (fderiv ℝ C.X (c t)
        (covariantComponents (chartChristoffel C.X (c t)) (deriv c t) (v t) (deriv v t)) +
        chartNormalComponent N (c t) (deriv c t) (v t) • N.field (c t)) t := by
  have hX : ContDiffAt ℝ 2 C.X (c t) :=
    (C.smooth.contDiffAt (C.openU.mem_nhds ht)).of_le (by simp)
  have hDX := (hX.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have h := (hDX.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).clm_apply hv.hasDerivAt
  change HasDerivAt (fun s => fderiv ℝ C.X (c s) (v s))
    (fderiv ℝ (fderiv ℝ C.X) (c t) (deriv c t) (v t) +
      fderiv ℝ C.X (c t) (deriv v t)) t at h
  rw [chartHessian_bilinear_decompose N (c t) ht,add_right_comm,← map_add] at h
  convert h using 1
  congr 1
  apply congrArg (fderiv ℝ C.X (c t))
  funext l
  simp [covariantComponents,add_comm]

theorem chartAcceleration_decompose {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (c : ℝ → V2) (t : ℝ)
    (hc : ContDiffAt ℝ 2 c t) (ht : c t ∈ C.U) :
    deriv (deriv (C.X ∘ c)) t =
      fderiv ℝ C.X (c t)
        (geodesicResidual (chartChristoffel C.X (c t)) (deriv c t) (deriv (deriv c) t)) +
      chartNormalComponent N (c t) (deriv c t) (deriv c t) • N.field (c t) := by
  have hcd := hc.differentiableAt (by norm_num)
  have hv := (hc.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have h := p13_4_actual_covariant_derivative N c (deriv c) t hcd hv ht
  have he : deriv (C.X ∘ c) =ᶠ[𝓝 t] (fun s => fderiv ℝ C.X (c s) (deriv c s)) := by
    have hmem := hcd.continuousAt (C.openU.mem_nhds ht)
    have hdiff := (hc.of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)).eventually (by norm_num)
    filter_upwards [hmem,hdiff] with s hs hds
    exact (((C.smooth.contDiffAt (C.openU.mem_nhds hs)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s (hds.differentiableAt (by norm_num)).hasDerivAt).deriv
  exact (h.congr_of_eventuallyEq he).deriv

theorem p15_2_actual_geodesic_equation_at {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (c : ℝ → V2) (t : ℝ)
    (hc : ContDiffAt ℝ 2 c t) (ht : c t ∈ C.U) :
    (∀ w ∈ tangentVelocities S (C.X (c t)),
      dot (deriv (deriv (C.X ∘ c)) t) w = 0) ↔
    geodesicResidual (chartChristoffel C.X (c t)) (deriv c t) (deriv (deriv c) t) = 0 := by
  let R := geodesicResidual (chartChristoffel C.X (c t)) (deriv c t) (deriv (deriv c) t)
  rw [chartAcceleration_decompose N c t hc ht,t7_2_tangent_range C (c t) ht]
  constructor
  · intro h
    have hw : fderiv ℝ C.X (c t) R ∈ chartTangent C.X (c t) := ⟨R,rfl⟩
    have hz := h _ hw
    rw [dot_add_left,dot_smul_left,dot_comm (N.field (c t)),N.orthogonal (c t) ht,
      mul_zero,add_zero] at hz
    apply C.rankTwo (c t) ht
    rw [map_zero]
    exact (sqnorm_eq_zero_iff _).mp hz
  · intro h w hw
    obtain ⟨a,rfl⟩ := hw
    rw [h,map_zero,zero_add,dot_smul_left,dot_comm (N.field (c t))]
    have ho := N.orthogonal (c t) ht a
    change _ * dot (fderiv ℝ C.X (c t) a) (N.field (c t)) = 0
    rw [ho,mul_zero]

theorem p15_2_actual_geodesic_equation {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (c : ℝ → V2) (I : Set ℝ)
    (hc : ∀ t ∈ I, ContDiffAt ℝ 2 c t) (hmap : MapsTo c I C.U)
    (hreg : RegularCurve I (C.X ∘ c)) :
    IsGeodesic S I (C.X ∘ c) ↔
    ∀ t ∈ I, geodesicResidual (chartChristoffel C.X (c t))
      (deriv c t) (deriv (deriv c) t) = 0 := by
  have hS : MapsTo (C.X ∘ c) I S :=
    fun t ht => C.W_subset (C.mapsTo (hmap ht))
  constructor
  · intro h t ht
    exact (p15_2_actual_geodesic_equation_at N c t (hc t ht) (hmap ht)).mp (h.2.2 t ht)
  · intro h
    exact ⟨hreg,hS,fun t ht =>
      (p15_2_actual_geodesic_equation_at N c t (hc t ht) (hmap ht)).mpr (h t ht)⟩


-- A genuine geodesic has constant Euclidean speed on its connected
-- open parameter interval, without a separate orthogonality premise.
theorem p15_2_actual_geodesic_speed {S : Set V3} {C : SurfaceChart S}
    (c : ℝ → V2) (I : Set ℝ) (hI : IsOpen I) (hconn : IsPreconnected I)
    (hc : ∀ t ∈ I, ContDiffAt ℝ 2 c t) (hmap : MapsTo c I C.U)
    (hg : IsGeodesic S I (C.X ∘ c)) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    enorm (deriv (C.X ∘ c) s) = enorm (deriv (C.X ∘ c) t) := by
  have hdiff (x : ℝ) (hx : x ∈ I) : ContDiffAt ℝ 2 (C.X ∘ c) x :=
    ((C.smooth.contDiffAt (C.openU.mem_nhds (hmap hx))).of_le
      (show (2:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).comp x (hc x hx)
  have hvel (x : ℝ) (hx : x ∈ I) :
      deriv (C.X ∘ c) x ∈ tangentVelocities S ((C.X ∘ c) x) := by
    change deriv (C.X ∘ c) x ∈ tangentVelocities S (C.X (c x))
    rw [t7_2_tangent_range C (c x) (hmap hx)]
    refine ⟨deriv c x,?_⟩
    exact (((C.smooth.contDiffAt (C.openU.mem_nhds (hmap hx))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt x
      ((hc x hx).differentiableAt (by norm_num)).hasDerivAt).deriv.symm
  have h := p15_2_speed_constant I hI hconn (C.X ∘ c)
    (fun x hx => ((hdiff x hx).derivWithin (m:=1) (by norm_num)).differentiableAt
      (by norm_num))
    (fun x hx => hg.2.2 x hx _ (hvel x hx)) hs ht
  unfold enorm
  rw [h]

-- Local-isometry preservation in matched coordinate domains. Both
-- curves are actual regular curves on their respective surfaces.
theorem c15_6_actual_geodesic_invariance {S T : Set V3}
    {C : SurfaceChart S} {D : SurfaceChart T}
    (N : ChartUnitNormal C) (M : ChartUnitNormal D)
    (c : ℝ → V2) (I : Set ℝ) (U : Set V2)
    (hU : IsOpen U) (hC : U ⊆ C.U) (hD : U ⊆ D.U)
    (hc : ∀ t ∈ I, ContDiffAt ℝ 2 c t) (hmap : MapsTo c I U)
    (hmetric : EqOn (chartMetric C.X) (chartMetric D.X) U)
    (hregC : RegularCurve I (C.X ∘ c)) (hregD : RegularCurve I (D.X ∘ c)) :
    IsGeodesic S I (C.X ∘ c) ↔ IsGeodesic T I (D.X ∘ c) := by
  rw [p15_2_actual_geodesic_equation N c I hc (fun t ht => hC (hmap ht)) hregC,
    p15_2_actual_geodesic_equation M c I hc (fun t ht => hD (hmap ht)) hregD]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  apply c15_6_equal_metric_residual
  filter_upwards [hU.mem_nhds (hmap ht)] with x hx
  exact hmetric hx


/-! A chart admits a smooth unit normal without an orientability
assumption on the entire surface. -/
def chartCrossNormal {S : Set V3} (C : SurfaceChart S) (q : V2) : V3 :=
  cross (coordinateDerivative C.X 0 q) (coordinateDerivative C.X 1 q)

theorem chartCrossNormal_ne_zero {S : Set V3} (C : SurfaceChart S)
    (q : V2) (hq : q ∈ C.U) : chartCrossNormal C q ≠ 0 :=
  rank_two_cross_ne_zero _ (C.rankTwo q hq)

theorem chartCrossNormal_smooth {S : Set V3} (C : SurfaceChart S) :
    ContDiffOn ℝ ∞ (chartCrossNormal C) C.U := by
  intro q hq
  have h0 := chartCoordinateDerivative_smoothAt C q hq 0
  have h1 := chartCoordinateDerivative_smoothAt C q hq 1
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [chartCrossNormal,cross] <;> fun_prop

def chartCanonicalNormal {S : Set V3} (C : SurfaceChart S) : ChartUnitNormal C where
  field := fun q => (enorm (chartCrossNormal C q))⁻¹ • chartCrossNormal C q
  smooth := by
    have h := chartCrossNormal_smooth C
    have hs : ContDiffOn ℝ ∞ (fun q => sqnorm (chartCrossNormal C q)) C.U := by
      unfold sqnorm dot
      fun_prop
    have hne : ∀ q ∈ C.U, sqnorm (chartCrossNormal C q) ≠ 0 := by
      intro q hq hz
      exact chartCrossNormal_ne_zero C q hq ((sqnorm_eq_zero_iff _).mp hz)
    have he : ContDiffOn ℝ ∞ (fun q => enorm (chartCrossNormal C q)) C.U :=
      hs.sqrt hne
    exact (he.inv (fun q hq => (enorm_pos (chartCrossNormal_ne_zero C q hq)).ne')).smul h
  unit := by
    intro q hq
    have h := (enorm_pos (chartCrossNormal_ne_zero C q hq)).ne'
    rw [sqnorm_smul,← enorm_sq]
    field_simp
  orthogonal := by
    intro q hq a
    change dot (fderiv ℝ C.X q a)
      ((enorm (chartCrossNormal C q))⁻¹ • chartCrossNormal C q) = 0
    rw [linearMap2_columns,dot_add_left,dot_smul_left,dot_smul_left,
      dot_smul_right,dot_smul_right]
    unfold chartCrossNormal coordinateDerivative
    rw [dot_comm _ (cross _ _),cross_left_orthogonal,
      dot_comm _ (cross _ _),cross_right_orthogonal]
    ring

/-! Parallel transport is the linear ODE with the actual Christoffel
coefficients of the immersion. -/
abbrev ParallelMatrix := Fin 2 → Fin 2 → ℝ

def parallelMatrixOperator (A : ParallelMatrix) : V2 →L[ℝ] V2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v l => ∑ k : Fin 2, A l k * v k
      map_add' := by
        intro v w
        funext l
        simp [Fin.sum_univ_two]
        ring
      map_smul' := by
        intro a v
        funext l
        simp [Fin.sum_univ_two]
        ring }

theorem parallelMatrixOperator_continuous : Continuous parallelMatrixOperator := by
  let L : ParallelMatrix →ₗ[ℝ] (V2 →L[ℝ] V2) :=
    { toFun := parallelMatrixOperator
      map_add' := by
        intro A B
        ext v l
        simp [parallelMatrixOperator,Fin.sum_univ_two]
        ring
      map_smul' := by
        intro a A
        ext v l
        simp [parallelMatrixOperator,Fin.sum_univ_two]
        ring }
  exact L.continuous_of_finiteDimensional

def parallelMatrix (X : V2 → V3) (q a : V2) : ParallelMatrix :=
  fun l k => -(∑ i : Fin 2, chartChristoffel X q l i k * a i)

theorem parallelMatrix_covariant_zero (X : V2 → V3) (q a v d : V2) :
    covariantComponents (chartChristoffel X q) a v d = 0 ↔
      d = parallelMatrixOperator (parallelMatrix X q a) v := by
  constructor
  · intro h
    funext l
    have hh := congrFun h l
    simp [covariantComponents,parallelMatrixOperator,parallelMatrix,Fin.sum_univ_two] at hh ⊢
    linarith only [hh]
  · intro h
    funext l
    rw [h]
    simp [covariantComponents,parallelMatrixOperator,parallelMatrix,Fin.sum_univ_two]
    ring

theorem chartParallelMatrix_smooth {S : Set V3} (C : SurfaceChart S)
    (c : ℝ → V2) (I : Set ℝ) (hI : IsOpen I)
    (hc : ContDiffOn ℝ ∞ c I) (hmap : MapsTo c I C.U) :
    ContDiffOn ℝ ∞ (fun t => parallelMatrix C.X (c t) (deriv c t)) I := by
  have hv := hc.deriv_of_isOpen hI (m:=∞) (by simp)
  apply contDiffOn_pi.mpr
  intro l
  apply contDiffOn_pi.mpr
  intro k
  have hΓ (i : Fin 2) : ContDiffOn ℝ ∞ (fun t => chartChristoffel C.X (c t) l i k) I := by
    intro t ht
    exact ((chartChristoffel_smoothAt C (c t) (hmap ht) l i k).comp t
      (hc.contDiffAt (hI.mem_nhds ht))).contDiffWithinAt
  simp only [parallelMatrix,Fin.sum_univ_two]
  fun_prop

theorem parallelSolution_smooth (A : ℝ → ParallelMatrix) (v : ℝ → V2)
    (I : Set ℝ) (hI : IsOpen I) (hA : ContDiffOn ℝ ∞ A I)
    (hv : ∀ t ∈ I, HasDerivAt v (parallelMatrixOperator (A t) (v t)) t) :
    ContDiffOn ℝ ∞ v I := by
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr (fun t ht => (hv t ht).continuousAt.continuousWithinAt)
  | succ n ih =>
    have hd : DifferentiableOn ℝ v I :=
      fun t ht => (hv t ht).differentiableAt.differentiableWithinAt
    have hp : ContDiffOn ℝ n (fun t => parallelMatrixOperator (A t) (v t)) I := by
      have hAn := hA.of_le (show (n:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)
      apply contDiffOn_pi.mpr
      intro l
      change ContDiffOn ℝ n (fun t => ∑ k : Fin 2, A t l k * v t k) I
      simp only [Fin.sum_univ_two]
      fun_prop
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_deriv_of_isOpen hI).mpr
    exact ⟨hd,by simp,hp.congr (fun t ht => (hv t ht).deriv)⟩

theorem p13_9_actual_parallel_exists_unique {S : Set V3} (C : SurfaceChart S)
    (c : ℝ → V2) (I : Set ℝ) (hI : IsOpen I)
    (hinterval : ∀ a ∈ I, ∀ b ∈ I, Icc a b ⊆ I)
    (hc : ContDiffOn ℝ ∞ c I) (hmap : MapsTo c I C.U)
    (s : ℝ) (hs : s ∈ I) (v₀ : V2) :
    ∃ v : ℝ → V2, v s = v₀ ∧ ContDiffOn ℝ ∞ v I ∧
      IsParallel (fun t => chartChristoffel C.X (c t)) (deriv c) v I ∧
      ∀ w : ℝ → V2, w s = v₀ → ContDiffOn ℝ ∞ w I →
        IsParallel (fun t => chartChristoffel C.X (c t)) (deriv c) w I → EqOn w v I := by
  let A := fun t => parallelMatrix C.X (c t) (deriv c t)
  have hA : ContDiffOn ℝ ∞ A I := chartParallelMatrix_smooth C c I hI hc hmap
  obtain ⟨v,hv₀,hv,hu⟩ := p5_2_interval_linear_exists_unique
    (parallelMatrixOperator ∘ A) I hinterval s hs v₀
    (parallelMatrixOperator_continuous.comp_continuousOn hA.continuousOn)
  have hd : ∀ t ∈ I, HasDerivAt v (parallelMatrixOperator (A t) (v t)) t :=
    fun t ht => (hv t ht).hasDerivAt (hI.mem_nhds ht)
  refine ⟨v,hv₀,parallelSolution_smooth A v I hI hA hd,?_,?_⟩
  · intro t ht
    exact (parallelMatrix_covariant_zero C.X (c t) (deriv c t) (v t) (deriv v t)).mpr
      (hd t ht).deriv
  · intro w hw₀ hwsm hw
    apply hu w hw₀
    intro t ht
    have he := (parallelMatrix_covariant_zero C.X (c t) (deriv c t) (w t) (deriv w t)).mp (hw t ht)
    have h := ((hwsm.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    rw [he] at h
    exact h.hasDerivWithinAt

theorem p13_5_actual_metric_derivative {S : Set V3} {C : SurfaceChart S}
    (N : ChartUnitNormal C) (c v w : ℝ → V2) (t : ℝ)
    (hc : DifferentiableAt ℝ c t) (hv : DifferentiableAt ℝ v t)
    (hw : DifferentiableAt ℝ w t) (ht : c t ∈ C.U) :
    HasDerivAt (fun s => dot (fderiv ℝ C.X (c s) (v s)) (fderiv ℝ C.X (c s) (w s)))
      (dot (fderiv ℝ C.X (c t)
          (covariantComponents (chartChristoffel C.X (c t)) (deriv c t) (v t) (deriv v t)))
          (fderiv ℝ C.X (c t) (w t)) +
        dot (fderiv ℝ C.X (c t) (v t))
          (fderiv ℝ C.X (c t)
          (covariantComponents (chartChristoffel C.X (c t)) (deriv c t) (w t) (deriv w t)))) t := by
  have h := hasDerivAt_dot (p13_4_actual_covariant_derivative N c v t hc hv ht)
    (p13_4_actual_covariant_derivative N c w t hc hw ht)
  rw [dot_add_left,dot_add_right,dot_smul_left,dot_smul_right,
    dot_comm (N.field (c t)) (fderiv ℝ C.X (c t) (w t)),
    N.orthogonal (c t) ht (w t),N.orthogonal (c t) ht (v t),mul_zero,mul_zero,
    add_zero,add_zero] at h
  exact h

theorem p13_9_actual_parallel_preserves_inner {S : Set V3} (C : SurfaceChart S)
    (c v w : ℝ → V2) (I : Set ℝ) (hI : IsOpen I) (hconn : IsPreconnected I)
    (hc : ContDiffOn ℝ ∞ c I) (hv : ContDiffOn ℝ ∞ v I)
    (hw : ContDiffOn ℝ ∞ w I) (hmap : MapsTo c I C.U)
    (hpv : IsParallel (fun t => chartChristoffel C.X (c t)) (deriv c) v I)
    (hpw : IsParallel (fun t => chartChristoffel C.X (c t)) (deriv c) w I)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    dot (fderiv ℝ C.X (c s) (v s)) (fderiv ℝ C.X (c s) (w s)) =
      dot (fderiv ℝ C.X (c t) (v t)) (fderiv ℝ C.X (c t) (w t)) := by
  let F := fun u => dot (fderiv ℝ C.X (c u) (v u)) (fderiv ℝ C.X (c u) (w u))
  have hzero : ∀ u ∈ I, HasDerivAt F 0 u := by
    intro u hu
    have h := p13_5_actual_metric_derivative (chartCanonicalNormal C) c v w u
      ((hc.contDiffAt (hI.mem_nhds hu)).differentiableAt (by simp))
      ((hv.contDiffAt (hI.mem_nhds hu)).differentiableAt (by simp))
      ((hw.contDiffAt (hI.mem_nhds hu)).differentiableAt (by simp)) (hmap hu)
    rw [hpv u hu,hpw u hu] at h
    simp only [map_zero] at h
    simpa [F,dot] using h
  exact hI.is_const_of_deriv_eq_zero hconn
    (fun u hu => (hzero u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hzero u hu).deriv) hs ht


/-! Local geodesics: solve the actual autonomous system on the tangent
coordinate variables, then establish regularity and the geometric
equation. The system is smooth because the metric is nondegenerate. -/
def chartGeodesicSystem (X : V2 → V3) (y : V2 × V2) : V2 × V2 :=
  (y.2, parallelMatrixOperator (parallelMatrix X y.1 y.2) y.2)

theorem chartGeodesicSystem_smoothAt {S : Set V3} (C : SurfaceChart S)
    (y : V2 × V2) (hy : y.1 ∈ C.U) :
    ContDiffAt ℝ ∞ (chartGeodesicSystem C.X) y := by
  unfold chartGeodesicSystem
  apply ContDiffAt.prodMk
  · fun_prop
  · apply contDiffAt_pi.mpr
    intro l
    have hg (i k : Fin 2) : ContDiffAt ℝ ∞
        (fun z : V2 × V2 => chartChristoffel C.X z.1 l i k) y :=
      (chartChristoffel_smoothAt C y.1 hy l i k).comp y contDiffAt_fst
    change ContDiffAt ℝ ∞
      (fun z : V2 × V2 => ∑ k : Fin 2,
        -(∑ i : Fin 2, chartChristoffel C.X z.1 l i k * z.2 i) * z.2 k) y
    simp only [Fin.sum_univ_two]
    fun_prop

theorem chartGeodesicSystem_smoothOn {S : Set V3} (C : SurfaceChart S) :
    ContDiffOn ℝ ∞ (chartGeodesicSystem C.X)
      (Prod.fst ⁻¹' C.U : Set (V2 × V2)) := by
  intro y hy
  exact (chartGeodesicSystem_smoothAt C y hy).contDiffWithinAt

theorem chartGeodesicSolution_smooth {S : Set V3} (C : SurfaceChart S)
    (y : ℝ → V2 × V2) (I : Set ℝ) (hI : IsOpen I)
    (hmap : ∀ t ∈ I, (y t).1 ∈ C.U)
    (hy : ∀ t ∈ I, HasDerivAt y (chartGeodesicSystem C.X (y t)) t) :
    ContDiffOn ℝ ∞ y I := by
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr (fun t ht => (hy t ht).continuousAt.continuousWithinAt)
  | succ n ih =>
    have hd : DifferentiableOn ℝ y I :=
      fun t ht => (hy t ht).differentiableAt.differentiableWithinAt
    have hp : ContDiffOn ℝ n (chartGeodesicSystem C.X ∘ y) I :=
      ((chartGeodesicSystem_smoothOn C).of_le
        (show (n:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).comp ih hmap
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_deriv_of_isOpen hI).mpr
    exact ⟨hd,by simp,hp.congr (fun t ht => (hy t ht).deriv)⟩

theorem p15_3_actual_geodesic_local_exists {S : Set V3} (C : SurfaceChart S)
    (q a : V2) (hq : q ∈ C.U) (ha : a ≠ 0) :
    ∃ (c : ℝ → V2) (δ : ℝ), 0 < δ ∧ c 0 = q ∧ deriv c 0 = a ∧
      ContDiffOn ℝ ∞ c (Ioo (-δ) δ) ∧ MapsTo c (Ioo (-δ) δ) C.U ∧
      IsGeodesic S (Ioo (-δ) δ) (C.X ∘ c) := by
  let f := chartGeodesicSystem C.X
  have hf : ContDiffAt ℝ 1 f (q,a) :=
    (chartGeodesicSystem_smoothAt C (q,a) hq).of_le (by simp)
  obtain ⟨y,hy₀,ε,hε,hy⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (0:ℝ)
  have h0 : (0:ℝ) ∈ Ioo (-ε) ε := ⟨by linarith,hε⟩
  have hyc : ContinuousAt y 0 := (hy 0 (by simpa using h0)).continuousAt
  have hy1 : (y 0).1 = q := congrArg Prod.fst hy₀
  have hy2 : (y 0).2 = a := congrArg Prod.snd hy₀
  have hq' : (y 0).1 ∈ C.U := by rw [hy1]; exact hq
  have hmem : ∀ᶠ t in 𝓝 (0:ℝ), (y t).1 ∈ C.U :=
    hyc.fst (C.openU.mem_nhds hq')
  have hne : ∀ᶠ t in 𝓝 (0:ℝ), (y t).2 ≠ 0 :=
    hyc.snd (isClosed_singleton.isOpen_compl.mem_nhds
      (show (y 0).2 ∈ ({0}:Set V2)ᶜ from by simpa [hy2] using ha))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_Ioo.mem_nhds h0) (inter_mem hmem hne))
  let I := Ioo (-δ) δ
  have hsub : ∀ t ∈ I, t ∈ Ioo (-ε) ε ∧ (y t).1 ∈ C.U ∧ (y t).2 ≠ 0 := by
    intro t ht
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ht
  have hder : ∀ t ∈ I, HasDerivAt y (f (y t)) t := fun t ht => hy t (by simpa using (hsub t ht).1)
  have hys := chartGeodesicSolution_smooth C y I isOpen_Ioo
    (fun t ht => (hsub t ht).2.1) hder
  let c := fun t => (y t).1
  let v := fun t => (y t).2
  have hcs : ContDiffOn ℝ ∞ c I := hys.fst
  have hvs : ContDiffOn ℝ ∞ v I := hys.snd
  have hcv : ∀ t ∈ I, HasDerivAt c (v t) t := by
    intro t ht
    exact (hder t ht).fst
  have hvd : ∀ t ∈ I, HasDerivAt v
      (parallelMatrixOperator (parallelMatrix C.X (c t) (v t)) (v t)) t := by
    intro t ht
    exact (hder t ht).snd
  have hmap : MapsTo c I C.U := fun t ht => (hsub t ht).2.1
  have hzero : (0:ℝ) ∈ I := ⟨by linarith,hδ⟩
  have heq : ∀ t ∈ I, deriv c t = v t := fun t ht => (hcv t ht).deriv
  have heq2 : ∀ t ∈ I, deriv (deriv c) t = deriv v t := by
    intro t ht
    have h : deriv c =ᶠ[𝓝 t] v := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact heq u hu
    exact h.deriv_eq
  have hγ : ContDiffOn ℝ ∞ (C.X ∘ c) I := C.smooth.comp hcs hmap
  have hreg : RegularCurve I (C.X ∘ c) := by
    refine ⟨⟨convex_Ioo _ _,?_,?_⟩,?_⟩
    · rw [isOpen_Ioo.interior_eq]
      exact ⟨0,hzero⟩
    · intro t ht
      exact ⟨I,isOpen_Ioo,ht,hγ⟩
    · intro t ht hz
      have hX := (C.smooth.contDiffAt (C.openU.mem_nhds (hmap ht))).differentiableAt (by simp)
      have h := (hX.hasFDerivAt.comp_hasDerivAt t (hcv t ht)).deriv
      rw [hz] at h
      have hvzero : v t = 0 := C.rankTwo (c t) (hmap ht)
        (by rw [map_zero]; exact h.symm)
      exact (hsub t ht).2.2 hvzero
  refine ⟨c,δ,hδ,hy1,?_,hcs,hmap,?_⟩
  · rw [heq 0 hzero]
    exact hy2
  · apply (p15_2_actual_geodesic_equation (chartCanonicalNormal C) c I
      (fun t ht => (hcs.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by simp))
      hmap hreg).mpr
    intro t ht
    rw [heq t ht,heq2 t ht,(hvd t ht).deriv]
    exact (parallelMatrix_covariant_zero C.X (c t) (v t) (v t) _).mpr rfl


-- Local uniqueness is a consequence of the actual geodesic equation
-- for the position-velocity pair, not an assumed equality of curves.
theorem chartGeodesic_state_derivative {S : Set V3} (C : SurfaceChart S)
    (c : ℝ → V2) (I : Set ℝ) (hI : IsOpen I)
    (hc : ContDiffOn ℝ ∞ c I) (hmap : MapsTo c I C.U)
    (hg : IsGeodesic S I (C.X ∘ c)) :
    ∀ t ∈ I, HasDerivAt (fun u => (c u,deriv c u))
      (chartGeodesicSystem C.X (c t,deriv c t)) t := by
  intro t ht
  have hs := hc.contDiffAt (hI.mem_nhds ht)
  have h₂ : ContDiffAt ℝ 2 c t := hs.of_le (by simp)
  have hd := (h₂.differentiableAt (by norm_num)).hasDerivAt
  have hv := ((h₂.derivWithin (m:=1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hr := (p15_2_actual_geodesic_equation_at (chartCanonicalNormal C)
    c t h₂ (hmap ht)).mp (hg.2.2 t ht)
  have he := (parallelMatrix_covariant_zero C.X (c t) (deriv c t)
    (deriv c t) (deriv (deriv c) t)).mp hr
  rw [he] at hv
  exact hd.prodMk hv

theorem p15_3_actual_geodesic_local_unique {S : Set V3} (C : SurfaceChart S)
    (c d : ℝ → V2) (I J : Set ℝ) (hI : IsOpen I) (hJ : IsOpen J)
    (h0I : (0:ℝ) ∈ I) (h0J : (0:ℝ) ∈ J)
    (hc : ContDiffOn ℝ ∞ c I) (hd : ContDiffOn ℝ ∞ d J)
    (hcmap : MapsTo c I C.U) (hdmap : MapsTo d J C.U)
    (hgc : IsGeodesic S I (C.X ∘ c)) (hgd : IsGeodesic S J (C.X ∘ d))
    (hp : c 0 = d 0) (hv : deriv c 0 = deriv d 0) :
    c =ᶠ[𝓝 (0:ℝ)] d := by
  let f := chartGeodesicSystem C.X
  let g := fun t => (c t,deriv c t)
  let h := fun t => (d t,deriv d t)
  have hf : ContDiffAt ℝ 1 f (g 0) :=
    (chartGeodesicSystem_smoothAt C (g 0) (hcmap h0I)).of_le (by simp)
  have hgh : g 0 = h 0 := Prod.ext hp hv
  have hg' : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (f (g t)) t := by
    filter_upwards [hI.mem_nhds h0I] with t ht
    exact chartGeodesic_state_derivative C c I hI hc hcmap hgc t ht
  have hh' : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt h (f (h t)) t := by
    filter_upwards [hJ.mem_nhds h0J] with t ht
    exact chartGeodesic_state_derivative C d J hJ hd hdmap hgd t ht
  obtain ⟨K,B,hB,hLip⟩ := hf.exists_lipschitzOnWith
  have hgB : ∀ᶠ t in 𝓝 (0:ℝ), g t ∈ B :=
    hg'.self_of_nhds.continuousAt hB
  have hhB : ∀ᶠ t in 𝓝 (0:ℝ), h t ∈ B :=
    hh'.self_of_nhds.continuousAt (hgh ▸ hB)
  have he := ODE_solution_unique_of_eventually
    (v := fun _ => f) (s := fun _ => B)
    (Filter.Eventually.of_forall fun _ => hLip)
    (hg'.and hgB) (hh'.and hhB) hgh
  filter_upwards [he] with t ht
  exact congrArg Prod.fst ht


/-! Intrinsic distance: local comparison using the original polygonal
supremum, not an alternative length definition. -/

theorem curveLength_le_of_chord_bound {n : ℕ} (γ : ℝ → V n)
    (a b K : ℝ)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      enorm (γ t - γ s) ≤ K * (t - s)) :
    curveLength γ a b ≤ ENNReal.ofReal (K * (b - a)) := by
  unfold curveLength
  apply sSup_le
  rintro x ⟨P,rfl⟩
  apply ENNReal.ofReal_le_ofReal
  unfold polygonLength
  calc
    _ ≤ ∑ i : Fin P.m, K * (P.t i.succ - P.t i.castSucc) := by
      apply Finset.sum_le_sum
      intro i hi
      exact h _ (partition_point_mem P i.castSucc) _
        (partition_point_mem P i.succ) (P.mono.monotone (Fin.castSucc_lt_succ (i:=i)).le)
    _ = _ := by
      rw [← Finset.mul_sum,fin_telescope P.t,P.last,P.first]

theorem intrinsicDistance_le_path {S : Set V3} {p q : V3}
    (c : PiecewiseSmoothPath S p q) :
    intrinsicDistance S p q ≤ curveLength c.γ 0 1 :=
  sInf_le (Set.mem_range_self c)

theorem intrinsicDistance_self {S : Set V3} (p : V3) (hp : p ∈ S) :
    intrinsicDistance S p p = 0 := by
  let c : PiecewiseSmoothPath S p p :=
    { γ := fun _ => p
      start := rfl
      finish := rfl
      stays := fun _ _ => hp
      continuous := continuous_const.continuousOn
      parts := uniformPartition 0 1 (by norm_num) 1 (by norm_num)
      smoothPieces := fun _ => contDiffOn_const }
  apply le_antisymm _ bot_le
  have h := curveLength_le_of_chord_bound c.γ 0 1 0 (by
    intro s hs t ht hst
    simp [c,enorm,sqnorm,dot])
  exact (intrinsicDistance_le_path c).trans (by simpa using h)

theorem intrinsicDistance_eq_zero_iff {S : Set V3} {p q : V3}
    (hp : p ∈ S) : intrinsicDistance S p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hh := p15_12_intrinsic_lower S p q
    rw [h] at hh
    by_contra hne
    have hpos := enorm_pos (sub_ne_zero.mpr (fun he => hne he.symm))
    exact (not_lt_of_ge hh) (ENNReal.ofReal_pos.mpr hpos)
  · rintro rfl
    exact intrinsicDistance_self p hp

def chartSegment (X : V2 → V3) (p q : V2) (t : ℝ) : V3 :=
  X (p + t • (q - p))

theorem chartSegment_mem_ball (p q : V2) (r : ℝ)
    (hr : 0 < r) (hq : q ∈ Metric.ball p r) (t : ℝ) (ht : t ∈ Icc 0 1) :
    p + t • (q-p) ∈ Metric.ball p r := by
  have hn : ‖q-p‖ < r := by simpa [Metric.mem_ball,dist_eq_norm] using hq
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hn

-- A straight coordinate segment is an actual admissible surface path.
def chartSegmentPath {S : Set V3} (C : SurfaceChart S) (p q : V2)
    (hline : MapsTo (fun t : ℝ => p+t • (q-p)) (Icc 0 1) C.U) :
    PiecewiseSmoothPath S (C.X p) (C.X q) := by
  have hcs : ContDiffOn ℝ 1 (fun t : ℝ => p+t • (q-p)) (Icc 0 1) := by fun_prop
  have hX : ContDiffOn ℝ 1 C.X C.U := C.smooth.of_le (by simp)
  have hs : ContDiffOn ℝ 1 (chartSegment C.X p q) (Icc 0 1) :=
    hX.comp hcs hline
  refine
    { γ := chartSegment C.X p q
      start := by simp [chartSegment]
      finish := by simp [chartSegment]
      stays := fun t ht => C.W_subset (C.mapsTo (hline ht))
      continuous := hs.continuousOn
      parts := uniformPartition 0 1 (by norm_num) 1 (by norm_num)
      smoothPieces := ?_ }
  intro j
  apply hs.mono
  intro t ht
  exact ⟨(partition_point_mem _ j.castSucc).1.trans ht.1,
    ht.2.trans (partition_point_mem _ j.succ).2⟩

-- Euclidean (L²) lengths are estimated using a genuine Lipschitz bound
-- on the Euclidean-lifted coordinate map. The parameter-domain Pi norm
-- is no larger than its Euclidean norm.
theorem pi_norm_le_enorm {n : ℕ} (v : V n) : ‖v‖ ≤ enorm v := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have hi : v i * v i ≤ sqnorm v := by
    unfold sqnorm dot
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  have hsq := enorm_sq v
  have ha : |v i| ^ 2 = v i * v i := by rw [sq_abs,pow_two]
  have hnon : 0 ≤ enorm v := Real.sqrt_nonneg _
  change |v i| ≤ enorm v
  exact (sq_le_sq₀ (abs_nonneg _) hnon).mp (by rw [ha,hsq]; exact hi)

theorem p15_12_actual_local_distance_bound {S : Set V3} (C : SurfaceChart S)
    (p : V2) (hp : p ∈ C.U) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ Metric.ball p r ⊆ C.U ∧
      ∀ q ∈ Metric.ball p r,
        intrinsicDistance S (C.X p) (C.X q) ≤ ENNReal.ofReal (K * enorm (q-p)) := by
  let f := euclideanLift 3 ∘ C.X
  have hf : ContDiffAt ℝ 1 f p :=
    ((euclideanLift 3).contDiff.contDiffAt).comp p
      ((C.smooth.contDiffAt (C.openU.mem_nhds hp)).of_le (by simp))
  obtain ⟨L,W,hW,hLip⟩ := hf.exists_lipschitzOnWith
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (C.openU.mem_nhds hp) hW)
  have hU : Metric.ball p r ⊆ C.U := fun x hx => (hball hx).1
  refine ⟨r,(L:ℝ)+1,hr,by positivity,hU,?_⟩
  intro q hq
  have hline : MapsTo (fun t : ℝ => p+t • (q-p)) (Icc 0 1) C.U :=
    fun t ht => hU (chartSegment_mem_ball p q r hr hq t ht)
  let c := chartSegmentPath C p q hline
  apply (intrinsicDistance_le_path c).trans
  have hbound : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t →
      enorm (c.γ t - c.γ s) ≤ ((L:ℝ)+1) * enorm (q-p) * (t-s) := by
    intro s hs t ht hst
    let x := p+s • (q-p)
    let y := p+t • (q-p)
    have hx : x ∈ W := (hball (chartSegment_mem_ball p q r hr hq s hs)).2
    have hy : y ∈ W := (hball (chartSegment_mem_ball p q r hr hq t ht)).2
    have h := hLip.dist_le_mul y hy x hx
    rw [dist_eq_norm,dist_eq_norm] at h
    have hleft : ‖f y - f x‖ = enorm (C.X y - C.X x) := by
      change ‖euclideanLift 3 (C.X y) - euclideanLift 3 (C.X x)‖ = _
      rw [← map_sub,euclideanLift_norm]
    rw [hleft] at h
    have hsub : y-x = (t-s) • (q-p) := by
      dsimp [x,y]
      rw [sub_smul]
      abel
    rw [hsub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] at h
    change enorm (C.X y - C.X x) ≤ _
    calc
      _ ≤ (L:ℝ) * ((t-s)*‖q-p‖) := h
      _ ≤ (L:ℝ) * ((t-s)*enorm (q-p)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pi_norm_le_enorm (q-p)) (sub_nonneg.mpr hst)) (by positivity)
      _ ≤ ((L:ℝ)+1)*enorm (q-p)*(t-s) := by
        calc
          (L:ℝ) * ((t-s)*enorm (q-p)) ≤ ((L:ℝ)+1) * ((t-s)*enorm (q-p)) :=
            mul_le_mul_of_nonneg_right (by linarith)
              (mul_nonneg (sub_nonneg.mpr hst) (Real.sqrt_nonneg _))
          _ = _ := by ring
  simpa using curveLength_le_of_chord_bound c.γ 0 1 (((L:ℝ)+1)*enorm (q-p)) hbound


-- Reversing the order of vertices and the parameter simultaneously
-- preserves the polygonal length, including the zero-edge case.
def reversePartition (P : Partition 0 1) : Partition 0 1 where
  m := P.m
  t := fun i => 1 - P.t i.rev
  mono := by
    intro i j hij
    have hrev : j.rev < i.rev := by
      apply Fin.rev_lt_iff.mpr
      simpa using hij
    exact sub_lt_sub_left (P.mono hrev) _
  first := by simp [P.last]
  last := by simp [P.first]

theorem enorm_sub_comm {n : ℕ} (x y : V n) :
    enorm (x-y) = enorm (y-x) := by
  rw [← euclideanLift_norm,← euclideanLift_norm,map_sub,map_sub,norm_sub_rev]

theorem reversePartition_succ {m : ℕ} (i : Fin m) :
    i.succ.rev = i.rev.castSucc := by
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_succ,Fin.val_castSucc]
  omega

theorem reversePartition_castSucc {m : ℕ} (i : Fin m) :
    i.castSucc.rev = i.rev.succ := by
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_succ,Fin.val_castSucc]
  omega

theorem polygonLength_reverse {n : ℕ} (γ : ℝ → V n) (P : Partition 0 1) :
    polygonLength (fun t => γ (1-t)) P = polygonLength γ (reversePartition P) := by
  unfold polygonLength
  apply Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin P.m))
  intro i
  change enorm (γ (1-P.t i.succ) - γ (1-P.t i.castSucc)) =
    enorm (γ (1-P.t i.rev.succ.rev) - γ (1-P.t i.rev.castSucc.rev))
  rw [reversePartition_succ,reversePartition_castSucc,Fin.rev_rev]
  exact enorm_sub_comm _ _

theorem reversePartition_involutive (P : Partition 0 1) :
    reversePartition (reversePartition P) = P := by
  cases P with
  | mk m t mono first last =>
    have ht : (fun i : Fin (m+1) => 1-(1-t i.rev.rev)) = t := by
      funext i
      rw [Fin.rev_rev]
      ring
    simp only [reversePartition]
    congr 1

theorem curveLength_reverse {n : ℕ} (γ : ℝ → V n) :
    curveLength (fun t => γ (1-t)) 0 1 = curveLength γ 0 1 := by
  unfold curveLength
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨reversePartition P,congrArg ENNReal.ofReal (polygonLength_reverse γ P).symm⟩
  · rintro ⟨P,rfl⟩
    refine ⟨reversePartition P,?_⟩
    change ENNReal.ofReal (polygonLength (fun t => γ (1-t)) (reversePartition P)) =
      ENNReal.ofReal (polygonLength γ P)
    rw [polygonLength_reverse,reversePartition_involutive]

def reverseSurfacePath {S : Set V3} {p q : V3}
    (c : PiecewiseSmoothPath S p q) : PiecewiseSmoothPath S q p where
  γ := fun t => c.γ (1-t)
  start := by simpa using c.finish
  finish := by simpa using c.start
  stays := by
    intro t ht
    apply c.stays
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  continuous := c.continuous.comp (by fun_prop) (by
    intro t ht
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  parts := reversePartition c.parts
  smoothPieces := by
    intro i
    apply (c.smoothPieces i.rev).comp (by fun_prop)
    intro t ht
    change t ∈ Icc (1 - c.parts.t i.castSucc.rev) (1 - c.parts.t i.succ.rev) at ht
    rw [reversePartition_castSucc,reversePartition_succ] at ht
    change c.parts.t i.rev.castSucc ≤ 1-t ∧ 1-t ≤ c.parts.t i.rev.succ
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩

theorem intrinsicDistance_comm (S : Set V3) (p q : V3) :
    intrinsicDistance S p q = intrinsicDistance S q p := by
  have h (a b : V3) : intrinsicDistance S a b ≤ intrinsicDistance S b a := by
    unfold intrinsicDistance
    apply le_sInf
    rintro x ⟨c,rfl⟩
    have he := intrinsicDistance_le_path (reverseSurfacePath c)
    change intrinsicDistance S a b ≤ curveLength (fun t => c.γ (1-t)) 0 1 at he
    rw [curveLength_reverse] at he
    exact he
  exact le_antisymm (h p q) (h q p)


/-! Bridge the manuscript's endpoint partitions to Mathlib's variation
on ordered sets. This permits interval additivity without replacing
the original definition of length. -/

def partitionNatural {a b : ℝ} (P : Partition a b) (i : ℕ) : ℝ :=
  P.t ⟨min i P.m,by omega⟩

theorem partitionNatural_monotone {a b : ℝ} (P : Partition a b) :
    Monotone (partitionNatural P) := by
  intro i j hij
  apply P.mono.monotone
  exact min_le_min_right P.m hij

theorem partitionNatural_image {a b : ℝ} (P : Partition a b) :
    partitionNatural P '' Iic P.m = range P.t := by
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨min i P.m,by omega⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    refine ⟨i.val,by exact Nat.le_of_lt_succ i.isLt,?_⟩
    unfold partitionNatural
    congr 1
    apply Fin.ext
    exact min_eq_left (Nat.le_of_lt_succ i.isLt)

theorem lifted_edist_eq {n : ℕ} (x y : V n) :
    edist (euclideanLift n x) (euclideanLift n y) = ENNReal.ofReal (enorm (x-y)) := by
  rw [edist_dist,dist_eq_norm,← map_sub,euclideanLift_norm]

theorem polygonLength_eq_variation_range {n : ℕ} (γ : ℝ → V n)
    {a b : ℝ} (P : Partition a b) :
    ENNReal.ofReal (polygonLength γ P) =
      eVariationOn (euclideanLift n ∘ γ) (range P.t) := by
  rw [← partitionNatural_image P,eVariationOn.image_range_of_monotone _
    (partitionNatural_monotone P)]
  unfold polygonLength
  have hn (i : Fin P.m) : 0 ≤ enorm (γ (P.t i.succ) - γ (P.t i.castSucc)) := Real.sqrt_nonneg _
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i),← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  have h₁ : partitionNatural P (i.val+1) = P.t i.succ := by
    unfold partitionNatural
    congr 1
    apply Fin.ext
    exact min_eq_left (by omega)
  have h₀ : partitionNatural P i.val = P.t i.castSucc := by
    unfold partitionNatural
    congr 1
    apply Fin.ext
    exact min_eq_left (by omega)
  simp only [Function.comp_apply,h₁,h₀,lifted_edist_eq]
  rw [enorm_sub_comm]

-- Any finite set of parameter values in an interval can be augmented
-- by the endpoints and sorted into a manuscript partition.
theorem finite_subset_partition_range {a b : ℝ} (hab : a ≤ b)
    (F : Finset ℝ) (hF : ∀ x ∈ F, x ∈ Icc a b) :
    ∃ P : Partition a b, (↑F : Set ℝ) ⊆ range P.t := by
  classical
  let G := insert a (insert b F)
  have ha : a ∈ G := by simp [G]
  have hb : b ∈ G := by simp [G]
  have hG : ∀ x ∈ G, x ∈ Icc a b := by
    intro x hx
    simp only [G,Finset.mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · exact ⟨le_rfl,hab⟩
    · exact ⟨hab,le_rfl⟩
    · exact hF x hx
  have hpos : 0 < G.card := Finset.card_pos.mpr ⟨a,ha⟩
  let m := G.card-1
  have hm : G.card=m+1 := by dsimp [m]; omega
  let e := G.orderEmbOfFin hm
  have he : range e = (↑G : Set ℝ) := Finset.range_orderEmbOfFin G hm
  have hfirst : e 0 = a := by
    have hmin := (hG (e 0) (G.orderEmbOfFin_mem hm 0)).1
    obtain ⟨i,hi⟩ : a ∈ range e := by rw [he]; exact ha
    exact le_antisymm (by rw [← hi]; exact e.monotone (Fin.zero_le i)) hmin
  have hlast : e (Fin.last m) = b := by
    have hmax := (hG (e (Fin.last m)) (G.orderEmbOfFin_mem hm _)).2
    obtain ⟨i,hi⟩ : b ∈ range e := by rw [he]; exact hb
    exact le_antisymm hmax (by rw [← hi]; exact e.monotone (Fin.le_last i))
  let P : Partition a b := ⟨m,e,e.strictMono,hfirst,hlast⟩
  refine ⟨P,?_⟩
  intro x hx
  change x ∈ range e
  rw [he]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)

theorem curveLength_eq_variation {n : ℕ} (γ : ℝ → V n) (a b : ℝ) (hab : a ≤ b) :
    curveLength γ a b = eVariationOn (euclideanLift n ∘ γ) (Icc a b) := by
  apply le_antisymm
  · unfold curveLength
    apply sSup_le
    rintro x ⟨P,rfl⟩
    change ENNReal.ofReal (polygonLength γ P) ≤ _
    rw [polygonLength_eq_variation_range]
    apply eVariationOn.mono
    rintro x ⟨i,rfl⟩
    exact partition_point_mem P i
  · unfold eVariationOn
    apply iSup_le
    rintro ⟨m,⟨u,hu,hus⟩⟩
    let F := (Finset.range (m+1)).image u
    have hF : ∀ x ∈ F, x ∈ Icc a b := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact hus i
    obtain ⟨P,hP⟩ := finite_subset_partition_range hab F hF
    have hs : u '' Iic m ⊆ range P.t := by
      rintro x ⟨i,hi,rfl⟩
      change i ≤ m at hi
      apply hP
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
    have h := eVariationOn.mono (euclideanLift n ∘ γ) hs
    rw [eVariationOn.image_range_of_monotone _ hu,← polygonLength_eq_variation_range] at h
    have hL : ENNReal.ofReal (polygonLength γ P) ≤ curveLength γ a b :=
      le_sSup (Set.mem_range_self P)
    change (∑ i ∈ Finset.range m, edist ((euclideanLift n ∘ γ) (u (i+1))) ((euclideanLift n ∘ γ) (u i))) ≤ curveLength γ a b
    simpa only [edist_comm] using h.trans hL

theorem curveLength_add {n : ℕ} (γ : ℝ → V n) (a b c : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c) :
    curveLength γ a b + curveLength γ b c = curveLength γ a c := by
  rw [curveLength_eq_variation γ a b hab,curveLength_eq_variation γ b c hbc,
    curveLength_eq_variation γ a c (hab.trans hbc)]
  simpa using eVariationOn.Icc_add_Icc (euclideanLift n ∘ γ)
    (s := univ) hab hbc (by simp)

theorem curveLength_congr {n : ℕ} (γ η : ℝ → V n) (a b : ℝ)
    (h : EqOn γ η (Icc a b)) :
    curveLength γ a b = curveLength η a b := by
  have he (P : Partition a b) : polygonLength γ P = polygonLength η P := by
    unfold polygonLength
    apply Finset.sum_congr rfl
    intro i hi
    rw [h (partition_point_mem P i.succ),h (partition_point_mem P i.castSucc)]
  unfold curveLength
  apply congrArg sSup
  congr 1
  funext P
  rw [he P]


/-! Affine reparametrization and joining of two paths. The length
identity is about the original polygonal supremum. -/
theorem curveLength_affine {n : ℕ} (γ : ℝ → V n)
    (a b k d : ℝ) (hab : a ≤ b) (hk : 0 < k) :
    curveLength (fun t => γ (k*t+d)) a b =
      curveLength γ (k*a+d) (k*b+d) := by
  have hends : k*a+d ≤ k*b+d := by gcongr
  rw [curveLength_eq_variation _ a b hab,curveLength_eq_variation _ _ _ hends]
  have hm : MonotoneOn (fun t : ℝ => k*t+d) (Icc a b) := by
    intro s hs t ht hst
    dsimp
    gcongr
  change eVariationOn ((euclideanLift n ∘ γ) ∘ (fun t : ℝ => k*t+d)) (Icc a b) = _
  rw [eVariationOn.comp_eq_of_monotoneOn _ _ hm]
  have himage : (fun t : ℝ => k*t+d) '' Icc a b = Icc (k*a+d) (k*b+d) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨by dsimp; gcongr; exact ht.1,by dsimp; gcongr; exact ht.2⟩
    · intro hx
      refine ⟨(x-d)/k,⟨?_,?_⟩,?_⟩
      · apply (le_div_iff₀ hk).mpr
        linarith [hx.1]
      · apply (div_le_iff₀ hk).mpr
        linarith [hx.2]
      · dsimp
        field_simp [hk.ne']
        <;> ring
  rw [himage]

def joinCurve {n : ℕ} (γ η : ℝ → V n) (t : ℝ) : V n :=
  if t ≤ 1/2 then γ (2*t) else η (2*t-1)

theorem joinCurve_left {n : ℕ} (γ η : ℝ → V n) (t : ℝ) (ht : t ≤ 1/2) :
    joinCurve γ η t = γ (2*t) := by
  unfold joinCurve
  exact if_pos ht

theorem joinCurve_right {n : ℕ} (γ η : ℝ → V n)
    (h : γ 1 = η 0) (t : ℝ) (ht : 1/2 ≤ t) :
    joinCurve γ η t = η (2*t-1) := by
  rcases eq_or_lt_of_le ht with he|he
  · subst t
    norm_num [joinCurve,h]
  · unfold joinCurve
    exact if_neg (not_le_of_gt he)

theorem curveLength_join {n : ℕ} (γ η : ℝ → V n) (h : γ 1 = η 0) :
    curveLength (joinCurve γ η) 0 1 =
      curveLength γ 0 1 + curveLength η 0 1 := by
  rw [← curveLength_add (joinCurve γ η) 0 (1/2) 1 (by norm_num) (by norm_num)]
  have hleft : curveLength (joinCurve γ η) 0 (1/2) = curveLength γ 0 1 := by
    rw [curveLength_congr (joinCurve γ η) (fun t => γ (2*t+0)) 0 (1/2)
      (fun t ht => by
        change joinCurve γ η t = γ (2*t+0)
        rw [joinCurve_left γ η t ht.2,add_zero])]
    simpa using curveLength_affine γ 0 (1/2) 2 0 (by norm_num) (by norm_num)
  have hright : curveLength (joinCurve γ η) (1/2) 1 = curveLength η 0 1 := by
    rw [curveLength_congr (joinCurve γ η) (fun t => η (2*t+(-1))) (1/2) 1
      (fun t ht => by rw [joinCurve_right γ η h t ht.1,sub_eq_add_neg])]
    have ha := curveLength_affine η (1/2) 1 2 (-1) (by norm_num) (by norm_num)
    convert ha using 1 <;> norm_num
  rw [hleft,hright]

def joinPartitionTime (P Q : Partition 0 1) (i : Fin (P.m+Q.m+1)) : ℝ :=
  if hi : i.val ≤ P.m then P.t ⟨i.val,by omega⟩/2
  else (Q.t ⟨i.val-P.m,by omega⟩+1)/2

theorem joinPartitionTime_left (P Q : Partition 0 1)
    (i : Fin (P.m+Q.m+1)) (hi : i.val ≤ P.m) :
    joinPartitionTime P Q i = P.t ⟨i.val,by omega⟩/2 := by
  simp [joinPartitionTime,hi]

theorem joinPartitionTime_right (P Q : Partition 0 1)
    (i : Fin (P.m+Q.m+1)) (hi : P.m ≤ i.val) :
    joinPartitionTime P Q i = (Q.t ⟨i.val-P.m,by omega⟩+1)/2 := by
  by_cases he : i.val = P.m
  · have hl : i.val ≤ P.m := by omega
    rw [joinPartitionTime_left P Q i hl]
    have hP : (⟨i.val,by omega⟩ : Fin (P.m+1)) = Fin.last P.m := Fin.ext he
    have hQ : (⟨i.val-P.m,by omega⟩ : Fin (Q.m+1)) = 0 := by
      apply Fin.ext
      simp [he]
    rw [hP,hQ,P.last,Q.first]
    norm_num
  · have hn : ¬ i.val ≤ P.m := by omega
    simp [joinPartitionTime,hn]

def joinPartition (P Q : Partition 0 1) : Partition 0 1 where
  m := P.m+Q.m
  t := joinPartitionTime P Q
  mono := by
    intro i j hij
    have hij' : i.val < j.val := hij
    by_cases hj : j.val ≤ P.m
    · have hi : i.val ≤ P.m := by omega
      rw [joinPartitionTime_left P Q i hi,joinPartitionTime_left P Q j hj]
      have h := P.mono (show (⟨i.val,by omega⟩ : Fin (P.m+1)) <
        ⟨j.val,by omega⟩ from hij')
      linarith
    · by_cases hi : P.m ≤ i.val
      · have hj' : P.m ≤ j.val := by omega
        rw [joinPartitionTime_right P Q i hi,joinPartitionTime_right P Q j hj']
        have h := Q.mono (show (⟨i.val-P.m,by omega⟩ : Fin (Q.m+1)) <
          ⟨j.val-P.m,by omega⟩ from by change i.val-P.m < j.val-P.m; omega)
        linarith
      · have hi' : i.val ≤ P.m := by omega
        have hj' : P.m ≤ j.val := by omega
        rw [joinPartitionTime_left P Q i hi',joinPartitionTime_right P Q j hj']
        have h1 := (partition_point_mem P ⟨i.val,by omega⟩).2
        have h2 := Q.mono (show (0 : Fin (Q.m+1)) < ⟨j.val-P.m,by omega⟩ from by
          change 0 < j.val-P.m
          omega)
        rw [Q.first] at h2
        linarith
  first := by
    rw [joinPartitionTime_left P Q 0 (by simp)]
    simpa using congrArg (fun x : ℝ => x/2) P.first
  last := by
    rw [joinPartitionTime_right P Q (Fin.last _) (by simp)]
    have he : (⟨(Fin.last (P.m+Q.m)).val-P.m,by omega⟩ : Fin (Q.m+1)) =
        Fin.last Q.m := by
      apply Fin.ext
      simp
    rw [he,Q.last]
    norm_num

def joinSurfacePath {S : Set V3} {p q r : V3}
    (c : PiecewiseSmoothPath S p q) (d : PiecewiseSmoothPath S q r) :
    PiecewiseSmoothPath S p r := by
  have he : c.γ 1 = d.γ 0 := c.finish.trans d.start.symm
  have hl : ∀ t ∈ Icc (0:ℝ) (1/2), 2*t ∈ Icc (0:ℝ) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hr : ∀ t ∈ Icc (1/2:ℝ) 1, 2*t-1 ∈ Icc (0:ℝ) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine
    { γ := joinCurve c.γ d.γ
      start := by simpa [joinCurve] using c.start
      finish := by
        rw [joinCurve_right _ _ he 1 (by norm_num)]
        convert d.finish using 2 <;> norm_num
      stays := ?_
      continuous := ?_
      parts := joinPartition c.parts d.parts
      smoothPieces := ?_ }
  · intro t ht
    by_cases h : t ≤ 1/2
    · rw [joinCurve_left _ _ _ h]
      exact c.stays (hl t ⟨ht.1,h⟩)
    · rw [joinCurve_right _ _ he _ (le_of_not_ge h)]
      exact d.stays (hr t ⟨le_of_not_ge h,ht.2⟩)
  · have hcl : ContinuousOn (joinCurve c.γ d.γ) (Icc 0 (1/2)) :=
      (c.continuous.comp (by fun_prop) hl).congr (fun t ht => joinCurve_left _ _ _ ht.2)
    have hcr : ContinuousOn (joinCurve c.γ d.γ) (Icc (1/2) 1) :=
      (d.continuous.comp (by fun_prop) hr).congr (fun t ht => joinCurve_right _ _ he _ ht.1)
    have hu : Icc (0:ℝ) (1/2) ∪ Icc (1/2:ℝ) 1 = Icc 0 1 := by
      ext t
      constructor
      · rintro (h|h)
        · exact ⟨h.1,by linarith [h.2]⟩
        · exact ⟨by linarith [h.1],h.2⟩
      · intro h
        by_cases hh : t ≤ 1/2
        · exact Or.inl ⟨h.1,hh⟩
        · exact Or.inr ⟨le_of_not_ge hh,h.2⟩
    rw [← hu]
    exact hcl.union_of_isClosed hcr isClosed_Icc isClosed_Icc
  · intro i
    let P := c.parts
    let Q := d.parts
    change ContDiffOn ℝ 1 (joinCurve c.γ d.γ)
      (Icc (joinPartitionTime P Q i.castSucc) (joinPartitionTime P Q i.succ))
    by_cases hi : i.val < P.m
    · let j : Fin P.m := ⟨i.val,hi⟩
      rw [joinPartitionTime_left P Q i.castSucc (by change i.val ≤ P.m; omega),
        joinPartitionTime_left P Q i.succ (by change i.val+1 ≤ P.m; omega)]
      change ContDiffOn ℝ 1 (joinCurve c.γ d.γ)
        (Icc (P.t j.castSucc/2) (P.t j.succ/2))
      have hm : MapsTo (fun t : ℝ => 2*t)
          (Icc (P.t j.castSucc/2) (P.t j.succ/2))
          (Icc (P.t j.castSucc) (P.t j.succ)) := by
        intro t ht
        exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
      apply ((c.smoothPieces j).comp (by fun_prop) hm).congr
      intro t ht
      apply joinCurve_left
      linarith [ht.2,(partition_point_mem P j.succ).2]
    · let j : Fin Q.m := ⟨i.val-P.m,by
        have hh : i.val < P.m+Q.m := i.isLt
        omega⟩
      rw [joinPartitionTime_right P Q i.castSucc (by change P.m ≤ i.val; omega),
        joinPartitionTime_right P Q i.succ (by change P.m ≤ i.val+1; omega)]
      have h1 : (⟨i.castSucc.val-P.m,by
          have hh : i.val < P.m+Q.m := i.isLt
          simp; omega⟩ : Fin (Q.m+1)) = j.castSucc := by
        apply Fin.ext
        rfl
      have h2 : (⟨i.succ.val-P.m,by
          have hh : i.val < P.m+Q.m := i.isLt
          simp; omega⟩ : Fin (Q.m+1)) = j.succ := by
        apply Fin.ext
        change i.val+1-P.m = i.val-P.m+1
        omega
      rw [h1,h2]
      have hm : MapsTo (fun t : ℝ => 2*t-1)
          (Icc ((Q.t j.castSucc+1)/2) ((Q.t j.succ+1)/2))
          (Icc (Q.t j.castSucc) (Q.t j.succ)) := by
        intro t ht
        exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
      apply ((d.smoothPieces j).comp (by fun_prop) hm).congr
      intro t ht
      apply joinCurve_right _ _ he
      linarith [ht.1,(partition_point_mem Q j.castSucc).1]

theorem joinSurfacePath_length {S : Set V3} {p q r : V3}
    (c : PiecewiseSmoothPath S p q) (d : PiecewiseSmoothPath S q r) :
    curveLength (joinSurfacePath c d).γ 0 1 =
      curveLength c.γ 0 1 + curveLength d.γ 0 1 :=
  curveLength_join c.γ d.γ (c.finish.trans d.start.symm)

theorem intrinsicDistance_triangle (S : Set V3) (p q r : V3) :
    intrinsicDistance S p r ≤ intrinsicDistance S p q + intrinsicDistance S q r := by
  unfold intrinsicDistance
  simp only [sInf_range,ENNReal.iInf_add,ENNReal.add_iInf]
  apply le_iInf
  intro d
  apply le_iInf
  intro c
  have h := intrinsicDistance_le_path (joinSurfacePath c d)
  rw [joinSurfacePath_length] at h
  simpa only [intrinsicDistance,sInf_range] using h


-- Local finiteness of the intrinsic distance on the actual subspace
-- topology, obtained from the inverse chart and the coordinate bound.
theorem intrinsicDistance_eventually_finite {S : Set V3}
    (hS : RegularSurface S) (p : S) :
    ∀ᶠ q : S in 𝓝 p, intrinsicDistance S p.val q.val < ⊤ := by
  obtain ⟨C,hp⟩ := hS p.val p.property
  let a := C.inverse p.val
  have ha : a ∈ C.U := C.inverseMapsTo hp
  obtain ⟨r,K,hr,hK,hball,hbound⟩ := p15_12_actual_local_distance_bound C a ha
  obtain ⟨O,hO,hW⟩ := C.relativelyOpen
  let A : Set S := (fun q : S => q.val) ⁻¹' O
  have hA : IsOpen A := hO.preimage continuous_subtype_val
  have hpA : p ∈ A := by
    change p.val ∈ O
    rw [hW] at hp
    exact hp.2
  have hmap : MapsTo (fun q : S => q.val) A C.W := by
    intro q hq
    rw [hW]
    exact ⟨q.property,hq⟩
  have hc : ContinuousAt (fun q : S => C.inverse q.val) p :=
    (C.inverseContinuous.comp continuous_subtype_val.continuousOn hmap).continuousAt
      (hA.mem_nhds hpA)
  have he : ∀ᶠ q : S in 𝓝 p, C.inverse q.val ∈ Metric.ball a r :=
    hc (Metric.ball_mem_nhds a hr)
  filter_upwards [he,hA.mem_nhds hpA] with q hq hqA
  have h := hbound (C.inverse q.val) hq
  change intrinsicDistance S (C.X (C.inverse p.val)) (C.X (C.inverse q.val)) ≤ _ at h
  rw [C.rightInv p.val hp,C.rightInv q.val (hmap hqA)] at h
  exact h.trans_lt ENNReal.ofReal_lt_top

-- The finite-distance class of a fixed point is open and closed in a
-- connected regular surface; hence every pair has finite distance.
theorem p15_12_actual_global_finiteness {S : Set V3}
    (hS : RegularSurface S) (hconn : IsPreconnected S)
    (p q : S) : intrinsicDistance S p.val q.val < ⊤ := by
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hconn
  let A : Set S := {x | intrinsicDistance S p.val x.val < ⊤}
  have hA : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hpx : intrinsicDistance S p.val x.val < ⊤ := hx
    filter_upwards [intrinsicDistance_eventually_finite hS x] with y hy
    change intrinsicDistance S p.val y.val < ⊤
    exact (intrinsicDistance_triangle S p.val x.val y.val).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hpx,hy⟩)
  have hAc : IsOpen Aᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [intrinsicDistance_eventually_finite hS x] with y hy
    intro hyA
    apply hx
    change intrinsicDistance S p.val x.val < ⊤
    have hpy : intrinsicDistance S p.val y.val < ⊤ := hyA
    have hyx : intrinsicDistance S y.val x.val < ⊤ := by
      rw [intrinsicDistance_comm S y.val x.val]
      exact hy
    exact (intrinsicDistance_triangle S p.val y.val x.val).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hpy,hyx⟩)
  have hAp : p ∈ A := by
    change intrinsicDistance S p.val p.val < ⊤
    rw [intrinsicDistance_self p.val p.property]
    exact ENNReal.zero_lt_top
  have hAu : A = univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp hAc,hA⟩ ⟨p,hAp⟩
  have hq : q ∈ A := by rw [hAu]; trivial
  exact hq

theorem p15_12_actual_pathConnected_finiteness {S : Set V3}
    (hS : RegularSurface S) (hconn : IsPathConnected S)
    (p q : S) : intrinsicDistance S p.val q.val < ⊤ :=
  p15_12_actual_global_finiteness hS hconn.isConnected.2 p q


-- Real-valued distance is obtained only after finiteness, rather
-- than silently taking toReal of an infinite infimum.
def realIntrinsicDistance (S : Set V3) (p q : V3) : ℝ :=
  (intrinsicDistance S p q).toReal

theorem p15_12_actual_real_distance_axioms {S : Set V3}
    (hS : RegularSurface S) (hconn : IsPathConnected S) :
    (∀ p q : S, 0 ≤ realIntrinsicDistance S p.val q.val) ∧
    (∀ p q : S, realIntrinsicDistance S p.val q.val = 0 ↔ p = q) ∧
    (∀ p q : S, realIntrinsicDistance S p.val q.val =
      realIntrinsicDistance S q.val p.val) ∧
    (∀ p q r : S, realIntrinsicDistance S p.val r.val ≤
      realIntrinsicDistance S p.val q.val + realIntrinsicDistance S q.val r.val) ∧
    (∀ p q : S, enorm (q.val-p.val) ≤ realIntrinsicDistance S p.val q.val) := by
  have hf (p q : S) : intrinsicDistance S p.val q.val ≠ ⊤ :=
    (p15_12_actual_pathConnected_finiteness hS hconn p q).ne
  refine ⟨fun p q => ENNReal.toReal_nonneg,?_,?_,?_,?_⟩
  · intro p q
    unfold realIntrinsicDistance
    rw [ENNReal.toReal_eq_zero_iff]
    constructor
    · intro h
      have hzero := h.resolve_right (hf p q)
      exact Subtype.ext ((intrinsicDistance_eq_zero_iff p.property).mp hzero)
    · rintro rfl
      exact Or.inl (intrinsicDistance_self p.val p.property)
  · intro p q
    unfold realIntrinsicDistance
    rw [intrinsicDistance_comm S p.val q.val]
  · intro p q r
    unfold realIntrinsicDistance
    rw [← ENNReal.toReal_add (hf p q) (hf q r)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf p q,hf q r⟩)
      (intrinsicDistance_triangle S p.val q.val r.val)
  · intro p q
    have h := ENNReal.toReal_mono (hf p q) (p15_12_intrinsic_lower S p.val q.val)
    have hn : 0 ≤ enorm (q.val-p.val) := Real.sqrt_nonneg _
    rw [ENNReal.toReal_ofReal hn] at h
    exact h

theorem p15_12_actual_real_local_bound {S : Set V3}
    (hS : RegularSurface S) (hconn : IsPathConnected S)
    (C : SurfaceChart S) (p : V2) (hp : p ∈ C.U) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ Metric.ball p r ⊆ C.U ∧
      ∀ q ∈ Metric.ball p r, realIntrinsicDistance S (C.X p) (C.X q) ≤ K*enorm (q-p) := by
  obtain ⟨r,K,hr,hK,hU,h⟩ := p15_12_actual_local_distance_bound C p hp
  refine ⟨r,K,hr,hK,hU,?_⟩
  intro q hq
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h q hq)
  have hn : 0 ≤ K*enorm (q-p) := mul_nonneg hK.le (Real.sqrt_nonneg _)
  rw [ENNReal.toReal_ofReal hn] at hh
  exact hh

-- Initial data in the geometric tangent space, not merely in a chosen
-- coordinate space. Existence does not require a globally chosen normal.
theorem p15_3_actual_geodesic_from_tangent {S : Set V3}
    (hS : RegularSurface S) (p v : V3) (hp : p ∈ S)
    (hv : v ∈ tangentVelocities S p) (hne : v ≠ 0) :
    ∃ (γ : ℝ → V3) (δ : ℝ), 0 < δ ∧ γ 0 = p ∧ deriv γ 0 = v ∧
      IsGeodesic S (Ioo (-δ) δ) γ := by
  obtain ⟨C,hpC⟩ := hS p hp
  let q := C.inverse p
  have hq : q ∈ C.U := C.inverseMapsTo hpC
  have hx : C.X q = p := C.rightInv p hpC
  rw [← hx,t7_2_tangent_range C q hq] at hv
  obtain ⟨a,ha⟩ := hv
  have hane : a ≠ 0 := by
    intro hz
    apply hne
    rw [← ha,hz]
    exact map_zero _
  obtain ⟨c,δ,hδ,hc₀,hcv,hcs,hmap,hg⟩ :=
    p15_3_actual_geodesic_local_exists C q a hq hane
  refine ⟨C.X ∘ c,δ,hδ,?_,?_,hg⟩
  · change C.X (c 0) = p
    rw [hc₀,hx]
  · have h0 : (0:ℝ) ∈ Ioo (-δ) δ := ⟨by linarith,hδ⟩
    have hd := (hcs.contDiffAt (isOpen_Ioo.mem_nhds h0)).differentiableAt (by simp)
    have hX := (C.smooth.contDiffAt (C.openU.mem_nhds (hmap h0))).differentiableAt (by simp)
    rw [(hX.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv,hc₀,hcv]
    exact ha


-- Arbitrary ambient geodesics with the same initial data can both be
-- lifted to one coordinate chart near the initial point. This removes
-- the previous restriction that both curves were already chart lifts.
theorem p15_3_actual_geodesic_geometric_unique {S : Set V3}
    (hS : RegularSurface S) (γ η : ℝ → V3) (I J : Set ℝ)
    (hI : IsOpen I) (hJ : IsOpen J) (h0I : (0:ℝ) ∈ I) (h0J : (0:ℝ) ∈ J)
    (hγ : IsGeodesic S I γ) (hη : IsGeodesic S J η)
    (hp : γ 0 = η 0) (hv : deriv γ 0 = deriv η 0) :
    γ =ᶠ[𝓝 (0:ℝ)] η := by
  obtain ⟨C,hpC⟩ := hS (γ 0) (hγ.2.1 h0I)
  let q := C.inverse (γ 0)
  have hq : q ∈ C.U := C.inverseMapsTo hpC
  have hx : C.X q = γ 0 := C.rightInv _ hpC
  obtain ⟨O,g,hO,hXO,hg,he⟩ := chart_inverse_local_extension C q hq
  have hsm (β : ℝ → V3) (K : Set ℝ) (hb : IsGeodesic S K β) :
      ∀ t ∈ K, ContDiffAt ℝ ∞ β t := by
    intro t ht
    obtain ⟨U,hU,htU,hs⟩ := hb.1.1.2.2 t ht
    exact hs.contDiffAt (hU.mem_nhds htU)
  have hγO : γ 0 ∈ O := hx ▸ hXO
  have hηO : η 0 ∈ O := hp ▸ hγO
  have hγs := hsm γ I hγ
  have hηs := hsm η J hη
  have hγmem : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ I ∧ γ t ∈ O :=
    Filter.Eventually.and (hI.mem_nhds h0I) ((hγs 0 h0I).continuousAt (hO.mem_nhds hγO))
  have hηmem : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ J ∧ η t ∈ O :=
    Filter.Eventually.and (hJ.mem_nhds h0J) ((hηs 0 h0J).continuousAt (hO.mem_nhds hηO))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hγmem.and hηmem)
  let K := Ioo (-δ) δ
  have h0 : (0:ℝ) ∈ K := ⟨by linarith,hδ⟩
  have hK : IsOpen K := isOpen_Ioo
  have hmem : ∀ t ∈ K, (t ∈ I ∧ γ t ∈ O) ∧ (t ∈ J ∧ η t ∈ O) := by
    intro t ht
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ht
  have hlift (β : ℝ → V3) (L : Set ℝ) (hb : IsGeodesic S L β)
      (hsub : K ⊆ L) (hOmap : MapsTo β K O) :
      ContDiffOn ℝ ∞ (g ∘ β) K ∧ MapsTo (g ∘ β) K C.U ∧
      IsGeodesic S K (C.X ∘ (g ∘ β)) ∧ EqOn (C.X ∘ (g ∘ β)) β K := by
    have hsβ : ContDiffOn ℝ ∞ β K :=
      fun t ht => (hsm β L hb t (hsub ht)).contDiffWithinAt
    have hcs := hg.comp hsβ hOmap
    have hmap : MapsTo (g ∘ β) K C.U := by
      intro t ht
      have hh := he (β t) ⟨hb.2.1 (hsub ht),hOmap ht⟩
      change g (β t) ∈ C.U
      rw [hh.2]
      exact C.inverseMapsTo hh.1
    have hEq : EqOn (C.X ∘ (g ∘ β)) β K := by
      intro t ht
      have hh := he (β t) ⟨hb.2.1 (hsub ht),hOmap ht⟩
      change C.X (g (β t)) = β t
      rw [hh.2,C.rightInv _ hh.1]
    have hEv (t : ℝ) (ht : t ∈ K) :
        (C.X ∘ (g ∘ β)) =ᶠ[𝓝 t] β := by
      filter_upwards [hK.mem_nhds ht] with u hu
      exact hEq hu
    have hVel (t : ℝ) (ht : t ∈ K) :
        deriv (C.X ∘ (g ∘ β)) t = deriv β t := (hEv t ht).deriv_eq
    have hAcc (t : ℝ) (ht : t ∈ K) :
        deriv (deriv (C.X ∘ (g ∘ β))) t = deriv (deriv β) t := by
      have h : deriv (C.X ∘ (g ∘ β)) =ᶠ[𝓝 t] deriv β := by
        filter_upwards [hK.mem_nhds ht] with u hu
        exact hVel u hu
      exact h.deriv_eq
    have hsm' := C.smooth.comp hcs hmap
    have hreg : RegularCurve K (C.X ∘ (g ∘ β)) := by
      refine ⟨⟨convex_Ioo _ _,?_,?_⟩,?_⟩
      · rw [hK.interior_eq]
        exact ⟨0,h0⟩
      · intro t ht
        exact ⟨K,hK,ht,hsm'⟩
      · intro t ht
        rw [hVel t ht]
        exact hb.1.2 t (hsub ht)
    refine ⟨hcs,hmap,⟨hreg,?_,?_⟩,hEq⟩
    · intro t ht
      rw [hEq ht]
      exact hb.2.1 (hsub ht)
    · intro t ht
      rw [hAcc t ht,hEq ht]
      exact hb.2.2 t (hsub ht)
  obtain ⟨hc,hcmap,hgc,hce⟩ := hlift γ I hγ
    (fun t ht => (hmem t ht).1.1) (fun t ht => (hmem t ht).1.2)
  obtain ⟨hd,hdmap,hgd,hde⟩ := hlift η J hη
    (fun t ht => (hmem t ht).2.1) (fun t ht => (hmem t ht).2.2)
  have hc₀ : (g ∘ γ) 0 = (g ∘ η) 0 := congrArg g hp
  have hgdγ := (hg.contDiffAt (hO.mem_nhds hγO)).differentiableAt (by simp)
  have hgdη := (hg.contDiffAt (hO.mem_nhds hηO)).differentiableAt (by simp)
  have hcvel := (hgdγ.hasFDerivAt.comp_hasDerivAt 0
    ((hγs 0 h0I).differentiableAt (by simp)).hasDerivAt).deriv
  have hdvel := (hgdη.hasFDerivAt.comp_hasDerivAt 0
    ((hηs 0 h0J).differentiableAt (by simp)).hasDerivAt).deriv
  have hvel : deriv (g ∘ γ) 0 = deriv (g ∘ η) 0 := by
    rw [hcvel,hdvel,hp,hv]
  have h := p15_3_actual_geodesic_local_unique C (g ∘ γ) (g ∘ η) K K
    hK hK h0 h0 hc hd hcmap hdmap hgc hgd hc₀ hvel
  filter_upwards [h,hK.mem_nhds h0] with t ht htK
  exact (hce htK).symm.trans ((congrArg C.X ht).trans (hde htK))


/-! Realize compactly supported coordinate test fields by actual
surface variations. No surjectivity assumption on variation fields
is inserted into the variational theorem. -/
def chartVariation {S : Set V3} (C : SurfaceChart S)
    (c v : ℝ → V2) (e t : ℝ) : V3 :=
  C.X (c t + e • v t)

theorem chartVariation_admissible {S : Set V3} (C : SurfaceChart S)
    (c v : ℝ → V2) (a b : ℝ) (hab : a ≤ b)
    (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v)
    (hmap : MapsTo c (Icc a b) C.U)
    (ha : v a = 0) (hb : v b = 0) :
    ∃ δ > 0,
      ContDiffOn ℝ ∞ (Function.uncurry (chartVariation C c v))
        (Ioo (-δ) δ ×ˢ Icc a b) ∧
      (∀ e ∈ Ioo (-δ) δ, MapsTo (chartVariation C c v e) (Icc a b) S) ∧
      (∀ t, chartVariation C c v 0 t = C.X (c t)) ∧
      (∀ e, chartVariation C c v e a = C.X (c a) ∧
        chartVariation C c v e b = C.X (c b)) ∧
      (∀ t ∈ Icc a b, HasDerivAt (fun e => chartVariation C c v e t)
        (fderiv ℝ C.X (c t) (v t)) 0) := by
  let F : ℝ × ℝ → V2 := fun q => c q.2 + q.1 • v q.2
  have hF : ContDiff ℝ ∞ F := by dsimp [F]; fun_prop
  let O := F ⁻¹' C.U
  have hO : IsOpen O := C.openU.preimage hF.continuous
  have hsub : ({0}:Set ℝ) ×ˢ Icc a b ⊆ O := by
    rintro ⟨e,t⟩ ⟨he,ht⟩
    have he' : e=0 := he
    subst e
    change c t + (0:ℝ) • v t ∈ C.U
    simpa using hmap ht
  obtain ⟨U,W,hU,hW,h0,hD,hUW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hO hsub
  have h0U : (0:ℝ) ∈ U := h0 (by simp)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  have hdom : MapsTo F (Ioo (-δ) δ ×ˢ Icc a b) C.U := by
    rintro ⟨e,t⟩ ⟨he,ht⟩
    apply hUW
    refine ⟨hball (Metric.mem_ball.mpr ?_),hD ht⟩
    rw [Real.dist_eq,sub_zero,abs_lt]
    exact he
  refine ⟨δ,hδ,C.smooth.comp hF.contDiffOn hdom,?_,?_,?_,?_⟩
  · intro e he t ht
    exact C.W_subset (C.mapsTo (hdom (show (e,t) ∈ Ioo (-δ) δ ×ˢ Icc a b from ⟨he,ht⟩)))
  · intro t
    simp [chartVariation]
  · intro e
    simp [chartVariation,ha,hb]
  · intro t ht
    have hX := (C.smooth.contDiffAt (C.openU.mem_nhds (hmap ht))).differentiableAt (by simp)
    exact hX.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hasDerivAt_affine_line (c t) (v t)) (by simp)

theorem chartTestField_tangent {S : Set V3} (C : SurfaceChart S)
    (c v : ℝ → V2) (t : ℝ) (ht : c t ∈ C.U) :
    fderiv ℝ C.X (c t) (v t) ∈ tangentVelocities S (C.X (c t)) := by
  rw [t7_2_tangent_range C (c t) ht]
  exact ⟨v t,rfl⟩

theorem chartVariation_velocity_derivative {S : Set V3} (C : SurfaceChart S)
    (c v : ℝ → V2) (t : ℝ)
    (hc : DifferentiableAt ℝ c t) (hv : DifferentiableAt ℝ v t)
    (ht : c t ∈ C.U) :
    HasDerivAt (fun e => deriv (chartVariation C c v e) t)
      (deriv (fun s => fderiv ℝ C.X (c s) (v s)) t) 0 := by
  let A := fderiv ℝ C.X
  have hX : ContDiffAt ℝ ∞ C.X (c t) :=
    C.smooth.contDiffAt (C.openU.mem_nhds ht)
  have hA : DifferentiableAt ℝ A (c t) :=
    (hX.fderiv_right (m:=1) (by simp)).differentiableAt (by simp)
  have hline := hasDerivAt_affine_line (c t) (v t)
  have hAe : HasDerivAt (fun e : ℝ => A (c t+e • v t))
      (fderiv ℝ A (c t) (v t)) 0 :=
    hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hve : HasDerivAt (fun e : ℝ => deriv c t+e • deriv v t) (deriv v t) 0 :=
    hasDerivAt_affine_line (deriv c t) (deriv v t)
  have hder := hAe.clm_apply hve
  have hAcomp := hA.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt
  have hvar := hAcomp.clm_apply hv.hasDerivAt
  have hs : fderiv ℝ A (c t) (v t) (deriv c t) =
      fderiv ℝ A (c t) (deriv c t) (v t) := by
    exact hX.isSymmSndFDerivAt (by simp) _ _
  have hder' : HasDerivAt
      (fun e : ℝ => A (c t+e • v t) (deriv c t+e • deriv v t))
      (deriv (fun s => A (c s) (v s)) t) 0 := by
    convert hder using 1
    have hvar' : deriv (fun s => A (c s) (v s)) t =
        fderiv ℝ A (c t) (deriv c t) (v t) + A (c t) (deriv v t) := hvar.deriv
    rw [hvar']
    simp only [zero_smul,add_zero]
    rw [hs]
  have he : (fun e => deriv (chartVariation C c v e) t) =ᶠ[𝓝 (0:ℝ)]
      (fun e : ℝ => A (c t+e • v t) (deriv c t+e • deriv v t)) := by
    have hm : ∀ᶠ e : ℝ in 𝓝 0, c t+e • v t ∈ C.U :=
      hline.continuousAt (C.openU.mem_nhds (by simpa using ht))
    filter_upwards [hm] with e he
    have hh : HasDerivAt (fun s => c s+e • v s)
        (deriv c t+e • deriv v t) t :=
      hc.hasDerivAt.add (hv.hasDerivAt.const_smul e)
    have hXd := (C.smooth.contDiffAt (C.openU.mem_nhds he)).differentiableAt (by simp)
    exact (hXd.hasFDerivAt.comp_hasDerivAt t hh).deriv
  exact hder'.congr_of_eventuallyEq he

-- Fundamental lemma for the actual coordinate tangent test fields:
-- a continuous acceleration orthogonal in the integral sense to
-- all such fields is pointwise orthogonal to the tangent plane.
set_option maxHeartbeats 8000000 in
open MeasureTheory in
theorem chartStationarity_detects_tangent {S : Set V3} (C : SurfaceChart S)
    (c : ℝ → V2) (A : ℝ → V3) (a b : ℝ) (hab : a < b)
    (hc : ContinuousOn c (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (hmap : MapsTo c (Icc a b) C.U)
    (hz : ∀ v : ℝ → V2, ContDiff ℝ ∞ v →
      tsupport v ⊆ Ioo a b →
      (∫ t in a..b, dot (A t) (fderiv ℝ C.X (c t) (v t)))=0) :
    ∀ t ∈ Ioo a b, ∀ w ∈ tangentVelocities S (C.X (c t)),
      dot (A t) w = 0 := by
  intro t ht w hw
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  rw [t7_2_tangent_range C (c t) (hmap ht')] at hw
  obtain ⟨u,rfl⟩ := hw
  let f : ℝ → ℝ := fun s => dot (A s) (fderiv ℝ C.X (c s) u)
  have hder : ContinuousOn (fderiv ℝ C.X) C.U :=
    C.smooth.continuousOn_fderiv_of_isOpen C.openU (by simp)
  have hfu : ContinuousOn (fun s => fderiv ℝ C.X (c s) u) (Icc a b) :=
    (hder.comp hc hmap).clm_apply continuousOn_const
  have hf : ContinuousOn f (Icc a b) := dot_continuous.comp_continuousOn (hA.prodMk hfu)
  have hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ interior (Icc a b) →
      (∫ s in Icc a b, f s*φ s)=0 := by
    intro φ hφ hs
    let v : ℝ → V2 := fun s => φ s • u
    have hvs : ContDiff ℝ ∞ v := hφ.smul contDiff_const
    have hsv : tsupport v ⊆ Ioo a b := by
      rw [← interior_Icc]
      apply Subset.trans _ hs
      apply closure_mono
      intro x hx
      change φ x ≠ 0
      intro he
      apply hx
      simp [v,he]
    have hh := hz v hvs hsv
    rw [intervalIntegral.integral_of_le hab.le,← integral_Icc_eq_integral_Ioc] at hh
    have he : (fun s => dot (A s) (fderiv ℝ C.X (c s) (v s))) =
        fun s => f s*φ s := by
      funext s
      change dot (A s) (fderiv ℝ C.X (c s) (φ s • u)) = _
      rw [map_smul,dot_smul_right]
      exact mul_comm _ _
    rwa [he] at hh
  have hft := fundamental_variation_lemma (Icc a b) isCompact_Icc f hf hzero t
    (by rwa [interior_Icc])
  exact hft


section LocalFirstVariation
open MeasureTheory

-- Integration by parts only requires smoothness near the compact
-- interval, not a globally smooth extension of the field.
set_option maxHeartbeats 12000000 in
theorem interval_dot_integrationByParts_local {n : ℕ} (T V : ℝ → V n)
    (a b : ℝ) (hab : a ≤ b)
    (hT : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 T t)
    (hV : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 V t)
    (ha : V a = 0) (hb : V b = 0) :
    (∫ t in a..b, dot (T t) (deriv V t)) =
      -∫ t in a..b, dot (deriv T t) (V t) := by
  have hcT : ContinuousOn T (Icc a b) :=
    fun t ht => (hT t ht).continuousAt.continuousWithinAt
  have hcV : ContinuousOn V (Icc a b) :=
    fun t ht => (hV t ht).continuousAt.continuousWithinAt
  have hdT : ContinuousOn (deriv T) (Icc a b) := by
    intro t ht
    exact ((hT t ht).derivWithin (m:=0) (by norm_num)).continuousAt.continuousWithinAt
  have hdV : ContinuousOn (deriv V) (Icc a b) := by
    intro t ht
    exact ((hV t ht).derivWithin (m:=0) (by norm_num)).continuousAt.continuousWithinAt
  have h₁ : ContinuousOn (fun t => dot (deriv T t) (V t)) (Icc a b) :=
    dot_continuous.comp_continuousOn (hdT.prodMk hcV)
  have h₂ : ContinuousOn (fun t => dot (T t) (deriv V t)) (Icc a b) :=
    dot_continuous.comp_continuousOn (hcT.prodMk hdV)
  have hi₁ : IntervalIntegrable (fun t => dot (deriv T t) (V t)) volume a b := h₁.intervalIntegrable_of_Icc hab
  have hi₂ : IntervalIntegrable (fun t => dot (T t) (deriv V t)) volume a b := h₂.intervalIntegrable_of_Icc hab
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => dot (T t) (V t))
    (f' := fun t => dot (deriv T t) (V t)+dot (T t) (deriv V t))
    (a := a) (b := b)
    (fun t ht => by
      rw [uIcc_of_le hab] at ht
      exact hasDerivAt_dot ((hT t ht).differentiableAt (by norm_num)).hasDerivAt
        ((hV t ht).differentiableAt (by norm_num)).hasDerivAt)
    (hi₁.add hi₂)
  rw [intervalIntegral.integral_add hi₁ hi₂,ha,hb] at h
  have hz (v : Tokuron.CUR.V n) : dot v (0:Tokuron.CUR.V n)=0 := by simp [dot]
  rw [hz,hz,sub_self] at h
  linarith

-- A genuinely local two-parameter velocity family suffices for the
-- first variation of the speed integral on a compact interval.
set_option maxHeartbeats 8000000 in
theorem length_firstVariation_velocity_local (v w : ℝ → ℝ → V3)
    (T V : ℝ → V3) (a b r : ℝ) (hab : a ≤ b) (hr : 0 < r)
    (hv : ContinuousOn (Function.uncurry v) (Icc (-r) r ×ˢ Icc a b))
    (hw : ContinuousOn (Function.uncurry w) (Icc (-r) r ×ˢ Icc a b))
    (hne : ∀ e ∈ Icc (-r) r, ∀ t ∈ Icc a b, v e t ≠ 0)
    (hder : ∀ e ∈ Ioo (-r) r, ∀ t ∈ Icc a b,
      HasDerivAt (fun x => v x t) (w e t) e)
    (hT : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 T t)
    (hV : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 V t)
    (hzero : ∀ t ∈ Icc a b, v 0 t = T t)
    (hvar : ∀ t ∈ Icc a b, w 0 t = deriv V t)
    (hunit : ∀ t ∈ Icc a b, sqnorm (T t) = 1)
    (ha : V a = 0) (hb : V b = 0) :
    HasDerivAt (velocityLengthVariation v a b)
      (-∫ t in a..b, dot (deriv T t) (V t)) 0 := by
  let F := fun e t => enorm (v e t)
  let G := fun e t => dot (w e t) (v e t)/F e t
  have hFc : ContinuousOn (Function.uncurry F) (Icc (-r) r ×ˢ Icc a b) :=
    enorm_continuous.comp_continuousOn hv
  have hGc : ContinuousOn (Function.uncurry G) (Icc (-r) r ×ˢ Icc a b) := by
    apply ContinuousOn.div
    · exact dot_continuous.comp_continuousOn (hw.prodMk hv)
    · exact hFc
    · rintro ⟨e,t⟩ ⟨he,ht⟩
      exact (enorm_pos (hne e he t ht)).ne'
  have h := compact_setIntegral_hasDerivAt (Icc a b) isCompact_Icc r hr F G
    hFc hGc (fun e he t ht =>
      hasDerivAt_enorm (hder e he t ht) (hne e (Ioo_subset_Icc_self he) t ht))
  have hI : (∫ t in Icc a b, G 0 t) = ∫ t in Icc a b, dot (T t) (deriv V t) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp [G,F]
    rw [hzero t ht,hvar t ht,dot_comm]
    simp [enorm,hunit t ht]
  rw [hI] at h
  have he : velocityLengthVariation v a b = fun e => ∫ t in Icc a b, F e t := by
    funext e
    unfold velocityLengthVariation F
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  rw [he]
  have hparts := interval_dot_integrationByParts_local T V a b hab hT hV ha hb
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at hparts
  rw [hparts] at h
  exact h

end LocalFirstVariation


/-! A compact portion of a smooth map on an open domain admits a
global smooth extension agreeing on an open neighborhood, by a
smooth cutoff. This removes global-domain assumptions from the
length formula and from compactly supported variation arguments. -/
set_option maxHeartbeats 8000000 in
theorem smooth_cutoff_extension {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (K O : Set E) (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) (hf : ContDiffOn ℝ ∞ f O) :
    ∃ (g : E → F) (W : Set E), IsOpen W ∧ K ⊆ W ∧
      ContDiff ℝ ∞ g ∧ EqOn g f W := by
  obtain ⟨U,hU,hKU,hUO⟩ := hK.exists_isOpen_closure_subset
    (hO.mem_nhdsSet.mpr hKO)
  obtain ⟨W,hW,hKW,hWU⟩ := hK.exists_isOpen_closure_subset
    (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨φ,hφ,hφrange,hφsupp,hφone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n:=⊤) hU isClosed_closure hWU
  let g := fun x => φ x • f x
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ O
    · exact hφ.contDiffAt.smul (hf.contDiffAt (hO.mem_nhds hx))
    · have hxU : x ∈ (closure U)ᶜ := fun h => hx (hUO h)
      have he : g =ᶠ[𝓝 x] (fun _ => (0:F)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxU] with y hy
        have hyU : y ∉ U := fun h => hy (subset_closure h)
        have hφy : φ y = 0 := by
          by_contra hne
          exact hyU (hφsupp ▸ (show y ∈ Function.support φ from hne))
        simp [g,hφy]
      exact contDiffAt_const.congr_of_eventuallyEq he
  refine ⟨g,W,hW,hKW,hg,?_⟩
  intro x hx
  have h := (hφone x).mp (subset_closure hx)
  simp [g,h]

theorem t2_2_local_smooth_length {n : ℕ} (γ : ℝ → V n)
    (a b : ℝ) (hab : a < b) (O : Set ℝ) (hO : IsOpen O)
    (hsub : Icc a b ⊆ O) (hγ : ContDiffOn ℝ ∞ γ O) :
    curveLength γ a b = ENNReal.ofReal (speedIntegral γ a b) := by
  obtain ⟨g,W,hW,hIW,hg,he⟩ :=
    smooth_cutoff_extension γ (Icc a b) O isCompact_Icc hO hsub hγ
  have hEq : EqOn γ g (Icc a b) := fun t ht => (he (hIW ht)).symm
  have hd : ∀ t ∈ Icc a b, deriv γ t = deriv g t := by
    intro t ht
    have h : γ =ᶠ[𝓝 t] g := by
      filter_upwards [hW.mem_nhds (hIW ht)] with s hs
      exact (he hs).symm
    exact h.deriv_eq
  have hI : speedIntegral γ a b = speedIntegral g a b := by
    unfold speedIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    change enorm (deriv γ t) = enorm (deriv g t)
    rw [hd t ht]
  rw [curveLength_congr γ g a b hEq,hI]
  exact t2_2_global_C1_length g a b hab (hg.differentiable (by simp))
    ((hg.of_le (m:=1) (by simp)).continuous_deriv_one)

-- The manuscript's local definition of a smooth curve gives a
-- smooth map on the union of its local extension neighborhoods.
theorem smoothCurve_open_neighborhood {n : ℕ} {I : Set ℝ} {γ : ℝ → V n}
    (h : SmoothCurve I γ) :
    ∃ O : Set ℝ, IsOpen O ∧ I ⊆ O ∧ ContDiffOn ℝ ∞ γ O := by
  let O : Set ℝ := ⋃ U : {U : Set ℝ // IsOpen U ∧ ContDiffOn ℝ ∞ γ U}, U.val
  have hO : IsOpen O := isOpen_iUnion (fun U => U.property.1)
  have hsub : I ⊆ O := by
    intro t ht
    obtain ⟨U,hU,htU,hs⟩ := h.2.2 t ht
    exact mem_iUnion.mpr ⟨⟨U,hU,hs⟩,htU⟩
  refine ⟨O,hO,hsub,?_⟩
  intro t ht
  obtain ⟨U,htU⟩ := mem_iUnion.mp ht
  exact (U.property.2.contDiffAt (U.property.1.mem_nhds htU)).contDiffWithinAt

theorem t2_2_actual_length {n : ℕ} (γ : ℝ → V n)
    (I : Set ℝ) (h : SmoothCurve I γ) (a b : ℝ)
    (hab : a < b) (ha : a ∈ I) (hb : b ∈ I) :
    curveLength γ a b = ENNReal.ofReal (speedIntegral γ a b) := by
  obtain ⟨O,hO,hsub,hγ⟩ := smoothCurve_open_neighborhood h
  exact t2_2_local_smooth_length γ a b hab O hO
    ((h.1.ordConnected.out ha hb).trans hsub) hγ


section SmoothFamilyLength
open MeasureTheory

def timeVelocity (F : ℝ × ℝ → V3) (e t : ℝ) : V3 :=
  fderiv ℝ F (e,t) (0,1)

def variationVelocity (F : ℝ × ℝ → V3) (e t : ℝ) : V3 :=
  fderiv ℝ F (e,t) (1,0)

def mixedVelocity (F : ℝ × ℝ → V3) (e t : ℝ) : V3 :=
  fderiv ℝ (fderiv ℝ F) (e,t) (1,0) (0,1)

theorem timeVelocity_eq_deriv (F : ℝ × ℝ → V3) (e t : ℝ)
    (hF : DifferentiableAt ℝ F (e,t)) :
    deriv (fun s => F (e,s)) t = timeVelocity F e t := by
  have h : HasDerivAt (fun s : ℝ => (e,s)) (0,1) t :=
    (hasDerivAt_const t e).prodMk (hasDerivAt_id t)
  exact (hF.hasFDerivAt.comp_hasDerivAt t h).deriv

theorem variationVelocity_eq_deriv (F : ℝ × ℝ → V3) (e t : ℝ)
    (hF : DifferentiableAt ℝ F (e,t)) :
    deriv (fun s => F (s,t)) e = variationVelocity F e t := by
  have h : HasDerivAt (fun s : ℝ => (s,t)) (1,0) e :=
    (hasDerivAt_id e).prodMk (hasDerivAt_const e t)
  exact (hF.hasFDerivAt.comp_hasDerivAt e h).deriv

theorem timeVelocity_smooth (F : ℝ × ℝ → V3) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (Function.uncurry (timeVelocity F)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact ((hF.contDiffAt.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)

theorem variationVelocity_smooth (F : ℝ × ℝ → V3) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (Function.uncurry (variationVelocity F)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact ((hF.contDiffAt.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)

theorem mixedVelocity_smooth (F : ℝ × ℝ → V3) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (Function.uncurry (mixedVelocity F)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have h := hF.contDiffAt (x:=p)
  exact (((h.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞)
    (by simp)).clm_apply contDiffAt_const).clm_apply contDiffAt_const

theorem timeVelocity_parameter_derivative (F : ℝ × ℝ → V3)
    (hF : ContDiff ℝ ∞ F) (e t : ℝ) :
    HasDerivAt (fun s => timeVelocity F s t) (mixedVelocity F e t) e := by
  have h : HasDerivAt (fun s : ℝ => (s,t)) (1,0) e :=
    (hasDerivAt_id e).prodMk (hasDerivAt_const e t)
  have hD : DifferentiableAt ℝ (fderiv ℝ F) (e,t) :=
    (hF.contDiffAt.fderiv_right (m:=1) (by simp)).differentiableAt (by simp)
  simpa only [timeVelocity,mixedVelocity,Function.comp_apply,map_zero,add_zero] using
    (hD.hasFDerivAt.comp_hasDerivAt e h).clm_apply (hasDerivAt_const e ((0,1):ℝ×ℝ))

theorem variationVelocity_time_derivative (F : ℝ × ℝ → V3)
    (hF : ContDiff ℝ ∞ F) (e t : ℝ) :
    HasDerivAt (variationVelocity F e) (mixedVelocity F e t) t := by
  have h : HasDerivAt (fun s : ℝ => (e,s)) (0,1) t :=
    (hasDerivAt_const t e).prodMk (hasDerivAt_id t)
  have hD : DifferentiableAt ℝ (fderiv ℝ F) (e,t) :=
    (hF.contDiffAt.fderiv_right (m:=1) (by simp)).differentiableAt (by simp)
  have hs : ContDiffAt ℝ 2 F (e,t) := hF.contDiffAt.of_le (by simp)
  have he : fderiv ℝ (fderiv ℝ F) (e,t) (0,1) (1,0) =
      fderiv ℝ (fderiv ℝ F) (e,t) (1,0) (0,1) :=
    (hs.isSymmSndFDerivAt (by
      rw [minSmoothness,if_pos (show IsRCLikeNormedField ℝ from inferInstance)])).eq _ _
  have hh := (hD.hasFDerivAt.comp_hasDerivAt t h).clm_apply
    (hasDerivAt_const t ((1,0):ℝ×ℝ))
  have hh' : HasDerivAt (variationVelocity F e)
      (fderiv ℝ (fderiv ℝ F) (e,t) (0,1) (1,0)) t := by
    change HasDerivAt (fun y : ℝ => fderiv ℝ F (e,y) (1,0))
      (fderiv ℝ (fderiv ℝ F) (e,t) (0,1) (1,0)) t
    simpa only [Function.comp_apply,map_zero,add_zero] using hh
  rw [he] at hh'
  exact hh'

def realCurveLength {n : ℕ} (γ : ℝ → V n) (a b : ℝ) : ℝ :=
  (curveLength γ a b).toReal

theorem realCurveLength_eq_speedIntegral {n : ℕ} (γ : ℝ → V n)
    (a b : ℝ) (hab : a < b) (hγ : ContDiff ℝ ∞ γ) :
    realCurveLength γ a b = speedIntegral γ a b := by
  unfold realCurveLength
  rw [t2_2_global_C1_length γ a b hab (hγ.differentiable (by simp))
    ((hγ.of_le (m:=1) (by simp)).continuous_deriv_one)]
  have hn : 0 ≤ speedIntegral γ a b := by
    unfold speedIntegral
    apply intervalIntegral.integral_nonneg hab.le
    intro t ht
    exact Real.sqrt_nonneg _
  exact ENNReal.toReal_ofReal hn

-- Analytic first variation for a globally smooth family of curves.
-- The family need not be globally surface-valued; only its compact
-- parameter rectangle is relevant.
set_option maxHeartbeats 24000000 in
theorem smoothFamily_firstVariation (F : ℝ × ℝ → V3)
    (a b : ℝ) (hab : a < b) (hF : ContDiff ℝ ∞ F)
    (hunit : ∀ t ∈ Icc a b, sqnorm (deriv (fun s => F (0,s)) t) = 1)
    (ha : ∀ᶠ e : ℝ in 𝓝 0, F (e,a) = F (0,a))
    (hb : ∀ᶠ e : ℝ in 𝓝 0, F (e,b) = F (0,b)) :
    HasDerivAt (fun e => realCurveLength (fun t => F (e,t)) a b)
      (-∫ t in a..b, dot (deriv (deriv (fun s => F (0,s))) t)
        (variationVelocity F 0 t)) 0 := by
  let v := timeVelocity F
  let w := mixedVelocity F
  let T := deriv (fun s => F (0,s))
  let V := variationVelocity F 0
  have hv := timeVelocity_smooth F hF
  have hw := mixedVelocity_smooth F hF
  have hp : ContDiff ℝ ∞ (fun t : ℝ => ((0:ℝ),t)) := by fun_prop
  have hVs : ContDiff ℝ ∞ V := by
    change ContDiff ℝ ∞ (Function.uncurry (variationVelocity F) ∘
      (fun t : ℝ => ((0:ℝ),t)))
    exact (variationVelocity_smooth F hF).comp hp
  have hzero (t : ℝ) : v 0 t = T t :=
    (timeVelocity_eq_deriv F 0 t (hF.differentiable (by simp) _)).symm
  have hTsSmooth : ContDiff ℝ ∞ (v 0) := by
    change ContDiff ℝ ∞ (Function.uncurry (timeVelocity F) ∘
      (fun t : ℝ => ((0:ℝ),t)))
    exact (timeVelocity_smooth F hF).comp hp
  have hTeq : v 0 = T := funext hzero
  have hTs : ContDiff ℝ 1 T := by
    rw [← hTeq]
    exact hTsSmooth.of_le (by simp)
  have hvar (t : ℝ) : w 0 t = deriv V t :=
    (variationVelocity_time_derivative F hF 0 t).deriv.symm
  have hend (t : ℝ) (h : ∀ᶠ e : ℝ in 𝓝 0, F (e,t) = F (0,t)) : V t = 0 := by
    change variationVelocity F 0 t = 0
    rw [← variationVelocity_eq_deriv F 0 t (hF.differentiable (by simp) _)]
    have he : (fun e : ℝ => F (e,t)) =ᶠ[𝓝 (0:ℝ)] (fun _ : ℝ => F (0,t)) := h
    exact he.deriv_eq.trans (deriv_const _ _)
  have h := length_firstVariation_velocity v w T V a b hab.le hv.continuous hw.continuous
    (timeVelocity_parameter_derivative F hF) hTs (hVs.of_le (by simp))
    (fun t _ => hzero t) (fun t _ => hvar t) hunit (hend a ha) (hend b hb)
  have heq : velocityLengthVariation v a b =
      (fun e => realCurveLength (fun t => F (e,t)) a b) := by
    funext e
    have hp' : ContDiff ℝ ∞ (fun t : ℝ => (e,t)) := by fun_prop
    have hs : ContDiff ℝ ∞ (fun t => F (e,t)) := hF.comp hp'
    rw [realCurveLength_eq_speedIntegral _ a b hab hs]
    unfold velocityLengthVariation speedIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    change enorm (timeVelocity F e t) = enorm (deriv (fun s => F (e,s)) t)
    rw [timeVelocity_eq_deriv F e t (hF.differentiable (by simp) _)]
  rw [heq] at h
  exact h

end SmoothFamilyLength


-- Transport the global smooth-family formula to an arbitrary
-- neighborhood of the central compact slice. The actual lengths
-- agree for all sufficiently small parameters, not just at zero.
open MeasureTheory in
set_option maxHeartbeats 12000000 in
theorem smoothFamily_firstVariation_local (F : ℝ × ℝ → V3)
    (a b : ℝ) (hab : a < b) (O : Set (ℝ × ℝ)) (hO : IsOpen O)
    (hsub : ({0}:Set ℝ) ×ˢ Icc a b ⊆ O)
    (hF : ContDiffOn ℝ ∞ F O)
    (hunit : ∀ t ∈ Icc a b, sqnorm (deriv (fun s => F (0,s)) t) = 1)
    (ha : ∀ᶠ e : ℝ in 𝓝 0, F (e,a) = F (0,a))
    (hb : ∀ᶠ e : ℝ in 𝓝 0, F (e,b) = F (0,b)) :
    HasDerivAt (fun e => realCurveLength (fun t => F (e,t)) a b)
      (-∫ t in a..b, dot (deriv (deriv (fun s => F (0,s))) t)
        (variationVelocity F 0 t)) 0 := by
  obtain ⟨G,W,hW,hKW,hG,he⟩ :=
    smooth_cutoff_extension F (({0}:Set ℝ) ×ˢ Icc a b) O
      (isCompact_singleton.prod isCompact_Icc) hO hsub hF
  obtain ⟨U,B,hU,hB,h0,hD,hUB⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW hKW
  have h0U : (0:ℝ) ∈ U := h0 (by simp)
  have hslice : ∀ e ∈ U, EqOn (fun t => G (e,t)) (fun t => F (e,t)) (Icc a b) := by
    intro e heU t ht
    exact he (hUB ⟨heU,hD ht⟩)
  have htime (t : ℝ) (ht : t ∈ B) :
      (fun s => G (0,s)) =ᶠ[𝓝 t] (fun s => F (0,s)) := by
    filter_upwards [hB.mem_nhds ht] with s hs
    exact he (hUB ⟨h0U,hs⟩)
  have hvel (t : ℝ) (ht : t ∈ B) :
      deriv (fun s => G (0,s)) t = deriv (fun s => F (0,s)) t :=
    (htime t ht).deriv_eq
  have hacc (t : ℝ) (ht : t ∈ B) :
      deriv (deriv (fun s => G (0,s))) t =
        deriv (deriv (fun s => F (0,s))) t := by
    have hh : deriv (fun s => G (0,s)) =ᶠ[𝓝 t] deriv (fun s => F (0,s)) := by
      filter_upwards [hB.mem_nhds ht] with s hs
      exact hvel s hs
    exact hh.deriv_eq
  have hfder (t : ℝ) (ht : t ∈ Icc a b) :
      variationVelocity G 0 t = variationVelocity F 0 t := by
    have hp : ((0:ℝ),t) ∈ W := hKW ⟨by simp,ht⟩
    have hh : G =ᶠ[𝓝 ((0:ℝ),t)] F := by
      filter_upwards [hW.mem_nhds hp] with p hp
      exact he hp
    unfold variationVelocity
    rw [hh.fderiv_eq]
  have ha' : ∀ᶠ e : ℝ in 𝓝 0, G (e,a) = G (0,a) := by
    filter_upwards [ha,hU.mem_nhds h0U] with e hae heU
    exact (hslice e heU (left_mem_Icc.mpr hab.le)).trans
      (hae.trans (hslice 0 h0U (left_mem_Icc.mpr hab.le)).symm)
  have hb' : ∀ᶠ e : ℝ in 𝓝 0, G (e,b) = G (0,b) := by
    filter_upwards [hb,hU.mem_nhds h0U] with e hbe heU
    exact (hslice e heU (right_mem_Icc.mpr hab.le)).trans
      (hbe.trans (hslice 0 h0U (right_mem_Icc.mpr hab.le)).symm)
  have hu : ∀ t ∈ Icc a b, sqnorm (deriv (fun s => G (0,s)) t) = 1 := by
    intro t ht
    rw [hvel t (hD ht)]
    exact hunit t ht
  have h := smoothFamily_firstVariation G a b hab hG hu ha' hb'
  have hI : (∫ t in a..b, dot (deriv (deriv (fun s => G (0,s))) t) (variationVelocity G 0 t)) =
      ∫ t in a..b, dot (deriv (deriv (fun s => F (0,s))) t) (variationVelocity F 0 t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    change dot (deriv (deriv (fun s => G (0,s))) t) (variationVelocity G 0 t) =
      dot (deriv (deriv (fun s => F (0,s))) t) (variationVelocity F 0 t)
    rw [hacc t (hD ht),hfder t ht]
  rw [hI] at h
  have hL : (fun e => realCurveLength (fun t => F (e,t)) a b) =ᶠ[𝓝 (0:ℝ)]
      (fun e => realCurveLength (fun t => G (e,t)) a b) := by
    filter_upwards [hU.mem_nhds h0U] with e heU
    unfold realCurveLength
    rw [curveLength_congr _ _ a b (hslice e heU).symm]
  exact h.congr_of_eventuallyEq hL


-- Actual geometric admissibility on a compact interval. Smoothness
-- is required only on an open neighborhood of the central slice.
structure SurfaceVariation (S : Set V3) (γ : ℝ → V3)
    (a b : ℝ) where
  F : ℝ × ℝ → V3
  O : Set (ℝ × ℝ)
  openO : IsOpen O
  central : ({0}:Set ℝ) ×ˢ Icc a b ⊆ O
  smooth : ContDiffOn ℝ ∞ F O
  initial : ∀ t, F (0,t) = γ t
  radius : ℝ
  radius_pos : 0 < radius
  stays : ∀ e ∈ Ioo (-radius) radius, ∀ t ∈ Icc a b, F (e,t) ∈ S
  fixed_left : ∀ᶠ e : ℝ in 𝓝 0, F (e,a) = F (0,a)
  fixed_right : ∀ᶠ e : ℝ in 𝓝 0, F (e,b) = F (0,b)

theorem surfaceVariation_tangent {S : Set V3} {γ : ℝ → V3} {a b : ℝ}
    (V : SurfaceVariation S γ a b) (t : ℝ) (ht : t ∈ Icc a b) :
    variationVelocity V.F 0 t ∈ tangentVelocities S (γ t) := by
  let l : ℝ → ℝ×ℝ := fun e => (e,t)
  have hl : ContDiff ℝ ∞ l := by dsimp [l]; fun_prop
  have hO : IsOpen (l ⁻¹' V.O) := V.openO.preimage hl.continuous
  have h0 : (0:ℝ) ∈ l ⁻¹' V.O := by
    change ((0:ℝ),t) ∈ V.O
    exact V.central ⟨by simp,ht⟩
  have h0r : (0:ℝ) ∈ Ioo (-V.radius) V.radius := ⟨by linarith [V.radius_pos],V.radius_pos⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    ((hO.inter isOpen_Ioo).mem_nhds (show (0:ℝ) ∈ (l ⁻¹' V.O) ∩ Ioo (-V.radius) V.radius from ⟨h0,h0r⟩))
  have hmem : Ioo (-δ) δ ⊆ (l ⁻¹' V.O) ∩ Ioo (-V.radius) V.radius := by
    intro e he
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact he
  refine ⟨V.F ∘ l,δ,hδ,V.initial t,?_,?_,?_⟩
  · have hF := (V.smooth.contDiffAt (V.openO.mem_nhds h0)).differentiableAt (by simp)
    exact variationVelocity_eq_deriv V.F 0 t hF
  · exact V.smooth.comp hl.contDiffOn (fun e he => (hmem he).1)
  · intro e he
    exact V.stays e (hmem he).2 t ht

-- Forward implication of the fixed-endpoint stationarity theorem
-- for the polygonal length, with arbitrary smooth surface variations.
open MeasureTheory in
theorem t15_4_actual_geodesic_stationary {S : Set V3} {γ : ℝ → V3}
    {a b : ℝ} (hab : a < b) (hg : IsGeodesic S (Icc a b) γ)
    (hunit : ∀ t ∈ Icc a b, sqnorm (deriv γ t) = 1)
    (V : SurfaceVariation S γ a b) :
    HasDerivAt (fun e => realCurveLength (fun t => V.F (e,t)) a b) 0 0 := by
  have he : (fun t => V.F (0,t)) = γ := funext V.initial
  have h := smoothFamily_firstVariation_local V.F a b hab V.O V.openO V.central
    V.smooth (by rw [he]; exact hunit) V.fixed_left V.fixed_right
  rw [he] at h
  have hI : (∫ t in a..b, dot (deriv (deriv γ) t) (variationVelocity V.F 0 t)) = 0 := by
    calc
      _ = ∫ t in a..b, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hab.le] at ht
        exact hg.2.2 t ht _ (surfaceVariation_tangent V t ht)
      _ = 0 := by simp
  rw [hI,neg_zero] at h
  exact h

-- Actual coordinate test variations, smooth on the full open
-- preimage of the chart domain (not just on the closed rectangle).
theorem chartVariation_surfaceVariation {S : Set V3}
    (C : SurfaceChart S) (c v : ℝ → V2) (a b : ℝ) (hab : a ≤ b)
    (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v)
    (hmap : MapsTo c (Icc a b) C.U) (ha : v a = 0) (hb : v b = 0) :
    ∃ V : SurfaceVariation S (C.X ∘ c) a b,
      V.F = Function.uncurry (chartVariation C c v) ∧
      ∀ t ∈ Icc a b, variationVelocity V.F 0 t = fderiv ℝ C.X (c t) (v t) := by
  let F : ℝ × ℝ → V2 := fun p => c p.2 + p.1 • v p.2
  have hF : ContDiff ℝ ∞ F := by dsimp [F]; fun_prop
  let O := F ⁻¹' C.U
  have hO : IsOpen O := C.openU.preimage hF.continuous
  have hsub : ({0}:Set ℝ) ×ˢ Icc a b ⊆ O := by
    rintro ⟨e,t⟩ ⟨he,ht⟩
    have hzero : e=0 := he
    subst e
    change c t+(0:ℝ) • v t ∈ C.U
    simpa using hmap ht
  obtain ⟨δ,hδ,hs,hm,hi,hend,hder⟩ := chartVariation_admissible C c v a b hab hc hv hmap ha hb
  let V : SurfaceVariation S (C.X ∘ c) a b :=
    { F := C.X ∘ F
      O := O
      openO := hO
      central := hsub
      smooth := C.smooth.comp hF.contDiffOn (fun _ h => h)
      initial := hi
      radius := δ
      radius_pos := hδ
      stays := hm
      fixed_left := Filter.Eventually.of_forall (fun e => (hend e).1.trans (hi a).symm)
      fixed_right := Filter.Eventually.of_forall (fun e => (hend e).2.trans (hi b).symm) }
  refine ⟨V,rfl,?_⟩
  intro t ht
  have h0 : ((0:ℝ),t) ∈ O := hsub ⟨by simp,ht⟩
  have hFd := (V.smooth.contDiffAt (hO.mem_nhds h0)).differentiableAt (by simp)
  rw [← variationVelocity_eq_deriv V.F 0 t hFd]
  exact (hder t ht).deriv

-- Converse on a single chart, with no assumption that all tangent
-- variation fields can be realized. Their realization is proved above.
open MeasureTheory in
set_option maxHeartbeats 12000000 in
theorem t15_4_actual_chart_stationary_implies_geodesic {S : Set V3}
    (C : SurfaceChart S) (c : ℝ → V2) (a b : ℝ) (hab : a < b)
    (hc : ContDiff ℝ ∞ c) (hmap : MapsTo c (Icc a b) C.U)
    (hunit : ∀ t ∈ Icc a b, sqnorm (deriv (C.X ∘ c) t) = 1)
    (hstat : ∀ V : SurfaceVariation S (C.X ∘ c) a b,
      HasDerivAt (fun e => realCurveLength (fun t => V.F (e,t)) a b) 0 0) :
    ∀ t ∈ Ioo a b, ∀ w ∈ tangentVelocities S (C.X (c t)),
      dot (deriv (deriv (C.X ∘ c)) t) w = 0 := by
  have hγ (t : ℝ) (ht : t ∈ Icc a b) : ContDiffAt ℝ ∞ (C.X ∘ c) t :=
    (C.smooth.contDiffAt (C.openU.mem_nhds (hmap ht))).comp t hc.contDiffAt
  have hA : ContinuousOn (deriv (deriv (C.X ∘ c))) (Icc a b) := by
    intro t ht
    exact (((hγ t ht).derivWithin (m:=∞) (by simp)).derivWithin (m:=0) (by simp)).continuousAt.continuousWithinAt
  apply chartStationarity_detects_tangent C c (deriv (deriv (C.X ∘ c))) a b hab
    hc.continuous.continuousOn hA hmap
  intro v hv hs
  have hz (t : ℝ) (ht : t ∉ Ioo a b) : v t = 0 := by
    by_contra hn
    exact ht (hs (subset_closure (show t ∈ Function.support v from hn)))
  obtain ⟨V,hV,hfield⟩ := chartVariation_surfaceVariation C c v a b hab.le hc hv hmap
    (hz a (by simp)) (hz b (by simp))
  have h := smoothFamily_firstVariation_local V.F a b hab V.O V.openO V.central
    V.smooth (by rw [funext V.initial]; exact hunit) V.fixed_left V.fixed_right
  rw [funext V.initial] at h
  have hI : (∫ t in a..b, dot (deriv (deriv (C.X ∘ c)) t) (variationVelocity V.F 0 t)) =
      ∫ t in a..b, dot (deriv (deriv (C.X ∘ c)) t) (fderiv ℝ C.X (c t) (v t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    change dot (deriv (deriv (C.X ∘ c)) t) (variationVelocity V.F 0 t) = _
    rw [hfield t ht]
  rw [hI] at h
  have hh := h.unique (hstat V)
  exact neg_eq_zero.mp hh


-- CUR-P-15.9: actual polygonal-length minimum implies stationarity
-- for each admissible variation, with the variation derivative proved
-- by the smooth-family formula, not assumed.
open MeasureTheory in
theorem p15_9_actual_minimum_stationary {S : Set V3} {γ : ℝ → V3}
    {a b : ℝ} (hab : a < b)
    (hunit : ∀ t ∈ Icc a b, sqnorm (deriv γ t) = 1)
    (V : SurfaceVariation S γ a b)
    (hmin : IsLocalMin (fun e => realCurveLength (fun t => V.F (e,t)) a b) 0) :
    HasDerivAt (fun e => realCurveLength (fun t => V.F (e,t)) a b) 0 0 := by
  have he : (fun t => V.F (0,t)) = γ := funext V.initial
  have h := smoothFamily_firstVariation_local V.F a b hab V.O V.openO V.central
    V.smooth (by rw [he]; exact hunit) V.fixed_left V.fixed_right
  have hz := p15_9_stationary_scalar _ _ _ hmin h
  rw [hz] at h
  exact h

-- Local minimum yields the actual geometric orthogonality condition
-- on a chart, rather than only a scalar derivative equation.
-- Global localization of the converse to T-15.4 is a separate obligation.
theorem p15_9_actual_chart_minimum {S : Set V3}
    (C : SurfaceChart S) (c : ℝ → V2) (a b : ℝ) (hab : a < b)
    (hc : ContDiff ℝ ∞ c) (hmap : MapsTo c (Icc a b) C.U)
    (hunit : ∀ t ∈ Icc a b, sqnorm (deriv (C.X ∘ c) t) = 1)
    (hmin : ∀ V : SurfaceVariation S (C.X ∘ c) a b,
      IsLocalMin (fun e => realCurveLength (fun t => V.F (e,t)) a b) 0) :
    ∀ t ∈ Ioo a b, ∀ w ∈ tangentVelocities S (C.X (c t)),
      dot (deriv (deriv (C.X ∘ c)) t) w = 0 := by
  apply t15_4_actual_chart_stationary_implies_geodesic C c a b hab hc hmap hunit
  intro V
  exact p15_9_actual_minimum_stationary hab hunit V (hmin V)


/-! Graph-area first variation: actual integration by parts on a rectangle.
The boundary contribution is zero because the variation has support
inside the rectangle. -/
section GraphVariation
open MeasureTheory

def graphFlux (h : V2 → ℝ) (q : V2) (i : Fin 2) : ℝ :=
  gradientComponents h q i / graphAreaDensity h q

def graphFluxDivergence (h : V2 → ℝ) (q : V2) : ℝ :=
  ∑ i : Fin 2, coordinateDerivative (fun x => graphFlux h x i) i q

theorem graphAreaDensity_pos (h : V2 → ℝ) (q : V2) :
    0 < graphAreaDensity h q := by
  unfold graphAreaDensity
  apply Real.sqrt_pos.2
  linarith [sqnorm_nonneg (gradientComponents h q)]

theorem graphAreaDensity_smooth (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (graphAreaDensity h) := by
  have hg := gradientComponents_smooth h hh
  unfold graphAreaDensity
  apply ContDiff.sqrt
  · unfold sqnorm dot
    fun_prop
  · intro q
    linarith [sqnorm_nonneg (gradientComponents h q)]

theorem graphFlux_smooth (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h) (i : Fin 2) :
    ContDiff ℝ ∞ (fun q => graphFlux h q i) := by
  unfold graphFlux
  exact (contDiff_pi.mp (gradientComponents_smooth h hh) i).div
    (graphAreaDensity_smooth h hh) (fun q => (graphAreaDensity_pos h q).ne')

theorem coordinateDerivative_continuous {f : V2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin 2) : Continuous (coordinateDerivative f i) :=
  ((hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous

theorem graphFluxDivergence_continuous (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h) :
    Continuous (graphFluxDivergence h) := by
  unfold graphFluxDivergence
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  exact (coordinateDerivative_continuous (graphFlux_smooth h hh 0) 0).add
    (coordinateDerivative_continuous (graphFlux_smooth h hh 1) 1)

theorem variation_zero_outside_interior (φ : V2 → ℝ) (D : Set V2)
    (hs : tsupport φ ⊆ interior D) {x : V2} (hx : x ∉ interior D) :
    φ x = 0 := by
  by_contra hn
  exact hx (hs (subset_closure (show x ∈ Function.support φ from hn)))

theorem rectangle_face_not_interior (a b : V2) (i : Fin 2) (x : Fin 1 → ℝ)
    (r : ℝ) (hr : r = a i ∨ r = b i) :
    Fin.insertNth i r x ∉ interior (Icc a b) := by
  intro hx
  rw [← pi_univ_Icc,interior_pi_set (@finite_univ (Fin 2) _)] at hx
  have hi := (mem_pi.mp hx) i (mem_univ i)
  rw [interior_Icc,Fin.insertNth_apply_same] at hi
  rcases hr with hr | hr
  · exact (lt_irrefl _) (hr ▸ hi.1)
  · exact (lt_irrefl _) (hr ▸ hi.2)

theorem graphFlux_product_rule (h φ : V2 → ℝ) (hh : ContDiff ℝ ∞ h)
    (hφ : ContDiff ℝ ∞ φ) (i : Fin 2) (q : V2) :
    coordinateDerivative (fun x => φ x * graphFlux h x i) i q =
      coordinateDerivative φ i q * graphFlux h q i +
        φ q * coordinateDerivative (fun x => graphFlux h x i) i q := by
  have hf := graphFlux_smooth h hh i
  have h1 := hasDerivAt_direction φ i q (hφ.differentiable (by simp) q)
  have h2 := hasDerivAt_direction (fun x => graphFlux h x i) i q (hf.differentiable (by simp) q)
  have h3 := hasDerivAt_direction (fun x => φ x * graphFlux h x i) i q
    ((hφ.mul hf).differentiable (by simp) q)
  have he := h3.unique (h1.mul h2)
  simpa using he

theorem graphFlux_product_divergence (h φ : V2 → ℝ) (hh : ContDiff ℝ ∞ h)
    (hφ : ContDiff ℝ ∞ φ) (q : V2) :
    (∑ i : Fin 2, coordinateDerivative (fun x => φ x * graphFlux h x i) i q) =
      dot (gradientComponents h q) (gradientComponents φ q) / graphAreaDensity h q +
        graphFluxDivergence h q * φ q := by
  calc
    _ = ∑ i : Fin 2, (coordinateDerivative φ i q * graphFlux h q i +
        φ q * coordinateDerivative (fun x => graphFlux h x i) i q) := by
      apply Finset.sum_congr rfl
      intro i _
      exact graphFlux_product_rule h φ hh hφ i q
    _ = _ := by
      simp [graphFluxDivergence,graphFlux,dot,gradientComponents,Fin.sum_univ_succ]
      ring

theorem graphFlux_integrationByParts (h φ : V2 → ℝ) (a b : V2)
    (hab : a ≤ b) (hh : ContDiff ℝ ∞ h) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ interior (Icc a b)) :
    (∫ q in Icc a b, dot (gradientComponents h q) (gradientComponents φ q) /
      graphAreaDensity h q) =
    -∫ q in Icc a b, graphFluxDivergence h q * φ q := by
  let f : Fin 2 → V2 → ℝ := fun i q => φ q * graphFlux h q i
  have hf (i : Fin 2) : ContDiff ℝ ∞ (f i) := hφ.mul (graphFlux_smooth h hh i)
  have hd : Continuous (fun q => ∑ i : Fin 2, fderiv ℝ (f i) q (Pi.single i 1)) := by
    simp_rw [← coordinateBasis_single]
    change Continuous (fun q => ∑ i : Fin 2, coordinateDerivative (f i) i q)
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    exact (coordinateDerivative_continuous (hf 0) 0).add
      (coordinateDerivative_continuous (hf 1) 1)
  have hi : IntegrableOn (fun q => ∑ i : Fin 2, fderiv ℝ (f i) q (Pi.single i 1)) (Icc a b) :=
    hd.continuousOn.integrableOn_compact isCompact_Icc
  have H := integral_divergence_of_hasFDerivAt_off_countable' a b hab f
    (fun i q => fderiv ℝ (f i) q) ∅ Set.countable_empty
    (fun i => (hf i).continuous.continuousOn)
    (fun q _ i => ((hf i).differentiable (by simp) q).hasFDerivAt) hi
  have hfront (i : Fin 2) : (fun x : Fin 1 → ℝ => f i (Fin.insertNth i (b i) x)) = 0 := by
    funext x
    change φ (Fin.insertNth i (b i) x) * graphFlux h (Fin.insertNth i (b i) x) i = 0
    rw [variation_zero_outside_interior φ _ hs (rectangle_face_not_interior a b i x _ (Or.inr rfl)),zero_mul]
  have hback (i : Fin 2) : (fun x : Fin 1 → ℝ => f i (Fin.insertNth i (a i) x)) = 0 := by
    funext x
    change φ (Fin.insertNth i (a i) x) * graphFlux h (Fin.insertNth i (a i) x) i = 0
    rw [variation_zero_outside_interior φ _ hs (rectangle_face_not_interior a b i x _ (Or.inl rfl)),zero_mul]
  have hface (i : Fin 2) :
      (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (Fin.insertNth i (b i) x)) -
      (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (Fin.insertNth i (a i) x)) = 0 := by
    rw [hfront i,hback i]
    simp
  have hboundary : (∑ i : Fin 2,
      ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (Fin.insertNth i (b i) x)) -
       (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (Fin.insertNth i (a i) x)))) = 0 := by
    exact Finset.sum_eq_zero (fun i _ => hface i)
  rw [hboundary] at H
  have hdiv : (fun q => ∑ i : Fin 2, fderiv ℝ (f i) q (Pi.single i 1)) =
    fun q => dot (gradientComponents h q) (gradientComponents φ q) / graphAreaDensity h q +
      graphFluxDivergence h q * φ q := by
    funext q
    simp_rw [← coordinateBasis_single]
    exact graphFlux_product_divergence h φ hh hφ q
  rw [hdiv] at H
  have h1 : Continuous (fun q => dot (gradientComponents h q) (gradientComponents φ q) /
      graphAreaDensity h q) := by
    apply Continuous.div
    · exact dot_continuous.comp ((gradientComponents_smooth h hh).continuous.prodMk
        (gradientComponents_smooth φ hφ).continuous)
    · exact (graphAreaDensity_smooth h hh).continuous
    · exact fun q => (graphAreaDensity_pos h q).ne'
  have h2 : Continuous (fun q => graphFluxDivergence h q * φ q) :=
    (graphFluxDivergence_continuous h hh).mul hφ.continuous
  have hi1 : IntegrableOn (fun q => dot (gradientComponents h q) (gradientComponents φ q) /
      graphAreaDensity h q) (Icc a b) := h1.continuousOn.integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun q => graphFluxDivergence h q * φ q) (Icc a b) :=
    h2.continuousOn.integrableOn_compact isCompact_Icc
  have hadd := integral_add hi1 hi2
  change (∫ q in Icc a b, dot (gradientComponents h q) (gradientComponents φ q) /
      graphAreaDensity h q + graphFluxDivergence h q * φ q) =
      (∫ q in Icc a b, dot (gradientComponents h q) (gradientComponents φ q) / graphAreaDensity h q) +
      (∫ q in Icc a b, graphFluxDivergence h q * φ q) at hadd
  linarith

-- This is the analytic half of CUR-T-12.12, with the divergence
-- obtained from the actual graph gradient. The curvature identification
-- with the trace of the shape operator is a separate proof obligation.
theorem graphArea_firstVariation_divergence (h φ : V2 → ℝ) (a b : V2)
    (hab : a ≤ b) (hh : ContDiff ℝ ∞ h) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ interior (Icc a b)) :
    HasDerivAt (graphAreaVariation h φ (Icc a b))
      (-∫ q in Icc a b, graphFluxDivergence h q * φ q) 0 := by
  have H := graphArea_firstVariation_gradient h φ (Icc a b) isCompact_Icc hh hφ
  rw [graphFlux_integrationByParts h φ a b hab hh hφ hs] at H
  exact H

theorem graphArea_stationary_iff_divergence_zero (h : V2 → ℝ) (a b : V2)
    (hab : a ≤ b) (hh : ContDiff ℝ ∞ h) :
    (∀ φ : V2 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ interior (Icc a b) →
      HasDerivAt (graphAreaVariation h φ (Icc a b)) 0 0) ↔
      ∀ q ∈ interior (Icc a b), graphFluxDivergence h q = 0 := by
  constructor
  · intro hs
    apply fundamental_variation_lemma (Icc a b) isCompact_Icc (graphFluxDivergence h)
      (graphFluxDivergence_continuous h hh).continuousOn
    intro φ hφ hsupport
    have he := (graphArea_firstVariation_divergence h φ a b hab hh hφ hsupport).unique
      (hs φ hφ hsupport)
    exact neg_eq_zero.mp he
  · intro hz φ hφ hsupport
    have he : (fun q => graphFluxDivergence h q * φ q) = 0 := by
      funext q
      by_cases hq : q ∈ interior (Icc a b)
      · simp [hz q hq]
      · simp [variation_zero_outside_interior φ _ hsupport hq]
    have H := graphArea_firstVariation_divergence h φ a b hab hh hφ hsupport
    rw [he] at H
    simpa using H


-- Calculate the divergence by differentiating the actual coordinate
-- derivatives of h. The graph's mean-curvature expression is written
-- independently using the first and second fundamental form entries.
def graphHessian (h : V2 → ℝ) (q : V2) (i j : Fin 2) : ℝ :=
  coordinateDerivative (coordinateDerivative h j) i q

def graphMeanCurvature (h : V2 → ℝ) (q : V2) : ℝ :=
  meanCurvature (shapeEntries
    (1+(gradientComponents h q 0)^2)
    (gradientComponents h q 0 * gradientComponents h q 1)
    (1+(gradientComponents h q 1)^2)
    (graphHessian h q 0 0 / graphAreaDensity h q)
    (graphHessian h q 0 1 / graphAreaDensity h q)
    (graphHessian h q 1 1 / graphAreaDensity h q))

theorem graphHessian_symm (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h)
    (q : V2) (i j : Fin 2) :
    graphHessian h q i j = graphHessian h q j i :=
  mixed_partial_derivative h i j q (hh.contDiffAt.of_le (by simp))

theorem graphFlux_derivative (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h)
    (q : V2) (i : Fin 2) :
    coordinateDerivative (fun x => graphFlux h x i) i q =
      graphHessian h q i i / graphAreaDensity h q -
      gradientComponents h q i *
        (∑ j : Fin 2, graphHessian h q i j * gradientComponents h q j) /
        graphAreaDensity h q ^ 3 := by
  let g := gradientComponents h
  let w := graphAreaDensity h
  let d : V2 := fun j => graphHessian h q i j
  have hg := gradientComponents_smooth h hh
  have hgd : HasDerivAt (fun t : ℝ => g (q+t • coordinateBasis i)) d 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    have hj := contDiff_pi.mp hg j
    exact hasDerivAt_direction (fun x => g x j) i q (hj.differentiable (by simp) q)
  have hn : 1+sqnorm (g q) ≠ 0 := by linarith [sqnorm_nonneg (g q)]
  have hw0 : w q ≠ 0 := (graphAreaDensity_pos h q).ne'
  have hwd : HasDerivAt (fun t : ℝ => w (q+t • coordinateBasis i))
      (dot d (g q) / w q) 0 := by
    have hs := ((hasDerivAt_sqnorm hgd).const_add 1).sqrt (by simpa using hn)
    apply hs.congr_deriv
    simp only [zero_smul,add_zero]
    change (2 * dot d (g q)) / (2 * w q) = dot d (g q) / w q
    field_simp [hw0]
  have hdiv := (hasDerivAt_pi.mp hgd i).div hwd (by simpa using hw0)
  have hcoord := hasDerivAt_direction (fun x => graphFlux h x i) i q
    ((graphFlux_smooth h hh i).differentiable (by simp) q)
  calc
    _ = (d i * w q - g q i * (dot d (g q) / w q)) / w q ^ 2 := by
      have he := hcoord.unique hdiv
      simpa [graphFlux,g,w,zero_smul,add_zero] using he
    _ = _ := by
      change (d i * w q - g q i * (dot d (g q) / w q)) / w q ^ 2 =
        d i / w q - g q i * dot d (g q) / w q ^ 3
      field_simp [hw0] <;> ring

theorem graphMeanCurvature_formula (h : V2 → ℝ) (q : V2) :
    2 * graphMeanCurvature h q =
      ((1+(gradientComponents h q 1)^2)*graphHessian h q 0 0 -
        2*gradientComponents h q 0*gradientComponents h q 1*graphHessian h q 0 1 +
        (1+(gradientComponents h q 0)^2)*graphHessian h q 1 1) /
      graphAreaDensity h q ^ 3 := by
  let u := gradientComponents h q 0
  let v := gradientComponents h q 1
  let w := graphAreaDensity h q
  have hw : 0 < w := graphAreaDensity_pos h q
  have hsq : w^2 = 1+u^2+v^2 := by
    unfold w graphAreaDensity
    rw [Real.sq_sqrt (by linarith [sqnorm_nonneg (gradientComponents h q)])]
    simp [sqnorm,dot,Fin.sum_univ_succ,u,v]
    <;> ring
  have hd : (1+u^2)*(1+v^2)-(u*v)^2 ≠ 0 := by
    have he : (1+u^2)*(1+v^2)-(u*v)^2 = w^2 := by rw [hsq]; ring
    rw [he]
    exact pow_ne_zero _ hw.ne'
  unfold graphMeanCurvature
  change 2 * meanCurvature (shapeEntries (1+u^2) (u*v) (1+v^2)
    (graphHessian h q 0 0/w) (graphHessian h q 0 1/w) (graphHessian h q 1 1/w)) = _
  rw [p12_10_mean _ _ _ _ _ _ hd]
  have he : (1+u^2)*(1+v^2)-(u*v)^2 = w^2 := by rw [hsq]; ring
  rw [he]
  change 2 * (((1+v^2)*(graphHessian h q 0 0/w) -
    2*(u*v)*(graphHessian h q 0 1/w)+(1+u^2)*(graphHessian h q 1 1/w))/(2*w^2)) =
    ((1+v^2)*graphHessian h q 0 0 - 2*u*v*graphHessian h q 0 1 +
      (1+u^2)*graphHessian h q 1 1)/w^3
  field_simp [hw.ne'] <;> ring

theorem graphFluxDivergence_eq_twice_mean (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h)
    (q : V2) : graphFluxDivergence h q = 2 * graphMeanCurvature h q := by
  let u := gradientComponents h q 0
  let v := gradientComponents h q 1
  let w := graphAreaDensity h q
  have hw : 0 < w := graphAreaDensity_pos h q
  have hsq : w^2 = 1+u^2+v^2 := by
    unfold w graphAreaDensity
    rw [Real.sq_sqrt (by linarith [sqnorm_nonneg (gradientComponents h q)])]
    simp [sqnorm,dot,Fin.sum_univ_succ,u,v]
    <;> ring
  rw [graphMeanCurvature_formula]
  unfold graphFluxDivergence
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,graphFlux_derivative h hh,add_zero]
  have h10 : (Fin.succ (0 : Fin 1)) = (1 : Fin 2) := rfl
  simp only [h10,graphHessian_symm h hh q 1 0]
  change graphHessian h q 0 0/w -
      u*(graphHessian h q 0 0*u+graphHessian h q 0 1*v)/w^3 +
    (graphHessian h q 1 1/w -
      v*(graphHessian h q 0 1*u+graphHessian h q 1 1*v)/w^3) =
    ((1+v^2)*graphHessian h q 0 0 - 2*u*v*graphHessian h q 0 1 +
      (1+u^2)*graphHessian h q 1 1)/w^3
  field_simp [hw.ne'] <;> nlinarith [hsq,congrArg (fun x => x * graphHessian h q 0 0) hsq,
    congrArg (fun x => x * graphHessian h q 1 1) hsq]

-- CUR-T-12.12 for the explicit first- and second-form graph formula.
-- The graph chart/normal identification and localization from global
-- smoothness to a neighborhood of the rectangle are still separate.
theorem t12_12_graph_firstVariation (h φ : V2 → ℝ) (a b : V2)
    (hab : a ≤ b) (hh : ContDiff ℝ ∞ h) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ interior (Icc a b)) :
    HasDerivAt (graphAreaVariation h φ (Icc a b))
      (-2 * ∫ q in Icc a b, graphMeanCurvature h q * φ q) 0 := by
  have H := graphArea_firstVariation_divergence h φ a b hab hh hφ hs
  simp_rw [graphFluxDivergence_eq_twice_mean h hh,mul_assoc,integral_const_mul] at H
  convert H using 1 <;> ring

theorem t12_12_graph_stationary_iff_mean_zero (h : V2 → ℝ) (a b : V2)
    (hab : a ≤ b) (hh : ContDiff ℝ ∞ h) :
    (∀ φ : V2 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ interior (Icc a b) →
      HasDerivAt (graphAreaVariation h φ (Icc a b)) 0 0) ↔
      ∀ q ∈ interior (Icc a b), graphMeanCurvature h q = 0 := by
  rw [graphArea_stationary_iff_divergence_zero h a b hab hh]
  simp_rw [graphFluxDivergence_eq_twice_mean h hh]
  constructor
  · intro H q hq
    linarith [H q hq]
  · intro H q hq
    rw [H q hq,mul_zero]


-- Link the explicit graph formula to an actual chart and its upward
-- normal, rather than treating the mean curvature as the divergence.
def graphEmbedding (h : V2 → ℝ) (q : V2) : V3 := ![q 0,q 1,h q]

def graphUpwardNormal (h : V2 → ℝ) (q : V2) : V3 :=
  (graphAreaDensity h q)⁻¹ • ![-gradientComponents h q 0,-gradientComponents h q 1,1]

theorem graphEmbedding_smooth (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (graphEmbedding h) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [graphEmbedding]
  · fun_prop
  · fun_prop
  · exact hh

theorem graphEmbedding_coordinateDerivative (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h)
    (q : V2) (i : Fin 2) :
    coordinateDerivative (graphEmbedding h) i q =
      ![coordinateBasis i 0,coordinateBasis i 1,gradientComponents h q i] := by
  have hd := hasDerivAt_direction (graphEmbedding h) i q
    ((graphEmbedding_smooth h hh).differentiable (by simp) q)
  have hx := hasDerivAt_pi.mp (hasDerivAt_affine_line q (coordinateBasis i))
  have h3 := hasDerivAt_direction h i q (hh.differentiable (by simp) q)
  have hd' : HasDerivAt (fun t : ℝ => graphEmbedding h (q+t • coordinateBasis i))
      ![coordinateBasis i 0,coordinateBasis i 1,gradientComponents h q i] 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · simpa [graphEmbedding] using hx 0
    · simpa [graphEmbedding] using hx 1
    · exact h3
  exact hd.unique hd'

theorem graphEmbedding_hessian (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h)
    (q : V2) (i j : Fin 2) :
    chartHessian (graphEmbedding h) q i j = ![0,0,graphHessian h q i j] := by
  have hX := graphEmbedding_smooth h hh
  have hD := (hX.contDiffAt (x:=q)).fderiv_right (m:=1) (by simp)
  have hd : HasDerivAt (fun t : ℝ =>
      coordinateDerivative (graphEmbedding h) j (q+t • coordinateBasis i))
      (chartHessian (graphEmbedding h) q i j) 0 := by
    simpa [coordinateDerivative,chartHessian] using
      (hasDerivAt_direction (fderiv ℝ (graphEmbedding h)) i q
        (hD.differentiableAt (by norm_num))).clm_apply
        (hasDerivAt_const (0:ℝ) (coordinateBasis j))
  simp_rw [graphEmbedding_coordinateDerivative h hh] at hd
  have hg := hasDerivAt_direction (fun x => gradientComponents h x j) i q
    ((contDiff_pi.mp (gradientComponents_smooth h hh) j).differentiable (by simp) q)
  have hd' : HasDerivAt (fun t : ℝ => ![coordinateBasis j 0,coordinateBasis j 1,
      gradientComponents h (q+t • coordinateBasis i) j])
      ![0,0,graphHessian h q i j] 0 := by
    apply hasDerivAt_pi.mpr
    intro k
    fin_cases k
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hg
  exact hd.unique hd'

theorem graphEmbedding_metric (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h) (q : V2) :
    chartMetric (graphEmbedding h) q =
      !![1+(gradientComponents h q 0)^2,gradientComponents h q 0*gradientComponents h q 1;
        gradientComponents h q 0*gradientComponents h q 1,1+(gradientComponents h q 1)^2] := by
  ext i j
  rw [chartMetric_entry,graphEmbedding_coordinateDerivative h hh,
    graphEmbedding_coordinateDerivative h hh]
  fin_cases i <;> fin_cases j <;>
    simp [dot3,coordinateBasis] <;> ring

theorem graphEmbedding_density (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h) (q : V2) :
    chartDensity (graphEmbedding h) q = graphAreaDensity h q := by
  unfold chartDensity graphAreaDensity
  rw [graphEmbedding_metric h hh,Matrix.det_fin_two]
  congr 1
  simp [sqnorm,dot,Fin.sum_univ_succ]
  <;> ring

theorem graphUpwardNormal_smooth (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (graphUpwardNormal h) := by
  have hg := gradientComponents_smooth h hh
  have hw := (graphAreaDensity_smooth h hh).inv (fun q => (graphAreaDensity_pos h q).ne')
  unfold graphUpwardNormal
  apply hw.smul
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_pi.mp hg 0).neg
  · exact (contDiff_pi.mp hg 1).neg
  · exact contDiff_const

theorem graphUpwardNormal_unit (h : V2 → ℝ) (q : V2) :
    sqnorm (graphUpwardNormal h q) = 1 := by
  let w := graphAreaDensity h q
  have hw : 0 < w := graphAreaDensity_pos h q
  have hsq : w^2 = 1+(gradientComponents h q 0)^2+(gradientComponents h q 1)^2 := by
    unfold w graphAreaDensity
    rw [Real.sq_sqrt (by linarith [sqnorm_nonneg (gradientComponents h q)])]
    simp [sqnorm,dot,Fin.sum_univ_succ]
    <;> ring
  unfold graphUpwardNormal sqnorm
  rw [dot_smul_left,dot_smul_right,dot3]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.empty_val',Matrix.cons_val_two]
  change w⁻¹ * (w⁻¹ * ((-gradientComponents h q 0)*(-gradientComponents h q 0)+
    (-gradientComponents h q 1)*(-gradientComponents h q 1)+1*1)) = 1
  field_simp [hw.ne'] <;> nlinarith [hsq]

theorem graphUpwardNormal_orthogonal (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h)
    (q a : V2) : dot (fderiv ℝ (graphEmbedding h) q a) (graphUpwardNormal h q) = 0 := by
  rw [linearMap2_columns,dot_add_left,dot_smul_left,dot_smul_left]
  change a 0 * dot (coordinateDerivative (graphEmbedding h) 0 q) (graphUpwardNormal h q) +
    a 1 * dot (coordinateDerivative (graphEmbedding h) 1 q) (graphUpwardNormal h q) = 0
  rw [graphEmbedding_coordinateDerivative h hh,graphEmbedding_coordinateDerivative h hh]
  unfold graphUpwardNormal
  rw [dot_smul_right,dot_smul_right,dot3,dot3]
  simp [coordinateBasis]
  <;> ring

theorem graphEmbedding_projection (h : V2 → ℝ) (q : V2) :
    rowProjection 0 1 (graphEmbedding h q) = q := by
  funext i
  fin_cases i <;> rfl

theorem graphEmbedding_rank (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h) (q : V2) :
    Function.Injective (fderiv ℝ (graphEmbedding h) q) := by
  let P := rowProjection 0 1
  have he : (fun x => P (graphEmbedding h x)) = id :=
    funext (graphEmbedding_projection h)
  have hd := (P.hasFDerivAt.comp q ((graphEmbedding_smooth h hh).differentiable
    (by simp) q).hasFDerivAt).unique
    (he.symm ▸ hasFDerivAt_id q)
  intro a b hab
  have ha := congrArg (fun L : V2 →L[ℝ] V2 => L a) hd
  have hb := congrArg (fun L : V2 →L[ℝ] V2 => L b) hd
  change P (fderiv ℝ (graphEmbedding h) q a) = a at ha
  change P (fderiv ℝ (graphEmbedding h) q b) = b at hb
  exact ha.symm.trans ((congrArg P hab).trans hb)

def graphSurfaceChart (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h) :
    SurfaceChart (range (graphEmbedding h)) where
  U := univ
  W := range (graphEmbedding h)
  openU := isOpen_univ
  W_subset := Subset.rfl
  relativelyOpen := ⟨univ,isOpen_univ,by simp⟩
  X := graphEmbedding h
  mapsTo := fun q _ => ⟨q,rfl⟩
  bijective := by
    refine ⟨fun q _ => ⟨q,rfl⟩,?_,?_⟩
    · intro a _ b _ hab
      have he := congrArg (rowProjection 0 1) hab
      simpa only [graphEmbedding_projection] using he
    · rintro p ⟨q,rfl⟩
      exact ⟨q,mem_univ _,rfl⟩
  continuous := (graphEmbedding_smooth h hh).continuous.continuousOn
  inverse := rowProjection 0 1
  inverseMapsTo := fun _ _ => mem_univ _
  leftInv := fun q _ => graphEmbedding_projection h q
  rightInv := by rintro p ⟨q,rfl⟩; rw [graphEmbedding_projection]
  inverseContinuous := (rowProjection 0 1).continuous.continuousOn
  smooth := (graphEmbedding_smooth h hh).contDiffOn
  rankTwo := fun q _ => graphEmbedding_rank h hh q

def graphSurfaceNormal (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h) :
    ChartUnitNormal (graphSurfaceChart h hh) where
  field := graphUpwardNormal h
  smooth := (graphUpwardNormal_smooth h hh).contDiffOn
  unit := fun q _ => graphUpwardNormal_unit h q
  orthogonal := fun q _ a => graphUpwardNormal_orthogonal h hh q a

theorem graphSurface_secondCoefficient (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h)
    (q : V2) (i j : Fin 2) :
    chartSecondCoefficient (graphSurfaceNormal h hh) q i j =
      graphHessian h q i j / graphAreaDensity h q := by
  change dot (chartHessian (graphEmbedding h) q i j) (graphUpwardNormal h q) = _
  rw [graphEmbedding_hessian h hh]
  unfold graphUpwardNormal
  rw [dot_smul_right,dot3]
  simp
  ring

theorem graphSurface_meanCurvature (h : V2 → ℝ) (hh : ContDiff ℝ ∞ h) (q : V2) :
    meanCurvature (chartShapeMatrix (graphSurfaceNormal h hh) q) = graphMeanCurvature h q := by
  have hq : q ∈ (graphSurfaceChart h hh).U := mem_univ _
  rw [chartShapeMatrix_eq_inv_metric_mul_second _ q hq]
  change meanCurvature ((chartMetric (graphEmbedding h) q)⁻¹ *
    chartSecondMatrix (graphSurfaceNormal h hh) q) = _
  rw [graphEmbedding_metric h hh]
  have hB : chartSecondMatrix (graphSurfaceNormal h hh) q =
      !![graphHessian h q 0 0 / graphAreaDensity h q,graphHessian h q 0 1 / graphAreaDensity h q;
         graphHessian h q 0 1 / graphAreaDensity h q,graphHessian h q 1 1 / graphAreaDensity h q] := by
    ext i j
    change chartSecondCoefficient (graphSurfaceNormal h hh) q i j = _
    rw [graphSurface_secondCoefficient]
    fin_cases i <;> fin_cases j <;> simp [graphHessian_symm h hh q 1 0]
  rw [hB]
  unfold graphMeanCurvature
  congr 1
  ext i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.adjugate_fin_two,Matrix.smul_apply,
    smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.det_fin_two,shapeEntries]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem graphAreaVariation_eq_chartArea (h φ : V2 → ℝ) (hh : ContDiff ℝ ∞ h)
    (hφ : ContDiff ℝ ∞ φ) (D : Set V2) (e : ℝ) :
    graphAreaVariation h φ D e = chartArea (graphEmbedding (fun x => h x+e*φ x)) D := by
  have hs : ContDiff ℝ ∞ (fun x => h x+e*φ x) := hh.add (contDiff_const.mul hφ)
  unfold graphAreaVariation chartArea chartIntegral
  simp_rw [one_mul,graphEmbedding_density _ hs]

-- CUR-T-12.12 in terms of the actual graph shape matrix.
theorem t12_12_actual_graph_firstVariation (h φ : V2 → ℝ) (a b : V2)
    (hab : a ≤ b) (hh : ContDiff ℝ ∞ h) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ interior (Icc a b)) :
    HasDerivAt (fun e => chartArea (graphEmbedding (fun x => h x+e*φ x)) (Icc a b))
      (-2 * ∫ q in Icc a b, meanCurvature (chartShapeMatrix (graphSurfaceNormal h hh) q) * φ q) 0 := by
  have H := t12_12_graph_firstVariation h φ a b hab hh hφ hs
  have he : graphAreaVariation h φ (Icc a b) = fun e =>
      chartArea (graphEmbedding (fun x => h x+e*φ x)) (Icc a b) :=
    funext (graphAreaVariation_eq_chartArea h φ hh hφ (Icc a b))
  rw [he] at H
  simpa only [graphSurface_meanCurvature] using H

theorem t12_12_actual_graph_stationary (h : V2 → ℝ) (a b : V2)
    (hab : a ≤ b) (hh : ContDiff ℝ ∞ h) :
    (∀ φ : V2 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ interior (Icc a b) →
      HasDerivAt (fun e => chartArea (graphEmbedding (fun x => h x+e*φ x)) (Icc a b)) 0 0) ↔
      ∀ q ∈ interior (Icc a b), meanCurvature (chartShapeMatrix (graphSurfaceNormal h hh) q) = 0 := by
  rw [show (∀ φ : V2 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ interior (Icc a b) →
      HasDerivAt (fun e => chartArea (graphEmbedding (fun x => h x+e*φ x)) (Icc a b)) 0 0) ↔
      (∀ φ : V2 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ interior (Icc a b) →
        HasDerivAt (graphAreaVariation h φ (Icc a b)) 0 0) from by
      constructor <;> intro H φ hφ hs
      · have he := funext (graphAreaVariation_eq_chartArea h φ hh hφ (Icc a b))
        rw [he]; exact H φ hφ hs
      · have he := funext (graphAreaVariation_eq_chartArea h φ hh hφ (Icc a b))
        rw [← he]; exact H φ hφ hs]
  simpa only [graphSurface_meanCurvature] using t12_12_graph_stationary_iff_mean_zero h a b hab hh


-- The rectangle need not lie in a globally smooth graph. Extend the
-- graph from a neighborhood of the compact rectangle using a cutoff.
-- All jets that enter the area and curvature formulas are local.
theorem graphGradient_eq_on_open (h g : V2 → ℝ) (W : Set V2)
    (hW : IsOpen W) (he : EqOn h g W) (q : V2) (hq : q ∈ W) :
    gradientComponents h q = gradientComponents g q := by
  have hfg : h =ᶠ[𝓝 q] g := by
    filter_upwards [hW.mem_nhds hq] with x hx
    exact he hx
  funext i
  unfold gradientComponents coordinateDerivative
  rw [hfg.fderiv_eq]

theorem graphHessian_eq_on_open (h g : V2 → ℝ) (W : Set V2)
    (hW : IsOpen W) (he : EqOn h g W) (q : V2) (hq : q ∈ W) (i j : Fin 2) :
    graphHessian h q i j = graphHessian g q i j := by
  have hg : coordinateDerivative h j =ᶠ[𝓝 q] coordinateDerivative g j := by
    filter_upwards [hW.mem_nhds hq] with x hx
    exact congrFun (graphGradient_eq_on_open h g W hW he x hx) j
  change fderiv ℝ (coordinateDerivative h j) q (coordinateBasis i) =
    fderiv ℝ (coordinateDerivative g j) q (coordinateBasis i)
  exact congrArg (fun L : V2 →L[ℝ] ℝ => L (coordinateBasis i)) hg.fderiv_eq

theorem graphMeanCurvature_eq_on_open (h g : V2 → ℝ) (W : Set V2)
    (hW : IsOpen W) (he : EqOn h g W) (q : V2) (hq : q ∈ W) :
    graphMeanCurvature h q = graphMeanCurvature g q := by
  have hgrad := graphGradient_eq_on_open h g W hW he q hq
  have hd : graphAreaDensity h q = graphAreaDensity g q := by
    unfold graphAreaDensity
    rw [hgrad]
  unfold graphMeanCurvature
  rw [hgrad,hd,graphHessian_eq_on_open h g W hW he q hq 0 0,
    graphHessian_eq_on_open h g W hW he q hq 0 1,
    graphHessian_eq_on_open h g W hW he q hq 1 1]

theorem graphAreaVariation_eq_on_open (h g φ : V2 → ℝ) (a b : V2)
    (W : Set V2) (hW : IsOpen W) (hsub : Icc a b ⊆ W) (he : EqOn h g W) :
    graphAreaVariation h φ (Icc a b) = graphAreaVariation g φ (Icc a b) := by
  funext e
  have he' : EqOn (fun x => h x + e * φ x) (fun x => g x + e * φ x) W := by
    intro x hx
    change h x + e * φ x = g x + e * φ x
    rw [he hx]
  unfold graphAreaVariation
  apply setIntegral_congr_fun measurableSet_Icc
  intro q hq
  unfold graphAreaDensity
  rw [graphGradient_eq_on_open _ _ W hW he' q (hsub hq)]

theorem t12_12_local_graph_firstVariation (h φ : V2 → ℝ) (a b : V2)
    (hab : a ≤ b) (O : Set V2) (hO : IsOpen O) (hsub : Icc a b ⊆ O)
    (hh : ContDiffOn ℝ ∞ h O) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ interior (Icc a b)) :
    HasDerivAt (graphAreaVariation h φ (Icc a b))
      (-2 * ∫ q in Icc a b, graphMeanCurvature h q * φ q) 0 := by
  obtain ⟨g,W,hW,hKW,hg,he⟩ :=
    smooth_cutoff_extension h (Icc a b) O isCompact_Icc hO hsub hh
  have H := t12_12_graph_firstVariation g φ a b hab hg hφ hs
  have ha := graphAreaVariation_eq_on_open g h φ a b W hW hKW he
  have hm : (∫ q in Icc a b, graphMeanCurvature g q * φ q) =
      ∫ q in Icc a b, graphMeanCurvature h q * φ q := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro q hq
    change graphMeanCurvature g q * φ q = graphMeanCurvature h q * φ q
    rw [graphMeanCurvature_eq_on_open g h W hW he q (hKW hq)]
  rw [ha,hm] at H
  exact H

theorem t12_12_local_graph_stationary (h : V2 → ℝ) (a b : V2)
    (hab : a ≤ b) (O : Set V2) (hO : IsOpen O) (hsub : Icc a b ⊆ O)
    (hh : ContDiffOn ℝ ∞ h O) :
    (∀ φ : V2 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ interior (Icc a b) →
      HasDerivAt (graphAreaVariation h φ (Icc a b)) 0 0) ↔
      ∀ q ∈ interior (Icc a b), graphMeanCurvature h q = 0 := by
  obtain ⟨g,W,hW,hKW,hg,he⟩ :=
    smooth_cutoff_extension h (Icc a b) O isCompact_Icc hO hsub hh
  have ha (φ : V2 → ℝ) := graphAreaVariation_eq_on_open g h φ a b W hW hKW he
  have hm (q : V2) (hq : q ∈ interior (Icc a b)) :=
    graphMeanCurvature_eq_on_open g h W hW he q (hKW (interior_subset hq))
  constructor
  · intro H q hq
    have H' : ∀ φ : V2 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ interior (Icc a b) →
        HasDerivAt (graphAreaVariation g φ (Icc a b)) 0 0 := by
      intro φ hφ hs
      rw [ha φ]
      exact H φ hφ hs
    rw [← hm q hq]
    exact (t12_12_graph_stationary_iff_mean_zero g a b hab hg).mp H' q hq
  · intro H φ hφ hs
    have H' : ∀ q ∈ interior (Icc a b), graphMeanCurvature g q = 0 := by
      intro q hq
      rw [hm q hq]
      exact H q hq
    have hd := (t12_12_graph_stationary_iff_mean_zero g a b hab hg).mpr H' φ hφ hs
    rw [ha φ] at hd
    exact hd

end GraphVariation

end
end Tokuron.CUR

namespace Tokuron.CUR
#print axioms V
#print axioms V2
#print axioms V3
#print axioms dot
#print axioms sqnorm
#print axioms enorm
#print axioms dot_comm
#print axioms dot_add_left
#print axioms dot_smul_left
#print axioms dot_add_right
#print axioms dot_smul_right
#print axioms sqnorm_nonneg
#print axioms enorm_sq
#print axioms sqnorm_eq_zero_iff
#print axioms enorm_pos
#print axioms cross
#print axioms triple
#print axioms dot3
#print axioms cross_left_orthogonal
#print axioms cross_right_orthogonal
#print axioms lagrange_identity
#print axioms cross_reparam
#print axioms triple_reparam
#print axioms SmoothCurve
#print axioms RegularCurve
#print axioms Reparametrization
#print axioms OrientationPreserving
#print axioms tangentLine
#print axioms p1_3_line
#print axioms p1_3_regular
#print axioms PeriodicCurve
#print axioms SimpleClosedImage
#print axioms p1_12_projection
#print axioms Partition
#print axioms polygonLength
#print axioms curveLength
#print axioms speedIntegral
#print axioms p2_7_chord
#print axioms J
#print axioms det2
#print axioms SignedCurvature
#print axioms planeCurvature
#print axioms j_sq
#print axioms j_orthogonal
#print axioms p3_2_frenet
#print axioms p3_7_det
#print axioms p3_5_radius
#print axioms unitTangent
#print axioms spatialCurvature
#print axioms spatialTorsion
#print axioms principalNormal
#print axioms binormal
#print axioms torsionFromFrame
#print axioms p4_2_cross
#print axioms p4_7_torsion
#print axioms projectedAcceleration
#print axioms p4_9_orthogonal
#print axioms curvatureVector
#print axioms frenetMatrix
#print axioms t5_1_skew
#print axioms p5_8_axis_derivative
#print axioms SurfaceChart
#print axioms RegularSurface
#print axioms tangentVelocities
#print axioms chartTangent
#print axioms unitNormal
#print axioms unitNormal_orthogonal
#print axioms SurfaceSmooth
#print axioms GlobalNormal
#print axioms IsSurfaceGradient
#print axioms normalProjection
#print axioms p7_14
#print axioms firstForm
#print axioms gram
#print axioms PreservesFirstForm
#print axioms p8_2_det
#print axioms p8_2_quadratic
#print axioms p8_2_positive
#print axioms p8_9_density
#print axioms p8_11_gradient
#print axioms areaDensity
#print axioms p9_1_speed
#print axioms c9_7_density
#print axioms shapeOperator
#print axioms p10_2_tangent
#print axioms t10_4_entries
#print axioms secondForm
#print axioms t11_3_normal
#print axioms geodesicCurvature
#print axioms normalCurvature
#print axioms p11_5_meusnier
#print axioms p11_7_pythagoras
#print axioms p11_10_ratio
#print axioms gaussian
#print axioms meanCurvature
#print axioms IsAsymptotic
#print axioms t12_1_euler
#print axioms p12_7_no_direction
#print axioms shapeEntries
#print axioms p12_10_det
#print axioms p12_10_mean
#print axioms christoffel
#print axioms p13_1_symm
#print axioms covariantComponents
#print axioms IsParallel
#print axioms p13_5_metric
#print axioms t14_1_contraction
#print axioms c14_2_obstruction
#print axioms p14_4_conformal_products
#print axioms p14_8_expansion
#print axioms IsGeodesic
#print axioms geodesicResidual
#print axioms p15_8_conserved_derivative
#print axioms p15_8_speed
#print axioms p15_12_lower_bound
#print axioms hasDerivAt_dot
#print axioms hasDerivAt_sqnorm
#print axioms hasDerivAt_cross
#print axioms p1_3_chain
#print axioms p1_8_secant
#print axioms p1_12_second_chain
#print axioms hasDerivAt_J
#print axioms p3_2_normal_derivative
#print axioms continuous_primitive_derivative
#print axioms tangentAngle
#print axioms tangentAngle_derivative
#print axioms angleVector
#print axioms angleVector_unit
#print axioms angleVector_derivative
#print axioms t3_3_tangent_exists
#print axioms t3_3_tangent_unique
#print axioms t3_3_curve_exists_C1
#print axioms p7_8_chart_derivative
#print axioms c7_3_kernel
#print axioms p10_2_normal_derivative
#print axioms t11_3_derivative_normal
#print axioms p13_5_derivative
#print axioms p5_5_sup_complete
#print axioms p15_3_local_system
#print axioms p15_2_speed_constant
#print axioms p15_8_clairaut_derivative
#print axioms Mat3
#print axioms matProd
#print axioms matProd_assoc
#print axioms matProd_add_right
#print axioms matProd_sub_right
#print axioms matProd_zero
#print axioms hasDerivAt_frameProduct
#print axioms frameCompatibility
#print axioms frameConnection
#print axioms connectionResidual
#print axioms t13_2_gauss_coeff
#print axioms t13_2_codazzi_coeff
#print axioms gram_change_entries
#print axioms p11_2_normal_change
#print axioms p12_7_two_lines
#print axioms p12_7_rank_one
#print axioms p1_4_open_graph
#print axioms p1_6_local_inverse
#print axioms enorm_continuous
#print axioms speedIntegral_add
#print axioms arcLengthParameter
#print axioms t2_3_arc_parameter
#print axioms t2_3_unit_parameter_unique
#print axioms periodic_primitive_shift
#print axioms speedIntegral_telescoping
#print axioms c3_10_angle
#print axioms p10_12_conjugate
#print axioms evalBilinear
#print axioms bilinear_matrix_eq_iff
#print axioms bilinear_matrix_change
#print axioms p8_6_isometry_matrix
#print axioms uniform_quadratic_bounds
#print axioms PiecewiseSmoothPath
#print axioms intrinsicDistance
#print axioms p15_12_intrinsic_lower
#print axioms p15_9_stationary_scalar
#print axioms enorm_smul
#print axioms hasDerivAt_enorm
#print axioms normalizing_unit
#print axioms p4_7_curvature
#print axioms p3_7_signed_reparam
#print axioms cross_cross_right
#print axioms orthogonal_frame_unique_zero
#print axioms dot_sub_left
#print axioms frame_decomposition
#print axioms t5_1_actual_frame
#print axioms p4_3_plane_of_zero_torsion
#print axioms coordinateBasis
#print axioms coordinateDerivative
#print axioms hasDerivAt_affine_line
#print axioms hasDerivAt_direction
#print axioms mixed_partial_derivative
#print axioms partial_matProd
#print axioms frameCompatibility_of_derivatives
#print axioms p15_3_local_system_unique
#print axioms p13_9_parallel_inner_constant
#print axioms chartMetric
#print axioms chartDensity
#print axioms chartIntegral
#print axioms chartArea
#print axioms coordinateBasis_single
#print axioms vector2_decomposition
#print axioms coordinateMatrix
#print axioms coordinateMatrix_entry
#print axioms coordinateMatrix_det
#print axioms chartMetric_det_nonnegative
#print axioms chartMetric_change
#print axioms sqrt_gram_change
#print axioms chartDensity_change
#print axioms chartIntegral_change
#print axioms chartArea_change
#print axioms local_smooth_inverse_same_dim
#print axioms injective_derivative_left_inverse
#print axioms immersion_inverse_extension
#print axioms chart_inverse_local_extension
#print axioms p6_4_transition_smooth
#print axioms t7_2_tangent_range
#print axioms t7_2_dimension
#print axioms rowProjection
#print axioms rowProjection_apply
#print axioms linearMap2_columns
#print axioms rank_two_cross_ne_zero
#print axioms minor_injective
#print axioms rank_two_coordinate_minor
#print axioms immersion_coordinate_graph
#print axioms graph_is_regular
#print axioms p6_7_local_regular_image
#print axioms basis3
#print axioms vector3_decomposition
#print axioms levelCoordinates
#print axioms levelLinear
#print axioms levelCoordinates_smooth
#print axioms levelCoordinates_derivative
#print axioms nonzero_level_minor
#print axioms liftLevel
#print axioms liftLevel_smooth
#print axioms graph_chart_of_relativelyOpen
#print axioms c6_3_regular_level
#print axioms cross_zero_collinear
#print axioms sqnorm_smul
#print axioms common_unit_normals
#print axioms dot_unit_sign
#print axioms dot_continuous
#print axioms p7_10_normal_sign
#print axioms p10_7_flat_chart
#print axioms euclideanLift
#print axioms euclideanLift_norm
#print axioms euclideanLift_deriv
#print axioms chord_le_speedIntegral
#print axioms fin_telescope
#print axioms length_le_speedIntegral
#print axioms short_chord_error
#print axioms uniformPartition
#print axioms partition_point_mem
#print axioms uniformPartition_mesh
#print axioms partition_speed_sum
#print axioms speedIntegral_le_length
#print axioms t2_2_global_C1_length
#print axioms taylor_three_curve
#print axioms frenet_third_derivative
#print axioms p4_5_frenet_taylor
#print axioms taylor_two_scalar
#print axioms p11_12_section_taylor
#print axioms columns3
#print axioms triple_eq_det_columns
#print axioms columns3_mul
#print axioms triple_mulVec
#print axioms dot_mulVec_orthogonal
#print axioms enorm_mulVec_orthogonal
#print axioms cross_sqnorm_mulVec_orthogonal
#print axioms cross_scale_both
#print axioms p4_11_similarity_jet
#print axioms similarityLinear
#print axioms similarity_derivative
#print axioms chartChristoffel
#print axioms chartChristoffel_eq_of_metric_germ
#print axioms c15_6_equal_metric_residual
#print axioms LinearSolutionOn
#print axioms linear_short_interval
#print axioms linear_glue_intervals
#print axioms linear_interval_pow_bound
#print axioms p5_2_compact_linear_exists
#print axioms p5_2_open_linear_unique
#print axioms rightMatrixOperator
#print axioms rightMatrixOperator_continuous
#print axioms p5_2_matrix_compact_exists
#print axioms local_smooth_system_exists
#print axioms linearSolutionOn_mono
#print axioms linear_compact_unique
#print axioms interval_compact_nhds
#print axioms p5_2_interval_linear_exists_unique
#print axioms p5_2_matrix_interval
#print axioms frenetCoefficients
#print axioms asMatrix3
#print axioms transpose3
#print axioms frameColumn
#print axioms identity3
#print axioms frenetMatrix_smooth
#print axioms frame_matrix_smooth
#print axioms frenet_rowGram_derivative
#print axioms frenet_rowGram_constant
#print axioms rowGram_to_columnGram
#print axioms frameColumn_orthonormal
#print axioms connected_sign_constant
#print axioms frenet_det_one
#print axioms oriented_columns_cross
#print axioms frameColumn_derivative
#print axioms frenetColumn_equations
#print axioms frenet_frame_exists
#print axioms t5_3_curve_exists_open
#print axioms curveKappa
#print axioms curveNormal
#print axioms curveBinormal
#print axioms curveTau
#print axioms curveFrame
#print axioms positive_curvature_normal_smooth
#print axioms curveFrame_actual_ode
#print axioms hasDerivAt_leftMatrix
#print axioms p5_7_congruence_open
#print axioms positive_quadratic_remainder_sign
#print axioms negative_quadratic_remainder_sign
#print axioms directional_height_sign
#print axioms compact_setIntegral_hasDerivAt
#print axioms fundamental_variation_lemma
#print axioms gradientComponents
#print axioms graphAreaDensity
#print axioms graphAreaVariation
#print axioms gradientComponents_smooth
#print axioms gradientComponents_variation
#print axioms graphAreaDensity_parameter_derivative
#print axioms graphArea_firstVariation_gradient
#print axioms interval_dot_integrationByParts
#print axioms velocityLengthVariation
#print axioms length_firstVariation_velocity
#print axioms normalFunctional
#print axioms chartTangent_eq_normalKernel
#print axioms ChartUnitNormal
#print axioms chartNormalDerivative_orthogonal
#print axioms chartNormalDerivative_tangent
#print axioms chartTangentEquiv
#print axioms chartShapeOperator
#print axioms chartShapeOperator_apply
#print axioms chartNormalDerivative_symmetric
#print axioms t10_4_chartShape_selfAdjoint
#print axioms chartSecondForm
#print axioms chartSecondForm_symmetric
#print axioms t3_3_curve_unique_global
#print axioms chartRiemann
#print axioms metricGaussCurvature
#print axioms chartRiemann_eq_of_metric_on_open
#print axioms metricGaussCurvature_eq_of_metric_on_open
#print axioms metricGaussCurvature_eq_shapeEntries
#print axioms chartTangent_eq_levelKernel
#print axioms levelTangent_eq_kernel
#print axioms chartNormalOfGlobal
#print axioms chartShapeOperator_along_curve
#print axioms t11_3_chart_normal_acceleration
#print axioms euclideanLift_inner
#print axioms t12_1_chart_principal_basis
#print axioms t12_1_chart_euler
#print axioms chartTangent_eq_of_same_point
#print axioms chartNormalDerivative_chart_independent
#print axioms chartShapeOperator_chart_independent
#print axioms chartHessian
#print axioms chartHessian_symm
#print axioms chartMetric_entry
#print axioms chartMetric_det_ne_zero
#print axioms chartMetric_mulVec
#print axioms chartTangentCoefficients
#print axioms chartFrame_decompose
#print axioms chartMetric_derivative
#print axioms chartChristoffel_eq_hessian_coeff
#print axioms chartSecondCoefficient
#print axioms p13_1_actual_gauss_formula
#print axioms chartNormalDerivative_pairing
#print axioms chartShapeCoefficients
#print axioms p13_1_actual_weingarten_formula
#print axioms chartCoordinateDerivative_smoothAt
#print axioms chartHessian_smoothAt
#print axioms chartMetric_entry_smoothAt
#print axioms chartMetric_inv_entry_smoothAt
#print axioms chartSecondCoefficient_smoothAt
#print axioms chartShapeCoefficients_smoothAt
#print axioms chartChristoffel_smoothAt
#print axioms chartMovingFrame
#print axioms chartMovingConnection
#print axioms chartMovingFrame_smoothAt
#print axioms chartMovingConnection_smoothAt
#print axioms chartMovingFrame_left_injective
#print axioms chartMovingFrame_derivative
#print axioms chartMovingConnection_compatible
#print axioms chartMovingConnection_partial
#print axioms chartSecondCoefficient_symm
#print axioms chartChristoffel_lower_symm
#print axioms chartConnectionResidual_zero
#print axioms t13_2_actual_gauss_01
#print axioms t13_2_actual_gauss
#print axioms chartCovariantSecond
#print axioms t13_2_actual_codazzi_01
#print axioms t13_2_actual_codazzi
#print axioms chartMetric_shapeCoefficients
#print axioms actual_gauss_contraction
#print axioms metricGaussCurvature_eq_second_determinant
#print axioms chartSecondMatrix
#print axioms chartShapeMatrix
#print axioms chartShapeMatrix_eq_inv_metric_mul_second
#print axioms chartShapeOperator_coordinates
#print axioms chartShapeMatrix_is_matrix_of_operator
#print axioms chartShapeOperator_det
#print axioms t14_1_actual_curvature_identity
#print axioms t14_1_actual_metric_invariance
#print axioms chartNormalComponent
#print axioms chartHessian_bilinear_decompose
#print axioms p13_4_actual_covariant_derivative
#print axioms chartAcceleration_decompose
#print axioms p15_2_actual_geodesic_equation_at
#print axioms p15_2_actual_geodesic_equation
#print axioms p15_2_actual_geodesic_speed
#print axioms c15_6_actual_geodesic_invariance
#print axioms chartCrossNormal
#print axioms chartCrossNormal_ne_zero
#print axioms chartCrossNormal_smooth
#print axioms chartCanonicalNormal
#print axioms ParallelMatrix
#print axioms parallelMatrixOperator
#print axioms parallelMatrixOperator_continuous
#print axioms parallelMatrix
#print axioms parallelMatrix_covariant_zero
#print axioms chartParallelMatrix_smooth
#print axioms parallelSolution_smooth
#print axioms p13_9_actual_parallel_exists_unique
#print axioms p13_5_actual_metric_derivative
#print axioms p13_9_actual_parallel_preserves_inner
#print axioms chartGeodesicSystem
#print axioms chartGeodesicSystem_smoothAt
#print axioms chartGeodesicSystem_smoothOn
#print axioms chartGeodesicSolution_smooth
#print axioms p15_3_actual_geodesic_local_exists
#print axioms chartGeodesic_state_derivative
#print axioms p15_3_actual_geodesic_local_unique
#print axioms curveLength_le_of_chord_bound
#print axioms intrinsicDistance_le_path
#print axioms intrinsicDistance_self
#print axioms intrinsicDistance_eq_zero_iff
#print axioms chartSegment
#print axioms chartSegment_mem_ball
#print axioms chartSegmentPath
#print axioms pi_norm_le_enorm
#print axioms p15_12_actual_local_distance_bound
#print axioms reversePartition
#print axioms enorm_sub_comm
#print axioms reversePartition_succ
#print axioms reversePartition_castSucc
#print axioms polygonLength_reverse
#print axioms reversePartition_involutive
#print axioms curveLength_reverse
#print axioms reverseSurfacePath
#print axioms intrinsicDistance_comm
#print axioms partitionNatural
#print axioms partitionNatural_monotone
#print axioms partitionNatural_image
#print axioms lifted_edist_eq
#print axioms polygonLength_eq_variation_range
#print axioms finite_subset_partition_range
#print axioms curveLength_eq_variation
#print axioms curveLength_add
#print axioms curveLength_congr
#print axioms curveLength_affine
#print axioms joinCurve
#print axioms joinCurve_left
#print axioms joinCurve_right
#print axioms curveLength_join
#print axioms joinPartitionTime
#print axioms joinPartitionTime_left
#print axioms joinPartitionTime_right
#print axioms joinPartition
#print axioms joinSurfacePath
#print axioms joinSurfacePath_length
#print axioms intrinsicDistance_triangle
#print axioms intrinsicDistance_eventually_finite
#print axioms p15_12_actual_global_finiteness
#print axioms p15_12_actual_pathConnected_finiteness
#print axioms realIntrinsicDistance
#print axioms p15_12_actual_real_distance_axioms
#print axioms p15_12_actual_real_local_bound
#print axioms p15_3_actual_geodesic_from_tangent
#print axioms p15_3_actual_geodesic_geometric_unique
#print axioms chartVariation
#print axioms chartVariation_admissible
#print axioms chartTestField_tangent
#print axioms chartVariation_velocity_derivative
#print axioms chartStationarity_detects_tangent
#print axioms interval_dot_integrationByParts_local
#print axioms length_firstVariation_velocity_local
#print axioms smooth_cutoff_extension
#print axioms t2_2_local_smooth_length
#print axioms smoothCurve_open_neighborhood
#print axioms t2_2_actual_length
#print axioms timeVelocity
#print axioms variationVelocity
#print axioms mixedVelocity
#print axioms timeVelocity_eq_deriv
#print axioms variationVelocity_eq_deriv
#print axioms timeVelocity_smooth
#print axioms variationVelocity_smooth
#print axioms mixedVelocity_smooth
#print axioms timeVelocity_parameter_derivative
#print axioms variationVelocity_time_derivative
#print axioms realCurveLength
#print axioms realCurveLength_eq_speedIntegral
#print axioms smoothFamily_firstVariation
#print axioms smoothFamily_firstVariation_local
#print axioms SurfaceVariation
#print axioms surfaceVariation_tangent
#print axioms t15_4_actual_geodesic_stationary
#print axioms chartVariation_surfaceVariation
#print axioms t15_4_actual_chart_stationary_implies_geodesic
#print axioms p15_9_actual_minimum_stationary
#print axioms p15_9_actual_chart_minimum
#print axioms graphFlux
#print axioms graphFluxDivergence
#print axioms graphAreaDensity_pos
#print axioms graphAreaDensity_smooth
#print axioms graphFlux_smooth
#print axioms coordinateDerivative_continuous
#print axioms graphFluxDivergence_continuous
#print axioms variation_zero_outside_interior
#print axioms rectangle_face_not_interior
#print axioms graphFlux_product_rule
#print axioms graphFlux_product_divergence
#print axioms graphFlux_integrationByParts
#print axioms graphArea_firstVariation_divergence
#print axioms graphArea_stationary_iff_divergence_zero
#print axioms graphHessian
#print axioms graphMeanCurvature
#print axioms graphHessian_symm
#print axioms graphFlux_derivative
#print axioms graphMeanCurvature_formula
#print axioms graphFluxDivergence_eq_twice_mean
#print axioms t12_12_graph_firstVariation
#print axioms t12_12_graph_stationary_iff_mean_zero
#print axioms graphEmbedding
#print axioms graphUpwardNormal
#print axioms graphEmbedding_smooth
#print axioms graphEmbedding_coordinateDerivative
#print axioms graphEmbedding_hessian
#print axioms graphEmbedding_metric
#print axioms graphEmbedding_density
#print axioms graphUpwardNormal_smooth
#print axioms graphUpwardNormal_unit
#print axioms graphUpwardNormal_orthogonal
#print axioms graphEmbedding_projection
#print axioms graphEmbedding_rank
#print axioms graphSurfaceChart
#print axioms graphSurfaceNormal
#print axioms graphSurface_secondCoefficient
#print axioms graphSurface_meanCurvature
#print axioms graphAreaVariation_eq_chartArea
#print axioms t12_12_actual_graph_firstVariation
#print axioms t12_12_actual_graph_stationary
#print axioms graphGradient_eq_on_open
#print axioms graphHessian_eq_on_open
#print axioms graphMeanCurvature_eq_on_open
#print axioms graphAreaVariation_eq_on_open
#print axioms t12_12_local_graph_firstVariation
#print axioms t12_12_local_graph_stationary
end Tokuron.CUR
