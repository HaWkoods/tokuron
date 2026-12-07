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
open scoped BigOperators Topology ENNReal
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
  simp [dot, Fin.sum_univ_succ]
  ring

theorem cross_left_orthogonal (x y : V3) : dot (cross x y) x = 0 := by
  rw [dot3]
  simp [cross]
  ring

theorem cross_right_orthogonal (x y : V3) : dot (cross x y) y = 0 := by
  rw [dot3]
  simp [cross]
  ring

theorem lagrange_identity (x y : V3) :
    sqnorm (cross x y) = sqnorm x * sqnorm y - dot x y ^ 2 := by
  unfold sqnorm
  repeat rw [dot3]
  simp [cross]
  ring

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
  IsConvex ℝ I ∧ (interior I).Nonempty ∧
  ∀ t ∈ I, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ContDiffOn ℝ ⊤ γ U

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
  smooth : ∀ t ∈ J, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ContDiffOn ℝ ⊤ toFun U
  invSmooth : ∀ t ∈ I, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ContDiffOn ℝ ⊤ invFun U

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
  ContDiff ℝ ⊤ γ ∧ ∃ P > 0, Function.Periodic γ P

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
  field_simp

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
  smooth : ContDiffOn ℝ ⊤ X U
  rankTwo : ∀ q ∈ U, Function.Injective (fderiv ℝ X q)

def RegularSurface (S : Set V3) : Prop :=
  ∀ p ∈ S, ∃ C : SurfaceChart S, p ∈ C.W

/-! Lecture 7. Tangent space and normal; chart-level linear algebra. -/

-- CUR-D-7.1
def tangentVelocities (S : Set V3) (p : V3) : Set V3 :=
  {v | ∃ (γ : ℝ → V3) (ε : ℝ), 0 < ε ∧
      γ 0 = p ∧ deriv γ 0 = v ∧
      ContDiffOn ℝ ⊤ γ (Ioo (-ε) ε) ∧ MapsTo γ (Ioo (-ε) ε) S}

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
  ∀ C : SurfaceChart S, ContDiffOn ℝ ⊤ (f ∘ C.X) C.U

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
  simp [gram, sqnorm, dot_comm v u]
  ring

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

-- CUR-T-10.4: symmetry from the mixed-partial normal coefficients.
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
  simp [shapeEntries]
  field_simp
  <;> ring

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
end Tokuron.CUR
