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
      simp [cross] <;> ring
  · convert ((hx' 2).mul (hy' 0)).sub ((hx' 0).mul (hy' 2)) using 1 <;>
      simp [cross] <;> ring
  · convert ((hx' 0).mul (hy' 1)).sub ((hx' 1).mul (hy' 0)) using 1 <;>
      simp [cross] <;> ring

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
  convert hd.deriv using 1
  rw [smul_smul]
  rw [pow_two, add_comm]

-- CUR-P-3.2: differentiating N = JT gives the second Frenet equation.
theorem hasDerivAt_J {T : ℝ → V2} {v : V2} {t : ℝ}
    (h : HasDerivAt T v t) :
    HasDerivAt (fun s => J (T s)) (J v) t := by
  have h' := hasDerivAt_pi.mp h
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [J] using (h' 1).neg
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
  simpa [tangentAngle] using (continuous_primitive_derivative k hk s₀ s).const_add θ₀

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
  apply hI.is_const_of_deriv_eq_zero hconn
  · exact fun t ht => (hzero t ht).differentiableAt.differentiableWithinAt
  · exact fun t ht => (hzero t ht).deriv
  · exact hs
  · exact ht

-- CUR-P-15.8: derivative of an actual Clairaut first integral.
theorem p15_8_clairaut_derivative
    {ρ u v : ℝ → ℝ} {ρ' u' v' v'' t : ℝ}
    (hρ : HasDerivAt ρ ρ' (u t)) (hu : HasDerivAt u u' t)
    (hv : HasDerivAt v v' t) (hv' : HasDerivAt (deriv v) v'' t)
    (hn : ρ (u t) ≠ 0)
    (heq : v'' + 2*(ρ'/ρ (u t))*u'*v' = 0) :
    HasDerivAt (fun s => ρ (u s)^2 * deriv v s) 0 t := by
  have h := (((hρ.comp t hu).pow 2).mul hv')
  convert h using 1
  rw [hv.deriv]
  have hzero := p15_8_conserved_derivative (ρ (u t)) ρ' u' v' v'' hn heq
  simp [Function.comp_def] at *
  nlinarith [hzero]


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
  have h := hmix
  abel_nf at h ⊢
  exact sub_eq_zero.mpr h

def frameConnection
    (Γ : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (b S : Fin 2 → Fin 2 → ℝ) (i : Fin 2) : Mat3 :=
  ![![Γ 0 i 0, Γ 0 i 1, -S 0 i],
    ![Γ 1 i 0, Γ 1 i 1, -S 1 i],
    ![b i 0, b i 1, 0]]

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
      (∑ m : Fin 2, Γ m 1 k * Γ l 0 m - Γ m 0 k * Γ l 1 m) =
    b 1 k * S l 0 - b 0 k * S l 1 := by
  have hh := congrFun (congrFun h l.castSucc) k.castSucc
  fin_cases l <;> fin_cases k <;>
    simp [connectionResidual, frameConnection, matProd, Fin.sum_univ_succ] at hh ⊢ <;>
    nlinarith

-- CUR-T-13.2: lower-left block gives the Codazzi equation.
theorem t13_2_codazzi_coeff
    (Γ dΓ₁ dΓ₂ : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (b db₁ db₂ S dS₁ dS₂ : Fin 2 → Fin 2 → ℝ)
    (h : connectionResidual Γ dΓ₁ dΓ₂ b db₁ db₂ S dS₁ dS₂ = 0)
    (hsym : ∀ m, Γ m 0 1 = Γ m 1 0) (k : Fin 2) :
    db₁ 1 k - (∑ m : Fin 2, Γ m 0 1 * b m k + Γ m 0 k * b 1 m) =
    db₂ 0 k - (∑ m : Fin 2, Γ m 1 0 * b m k + Γ m 1 k * b 0 m) := by
  have hh := congrFun (congrFun h (2 : Fin 3)) k.castSucc
  have h0 := hsym 0
  have h1 := hsym 1
  fin_cases k <;>
    simp [connectionResidual, frameConnection, matProd, Fin.sum_univ_succ] at hh ⊢ <;>
    nlinarith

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
  simp [hk, pow_eq_zero]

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
end Tokuron.CUR
