import Mathlib

/-!
# CUR: coordinate and differential lemmas (work in progress)
Source: d64c6bcce57a490466b457f89ec46bc18a30abd0
Registry blob: a2b8c12313593242ec687697c2d3c9b0df1fb968

This file is a working draft, not the course submission.
The declarations with `part` or `aux` in their names verify only
the indicated constituent calculation, not the complete source item.
No assertion about successful Lean execution is made.
-/

namespace Tokuron.CUR.Draft

set_option autoImplicit false

structure V3 where
  x : ℝ
  y : ℝ
  z : ℝ

def zero : V3 := ⟨0, 0, 0⟩
def add (u v : V3) : V3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def sub (u v : V3) : V3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def smul (a : ℝ) (v : V3) : V3 := ⟨a * v.x, a * v.y, a * v.z⟩
def dot (u v : V3) : ℝ := u.x*v.x + u.y*v.y + u.z*v.z
def cross (u v : V3) : V3 :=
  ⟨u.y*v.z-u.z*v.y, u.z*v.x-u.x*v.z, u.x*v.y-u.y*v.x⟩
def normSq (v : V3) : ℝ := dot v v
def det3 (u v w : V3) : ℝ := dot (cross u v) w

theorem v3_ext (u v : V3) (hx : u.x = v.x) (hy : u.y = v.y)
    (hz : u.z = v.z) : u = v := by
  cases u
  cases v
  simp_all

theorem dot_symm (u v : V3) : dot u v = dot v u := by
  unfold dot
  ring

theorem dot_add_left (u v w : V3) :
    dot (add u v) w = dot u w + dot v w := by
  simp only [dot, add]
  ring

theorem dot_add_right (u v w : V3) :
    dot u (add v w) = dot u v + dot u w := by
  simp only [dot, add]
  ring

theorem dot_smul_left (a : ℝ) (u v : V3) :
    dot (smul a u) v = a * dot u v := by
  simp only [dot, smul]
  ring

theorem dot_smul_right (a : ℝ) (u v : V3) :
    dot u (smul a v) = a * dot u v := by
  simp only [dot, smul]
  ring

theorem normSq_nonneg (v : V3) : 0 ≤ normSq v := by
  unfold normSq dot
  nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]

theorem normSq_eq_zero_iff (v : V3) : normSq v = 0 ↔ v = zero := by
  constructor
  · intro h
    have h' : v.x*v.x + v.y*v.y + v.z*v.z = 0 := h
    have hx : v.x*v.x = 0 := by
      nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
    have hy : v.y*v.y = 0 := by
      nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
    have hz : v.z*v.z = 0 := by
      nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
    apply v3_ext
    · exact (mul_self_eq_zero.mp hx)
    · exact (mul_self_eq_zero.mp hy)
    · exact (mul_self_eq_zero.mp hz)
  · rintro rfl
    norm_num [normSq, dot, zero]

theorem normSq_pos (v : V3) (h : v ≠ zero) : 0 < normSq v :=
  lt_of_le_of_ne (normSq_nonneg v) (Ne.symm (fun e => h ((normSq_eq_zero_iff v).mp e)))

theorem cross_self (v : V3) : cross v v = zero := by
  apply v3_ext <;> simp [cross, zero]

theorem cross_dot_left (u v : V3) : dot (cross u v) u = 0 := by
  simp only [cross, dot]
  ring

theorem cross_dot_right (u v : V3) : dot (cross u v) v = 0 := by
  simp only [cross, dot]
  ring

theorem lagrange_identity (u v : V3) :
    normSq (cross u v) = normSq u * normSq v - dot u v ^ 2 := by
  simp only [normSq, dot, cross]
  ring

-- CUR-P-1.12: projection eliminates the tangential term of the chain rule.
def normalProjection (v w : V3) : V3 :=
  sub w (smul (dot w v / normSq v) v)

theorem cur_1_12_part (v w : V3) (a b : ℝ) (hv : normSq v ≠ 0) :
    normalProjection v (add (smul a w) (smul b v)) =
      smul a (normalProjection v w) := by
  apply v3_ext <;>
    simp only [normalProjection, sub, smul, add, dot_add_left,
      dot_smul_left, normSq] at * <;>
    field_simp [hv] <;> ring

-- CUR-P-3.7: determinant sign under reversal of a regular parameter.
def det2 (a b c d : ℝ) : ℝ := a*d-b*c

theorem cur_3_7_part (x y u v a b : ℝ) :
    det2 (a*x) (a*y) (a^2*u+b*x) (a^2*v+b*y) =
      a^3 * det2 x y u v := by
  unfold det2
  ring

-- CUR-P-4.2/4.7: numerator transformations from the chain rule.
theorem cur_4_7_cross_part (v w : V3) (a b : ℝ) :
    cross (smul a v) (add (smul (a^2) w) (smul b v)) =
      smul (a^3) (cross v w) := by
  apply v3_ext <;> simp only [cross, smul, add] <;> ring

theorem cur_4_7_det_part (v w z : V3) (a b c : ℝ) :
    det3 (smul a v) (add (smul (a^2) w) (smul b v))
      (add (add (smul (a^3) z) (smul (3*a*b) w)) (smul c v)) =
      a^6 * det3 v w z := by
  simp only [det3, dot, cross, smul, add]
  ring

-- Componentwise derivative. This does not replace the course's interval
-- smoothness and local extension conditions.
def HasVelocity (f : ℝ → V3) (v : V3) (t : ℝ) : Prop :=
  HasDerivAt (fun s => (f s).x) v.x t ∧
  HasDerivAt (fun s => (f s).y) v.y t ∧
  HasDerivAt (fun s => (f s).z) v.z t

theorem hasDerivAt_dot {f g : ℝ → V3} {v w : V3} {t : ℝ}
    (hf : HasVelocity f v t) (hg : HasVelocity g w t) :
    HasDerivAt (fun s => dot (f s) (g s))
      (dot v (g t) + dot (f t) w) t := by
  rcases hf with ⟨hx, hy, hz⟩
  rcases hg with ⟨kx, ky, kz⟩
  have h := ((hx.mul kx).add (hy.mul ky)).add (hz.mul kz)
  convert h using 1 <;> simp only [dot] <;> ring

-- CUR-P-10.2: derivative of a unit normal is perpendicular to it.
theorem unit_normal_derivative_aux {n : ℝ → V3} {dn : V3} {t : ℝ}
    (h : HasVelocity n dn t) (hu : ∀ s, normSq (n s) = 1) :
    dot dn (n t) = 0 := by
  have hd := hasDerivAt_dot h h
  have he : (fun s => dot (n s) (n s)) = fun _ : ℝ => (1 : ℝ) := by
    funext s
    exact hu s
  rw [he] at hd
  have hz := hd.unique (hasDerivAt_const t (1 : ℝ))
  rw [dot_symm (n t) dn] at hz
  linarith

-- CUR-T-10.4: differentiate the two orthogonality relations;
-- symmetry of the mixed derivatives is the genuine source condition.
theorem cur_10_4_part {n e : ℝ → V3} {dn de : V3} {t : ℝ}
    (hn : HasVelocity n dn t) (he : HasVelocity e de t)
    (ho : ∀ s, dot (n s) (e s) = 0) :
    -dot dn (e t) = dot (n t) de := by
  have hd := hasDerivAt_dot hn he
  have hzfun : (fun s => dot (n s) (e s)) = fun _ : ℝ => (0 : ℝ) := by
    funext s
    exact ho s
  rw [hzfun] at hd
  have hz := hd.unique (hasDerivAt_const t (0 : ℝ))
  linarith

-- CUR-P-8.2: coordinate Gram determinant and positive definiteness.
def gramQuad (u v : V3) (a b : ℝ) : ℝ :=
  normSq u * a^2 + 2 * dot u v * a*b + normSq v * b^2

theorem cur_8_2_det (u v : V3) (h : cross u v ≠ zero) :
    0 < normSq u * normSq v - dot u v ^ 2 := by
  rw [← lagrange_identity]
  exact normSq_pos _ h

theorem gramQuad_eq (u v : V3) (a b : ℝ) :
    gramQuad u v a b = normSq (add (smul a u) (smul b v)) := by
  simp only [gramQuad, normSq, dot, add, smul]
  ring

theorem cur_8_2_pos (u v : V3) (a b : ℝ)
    (hi : ∀ c d : ℝ, add (smul c u) (smul d v) = zero → c = 0 ∧ d = 0)
    (hab : ¬ (a = 0 ∧ b = 0)) : 0 < gramQuad u v a b := by
  rw [gramQuad_eq]
  apply normSq_pos
  intro h
  exact hab (hi a b h)

-- CUR-P-7.4: oriented normal numerator under a coordinate change.
theorem cross_change_basis (u v : V3) (a b c d : ℝ) :
    cross (add (smul a u) (smul b v)) (add (smul c u) (smul d v)) =
      smul (a*d-b*c) (cross u v) := by
  apply v3_ext <;> simp only [cross, add, smul] <;> ring

-- CUR-P-8.2: explicit three entries of Jᵀ G J.
theorem cur_8_2_change_basis (u v : V3) (a b c d : ℝ) :
    let p := add (smul a u) (smul b v)
    let q := add (smul c u) (smul d v)
    normSq p = gramQuad u v a b ∧
    dot p q = a*c*normSq u + (a*d+b*c)*dot u v + b*d*normSq v ∧
    normSq q = gramQuad u v c d := by
  dsimp
  refine ⟨(gramQuad_eq u v a b).symm, ?_, (gramQuad_eq u v c d).symm⟩
  simp only [dot, add, smul, normSq]
  ring

-- CUR-P-8.9: area density from the first fundamental form.
theorem cur_8_9 (u v : V3) :
    Real.sqrt (normSq u * normSq v - dot u v ^ 2) =
      Real.sqrt (normSq (cross u v)) := by
  rw [lagrange_identity]

-- CUR-P-11.2: normal component of second-order coordinate change.
theorem cur_11_2_part (n u v x y z : V3) (a b c d : ℝ)
    (hu : dot u n = 0) (hv : dot v n = 0) :
    dot (add (add (smul (a*c) x) (smul (a*d+b*c) y))
      (add (smul (b*d) z) (add (smul a u) (smul b v)))) n =
      a*c*dot x n + (a*d+b*c)*dot y n + b*d*dot z n := by
  simp only [dot_add_left, dot_smul_left, hu, hv, mul_zero, add_zero]

-- CUR-T-12.1: Euler formula in an orthonormal eigenbasis.
theorem cur_12_1_part (e f : V3) (k l θ : ℝ)
    (he : normSq e = 1) (hf : normSq f = 1) (hef : dot e f = 0) :
    dot (add (smul (k * Real.cos θ) e) (smul (l * Real.sin θ) f))
      (add (smul (Real.cos θ) e) (smul (Real.sin θ) f)) =
        k * Real.cos θ ^ 2 + l * Real.sin θ ^ 2 := by
  have hfe : dot f e = 0 := by rw [dot_symm]; exact hef
  change dot e e = 1 at he
  change dot f f = 1 at hf
  simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right,
    he, hf, hef, hfe, mul_zero, mul_one, zero_add, add_zero]
  ring

-- CUR-D-12.2 / CUR-P-12.10: coefficient identities for G⁻¹ B.
def metricDet (E F H : ℝ) : ℝ := E*H-F^2
def secondDet (L N P : ℝ) : ℝ := L*P-N^2

def shape11 (E F H L N P : ℝ) : ℝ := (H*L-F*N)/metricDet E F H
def shape12 (E F H L N P : ℝ) : ℝ := (H*N-F*P)/metricDet E F H
def shape21 (E F H L N P : ℝ) : ℝ := (E*N-F*L)/metricDet E F H
def shape22 (E F H L N P : ℝ) : ℝ := (E*P-F*N)/metricDet E F H

theorem cur_12_10_det (E F H L N P : ℝ) (h : metricDet E F H ≠ 0) :
    shape11 E F H L N P * shape22 E F H L N P -
    shape12 E F H L N P * shape21 E F H L N P =
    secondDet L N P / metricDet E F H := by
  unfold shape11 shape22 shape12 shape21
  field_simp [h]
  unfold metricDet secondDet
  ring

theorem cur_12_10_mean (E F H L N P : ℝ) (h : metricDet E F H ≠ 0) :
    (shape11 E F H L N P + shape22 E F H L N P)/2 =
      (H*L-2*F*N+E*P)/(2*metricDet E F H) := by
  unfold shape11 shape22
  field_simp [h]
  <;> ring

theorem cur_12_10_char_part (E F H L N P λ : ℝ) :
    (L-λ*E)*(P-λ*H)-(N-λ*F)^2 =
      metricDet E F H * λ^2 - (H*L-2*F*N+E*P)*λ + secondDet L N P := by
  unfold metricDet secondDet
  ring

-- CUR-P-12.7: absence of nonzero asymptotic direction when K>0.
theorem cur_12_7_positive_part (k l a b : ℝ)
    (hk : 0 < k*l) (h : k*a^2+l*b^2 = 0) : a = 0 ∧ b = 0 := by
  have h1 : 0 < k ∧ 0 < l ∨ k < 0 ∧ l < 0 := by
    rcases mul_pos_iff.mp hk with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr hneg
  rcases h1 with ⟨hk', hl'⟩ | ⟨hk', hl'⟩
  · have ha := mul_nonneg hk'.le (sq_nonneg a)
    have hb := mul_nonneg hl'.le (sq_nonneg b)
    have hka : k*a^2 = 0 := by linarith
    have hlb : l*b^2 = 0 := by linarith
    have aa : a^2 = 0 := (mul_eq_zero.mp hka).resolve_left (ne_of_gt hk')
    have bb : b^2 = 0 := (mul_eq_zero.mp hlb).resolve_left (ne_of_gt hl')
    constructor <;> first | exact pow_eq_zero aa | exact pow_eq_zero bb
  · have ha := mul_nonpos_of_nonpos_of_nonneg hk'.le (sq_nonneg a)
    have hb := mul_nonpos_of_nonpos_of_nonneg hl'.le (sq_nonneg b)
    have hka : k*a^2 = 0 := by linarith
    have hlb : l*b^2 = 0 := by linarith
    have aa : a^2 = 0 := (mul_eq_zero.mp hka).resolve_left (ne_of_lt hk')
    have bb : b^2 = 0 := (mul_eq_zero.mp hlb).resolve_left (ne_of_lt hl')
    constructor <;> first | exact pow_eq_zero aa | exact pow_eq_zero bb

-- CUR-T-14.1: algebraic contraction of the Gauss equation.
-- This is only its contraction, not a proof of the Gauss equation.
theorem cur_14_1_contraction_aux (E F H L N P r1 r2 : ℝ)
    (h : metricDet E F H ≠ 0)
    (h1 : r1 = (H*(L*P-N^2))/metricDet E F H)
    (h2 : r2 = (-F*(L*P-N^2))/metricDet E F H) :
    E*r1+F*r2 = secondDet L N P := by
  rw [h1, h2]
  field_simp [h]
  unfold metricDet secondDet
  ring

-- CUR-P-14.4: cancellation of the Christoffel-product terms.
theorem cur_14_4_part (hu hv huu hvv : ℝ) :
    -huu-hvv + ((-hu)*hu + hv*hv) - (hv*hv + hu*(-hu)) =
      -(huu+hvv) := by ring

-- CUR-W-14.3: curvature calculation for an arc-length surface of revolution.
theorem cur_14_3_part (ρ ρu ρuu : ℝ) (hρ : ρ ≠ 0) :
    (-(ρu^2+ρ*ρuu)+ρu^2)/(ρ^2) = -ρuu/ρ := by
  field_simp [hρ]
  <;> ring

-- CUR-W-14.5: curvature in stereographic coordinates of the unit sphere.
theorem cur_14_5_part (u v : ℝ) :
    let d := 1+u^2+v^2
    -(d^2/4)*((-2/d+4*u^2/d^2)+(-2/d+4*v^2/d^2)) = 1 := by
  dsimp
  have hd : 1+u^2+v^2 ≠ 0 := by
    positivity
  field_simp [hd]
  <;> ring

-- CUR-P-15.2: the squared speed has derivative zero if acceleration
-- is perpendicular to velocity. Constancy on an interval is separate.
theorem cur_15_2_speed_part {v : ℝ → V3} {a : V3} {t : ℝ}
    (hv : HasVelocity v a t) (ha : dot a (v t) = 0) :
    HasDerivAt (fun s => normSq (v s)) 0 t := by
  have hd := hasDerivAt_dot hv hv
  rw [dot_symm (v t) a, ha, add_zero] at hd
  exact hd

-- CUR-P-15.8: differentiate Clairaut's quantity using the v-equation.
theorem cur_15_8_part {ρ v : ℝ → ℝ} {ρt vt t : ℝ}
    (hr : HasDerivAt ρ ρt t) (hv : HasDerivAt v vt t)
    (h : ρ t * vt + 2*ρt*v t = 0) :
    HasDerivAt (fun s => (ρ s)^2 * v s) 0 t := by
  have hh := (hr.mul hr).mul hv
  have he : (ρt * ρ t + ρ t * ρt) * v t + (ρ t * ρ t) * vt = 0 := by
    linear_combination (ρ t) * h
  rw [he] at hh
  simpa only [pow_two] using hh

theorem cur_15_8_energy_part (ρ u v C : ℝ) (hρ : ρ ≠ 0)
    (hc : ρ^2*v = C) (he : u^2+ρ^2*v^2=1) :
    u^2+C^2/ρ^2=1 := by
  rw [← hc]
  field_simp [hρ]
  linear_combination ρ^2 * he

-- Working-draft axiom checks: these do not constitute complete coverage.
#print axioms cur_1_12_part
#print axioms cur_3_7_part
#print axioms cur_4_7_cross_part
#print axioms cur_4_7_det_part
#print axioms unit_normal_derivative_aux
#print axioms cur_10_4_part
#print axioms cur_8_2_det
#print axioms cur_8_2_pos
#print axioms cross_change_basis
#print axioms cur_8_2_change_basis
#print axioms cur_8_9
#print axioms cur_11_2_part
#print axioms cur_12_1_part
#print axioms cur_12_10_det
#print axioms cur_12_10_mean
#print axioms cur_12_10_char_part
#print axioms cur_12_7_positive_part
#print axioms cur_14_1_contraction_aux
#print axioms cur_14_4_part
#print axioms cur_14_3_part
#print axioms cur_14_5_part
#print axioms cur_15_2_speed_part
#print axioms cur_15_8_part
#print axioms cur_15_8_energy_part

end Tokuron.CUR.Draft
