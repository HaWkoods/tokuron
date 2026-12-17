import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/- Development only, Mathlib v4.36.0. The integral, Schwartz map and L² types
   are intentionally distinct. The lecture also treats results beyond these cases. -/
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap Convolution ComplexInnerProductSpace

noncomputable section
namespace Tokuron.FOU

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem sameRepresentative {f g : E → ℂ} (h : f =ᵐ[volume] g) :
    𝓕 f = 𝓕 g := funext (Real.fourier_congr_ae h)

theorem bound (f : E → ℂ) (_hf : Integrable f) (ξ : E) :
    ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ := Real.norm_fourier_le_integral_norm f ξ

theorem vanishing (f : ℝ → ℂ) (_hf : Integrable f) :
    Tendsto (𝓕 f) (cocompact ℝ) (𝓝 0) := Real.zero_at_infty_fourier f

theorem convolution {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : E) :
    𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) ξ = 𝓕 f ξ * 𝓕 g ξ :=
  Real.fourier_mul_convolution_eq hf hg ξ

theorem moment {f : ℝ → ℂ} (hf : Integrable f)
    (hx : Integrable (fun x : ℝ ↦ x • f x)) :
    deriv (𝓕 f) = 𝓕 (fun x : ℝ ↦ (-2 * Real.pi * Complex.I * x) • f x) :=
  Real.deriv_fourier hf hx

theorem derivative {f : ℝ → ℂ} (hf : Integrable f)
    (hd : Differentiable ℝ f) (hi : Integrable (deriv f)) :
    𝓕 (deriv f) = fun (x : ℝ) ↦ (2 * Real.pi * Complex.I * x) • (𝓕 f x) :=
  Real.fourier_deriv hf hd hi

theorem gaussian {a : ℝ} (ha : 0 < a) :
    (𝓕 fun x : ℝ ↦ Complex.exp (-Real.pi * (a : ℂ) * x ^ 2)) =
    fun t : ℝ ↦ 1 / (a : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-Real.pi / (a : ℂ) * t ^ 2) :=
  fourier_gaussian_pi (b := (a : ℂ)) (by simpa using ha)

theorem inversionAt {f : E → ℂ} (hf : Integrable f) (hhat : Integrable (𝓕 f))
    {x : E} (hx : ContinuousAt f x) : 𝓕⁻ (𝓕 f) x = f x :=
  hf.fourierInv_fourier_eq hhat hx

theorem continuousUniqueness {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hcf : Continuous f) (hcg : Continuous g) (hi : Integrable (𝓕 f))
    (h : 𝓕 f = 𝓕 g) : f = g := by
  have hj : Integrable (𝓕 g) := h ▸ hi
  calc
    f = 𝓕⁻ (𝓕 f) := (hcf.fourierInv_fourier_eq hf hi).symm
    _ = 𝓕⁻ (𝓕 g) := by rw [h]
    _ = g := hcg.fourierInv_fourier_eq hg hj

theorem bridge (f : 𝓢(E, ℂ)) : 𝓕 (f.toLp 2) = (𝓕 f).toLp 2 :=
  SchwartzMap.toLp_fourier_eq f

theorem preservation (f g : Lp (α := E) ℂ 2 volume) :
    ⟪𝓕 f, 𝓕 g⟫ = ⟪f, g⟫ := Lp.inner_fourier_eq f g

theorem errorIdentity (f g : Lp (α := E) ℂ 2 volume) :
    ‖𝓕 f - 𝓕 g‖ = ‖f - g‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact (Lp.fourierTransformₗᵢ E ℂ).isometry.dist_eq f g

theorem ontoL2 (g : Lp (α := E) ℂ 2 volume) :
    ∃ f : Lp (α := E) ℂ 2 volume, 𝓕 f = g :=
  (Lp.fourierTransformₗᵢ E ℂ).surjective g

theorem theta {a : ℝ} (ha : 0 < a) :
    (∑' n : ℤ, Real.exp (-Real.pi * a * (n : ℝ) ^ 2)) =
      (1 : ℝ) / a ^ (1 / 2 : ℝ) *
        (∑' n : ℤ, Real.exp (-Real.pi / a * (n : ℝ) ^ 2)) :=
  Real.tsum_exp_neg_mul_int_sq ha

/- Second draft. These statements keep the hypotheses on pointwise values,
   equivalence classes, and periodization separate. -/
theorem orthogonalChange (A : E ≃ₗᵢ[ℝ] E) (f : E → ℂ) (_hf : Integrable f) (ξ : E) :
    𝓕 (f ∘ A) ξ = 𝓕 f (A ξ) :=
  Real.fourier_comp_linearIsometry A f ξ

theorem doubleAt {f : E → ℂ} (hf : Integrable f) (hi : Integrable (𝓕 f))
    {x : E} (hx : ContinuousAt f (-x)) : 𝓕 (𝓕 f) x = f (-x) := by
  have h := inversionAt hf hi hx
  rw [Real.fourierInv_eq_fourier_neg, neg_neg] at h
  exact h

theorem inverseBridge (f : 𝓢(E, ℂ)) : 𝓕⁻ (f.toLp 2) = (𝓕⁻ f).toLp 2 :=
  SchwartzMap.toLp_fourierInv_eq f

theorem inverseError (g h : Lp (α := E) ℂ 2 volume) :
    ‖𝓕⁻ g - 𝓕⁻ h‖ = ‖g - h‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact (Lp.fourierTransformₗᵢ E ℂ).symm.isometry.dist_eq g h

theorem recoveryError (f g : Lp (α := E) ℂ 2 volume) :
    ‖𝓕⁻ g - f‖ = ‖g - 𝓕 f‖ := by
  have h : 𝓕⁻ (𝓕 f) = f := (Lp.fourierTransformₗᵢ E ℂ).symm_apply_apply f
  simpa only [h] using inverseError g (𝓕 f)

theorem poisson (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ∑' n : ℤ, f (x + n) = ∑' n : ℤ, 𝓕 f n * fourier n (x : UnitAddCircle) :=
  SchwartzMap.tsum_eq_tsum_fourier f x

end Tokuron.FOU

#print axioms Tokuron.FOU.sameRepresentative
#print axioms Tokuron.FOU.bound
#print axioms Tokuron.FOU.vanishing
#print axioms Tokuron.FOU.convolution
#print axioms Tokuron.FOU.moment
#print axioms Tokuron.FOU.derivative
#print axioms Tokuron.FOU.gaussian
#print axioms Tokuron.FOU.inversionAt
#print axioms Tokuron.FOU.continuousUniqueness
#print axioms Tokuron.FOU.bridge
#print axioms Tokuron.FOU.preservation
#print axioms Tokuron.FOU.errorIdentity
#print axioms Tokuron.FOU.ontoL2
#print axioms Tokuron.FOU.theta
#print axioms Tokuron.FOU.orthogonalChange
#print axioms Tokuron.FOU.doubleAt
#print axioms Tokuron.FOU.inverseBridge
#print axioms Tokuron.FOU.inverseError
#print axioms Tokuron.FOU.recoveryError
#print axioms Tokuron.FOU.poisson
