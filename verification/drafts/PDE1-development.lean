import Mathlib
namespace PDE1
-- Preliminary algebraic statements, not kernel-tested.
theorem wave_symbol (a b c : ℝ) :
    (a+c*b)^2-(a-c*b)^2=4*a*b*c := by ring
theorem poisson_denominator (r s : ℝ) :
    1-2*r*s+r^2=(1-r)^2+2*r*(1-s) := by ring
theorem heat_perturbation (ut uxx k eps : ℝ)
    (h : ut-k*uxx=0) : (ut-eps)-k*uxx = -eps := by linarith
#print axioms wave_symbol
#print axioms poisson_denominator
#print axioms heat_perturbation
end PDE1
