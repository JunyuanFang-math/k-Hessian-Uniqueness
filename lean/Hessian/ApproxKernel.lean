import Hessian.Mollification
import Mathlib.Analysis.Matrix.Spectrum

/-! A heat kernel in product coordinates. The parameter is twice the square
root of heat time. The mass is kept explicit throughout. -/
open Matrix MeasureTheory
noncomputable section
namespace Hessian.Approx
variable {n : ℕ}

def q (B : Mat n) (z : Point n) : ℝ := dotProduct z (B⁻¹ *ᵥ z)
def ker (B : Mat n) (s : ℝ) (z : Point n) : ℝ := Real.exp (-(q B z) / s^2) / s^n
def mass (B : Mat n) : ℝ := ∫ z, ker B 1 z
def heat (B : Mat n) (f : Point n → ℝ) (s : ℝ) (x : Point n) : ℝ :=
  ∫ z, ker B 1 z * f (x - s • z)
end Hessian.Approx
