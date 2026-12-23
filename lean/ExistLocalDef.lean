import Stability

open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Verified
variable {n : ℕ}

/-- Local Dirichlet solvability for strictly positive smooth densities and
smooth boundary data, expressed in terms of the Hessian measure. -/
def PositiveDirichlet (k : ℕ) (D : Set (Point n)) : Prop :=
  ∀ f g : Point n → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → (∀ z, 0 < f z) →
    ∃ p : D → ℝ, Continuous p ∧ Phi k (liftField p) ∧
      hessianMeasure k (liftField p) = (dx D).withDensity (fun x => ENNReal.ofReal (f x.val)) ∧
      Tendsto (fun y => p y - g y.val) (cocompact D) (𝓝 0)

end Hessian.Verified
