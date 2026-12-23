import ExistPolyUnit

/-! Solvability for polynomial traces in the Hessian measure sense. -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace Hessian.Verified

/-- Unit right hand side on every Euclidean ball. -/
def OneBalls (n k : ℕ) : Prop :=
  ∀ (a : TW2.Space n) (r : ℝ), 0 < r →
    let D := TW2Bridge.coord n '' ball a r
    ∀ g : Point n → ℝ, ∀ l : ℕ, g ∈ Poisson.P n l →
      ∃ p : D → ℝ, Continuous p ∧ Phi k (liftField p) ∧
        hessianMeasure k (liftField p) = dx D ∧
        Tendsto (fun y => p y - g y.val) (cocompact D) (𝓝 0)

/-- Unit right hand side on the unit ball. -/
def OneUnit (n k : ℕ) : Prop :=
  let D := TW2Bridge.coord n '' ball 0 1
  ∀ g : Point n → ℝ, ∀ l : ℕ, g ∈ Poisson.P n l →
    ∃ p : D → ℝ, Continuous p ∧ Phi k (liftField p) ∧
      hessianMeasure k (liftField p) = dx D ∧
      Tendsto (fun y => p y - g y.val) (cocompact D) (𝓝 0)

/-- A positive polynomial density on the closed unit ball. -/
def WeakPolynomialUnit (n k : ℕ) : Prop :=
  let D := TW2Bridge.coord n '' ball 0 1
  ∀ f g : Point n → ℝ, ∀ m l : ℕ, f ∈ Poisson.P n m → g ∈ Poisson.P n l →
    (∀ x ∈ closure D, 0 < f x) →
      ∃ p : D → ℝ, Continuous p ∧ Phi k (liftField p) ∧
        hessianMeasure k (liftField p) = dataMeasure D f ∧
        Tendsto (fun y => p y - g y.val) (cocompact D) (𝓝 0)

end Hessian.Verified
