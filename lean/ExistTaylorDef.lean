import ExistWeakUnitDef

/-! The pointwise approximation used to identify a Hessian measure. -/
open Filter Topology
noncomputable section
namespace Hessian.Verified

/-- Second-order approximation by an admissible solution with density one. -/
def PeanoOne {n : ℕ} (k : ℕ) (u : Point n → ℝ) (x : Point n) : Prop :=
  ∃ p : Point n → ℝ, ContDiff ℝ 2 p ∧
    (∀ y, hessian p y = hessian p x) ∧
    (∀ y, closedCone k (hessian p y) ∧ F k p y = 1) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, |u y - p y| ≤ ε * ‖y - x‖^2

end Hessian.Verified
