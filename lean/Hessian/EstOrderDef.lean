import Hessian.Locality

/-! Mixed weight comparison between two terms of a decreasing approximation. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Hessian.Locality
variable {n : ℕ} {D : Set (Point n)}

def WeightedOrder (k : ℕ) (N : FieldOn D → Measure D) : Prop :=
  ∀ {a b : ℕ → FieldOn D} {f g : FieldOn D}, Phi k f → Phi k g →
    Decreases k a f → Decreases k b g → (∀ x, 0 ≤ f x) →
    ∀ χ : Point n → ℝ, ContDiff ℝ 2 χ → HasCompactSupport χ → tsupport χ ⊆ D →
    ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ l : ℕ, i ≤ l →
      (∫ x : D, (χ x.val)^2 * ((a i x).toReal + δ * (a i x).toReal ^ 2) ∂N (b l)) ≤
      (∫ x : D, (χ x.val)^2 * ((a i x).toReal + δ * (a i x).toReal ^ 2) ∂N (b i)) + ε

end Hessian.Locality
