import Hessian.EstMeasure

open MeasureTheory Set
noncomputable section
namespace Hessian
variable {n k : ℕ} {Ω : Set (Point n)}

/-- The value on a field with no Hessian graph is immaterial. -/
def hessianMeasure (k : ℕ) (u : FieldOn Ω) : Measure Ω := by
  classical
  exact if h : ∃ μ, HasHessian k u μ then Classical.choose h else 0

theorem hessian_graph (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    {u : FieldOn Ω} (hu : Phi k u) : HasHessian k u (hessianMeasure k u) := by
  obtain h := TW2.graph_exists hk hkn hΩ hu
  unfold hessianMeasure
  rw [dite_eq_left h]
  exact Classical.choose_spec h

end Hessian
