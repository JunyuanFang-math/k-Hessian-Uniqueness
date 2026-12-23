import Hessian.EstPass
import Hessian.EstOne
import Hessian.TW2LocalGraph

/-! The Hessian measure on the manuscript's viscosity class.
No measure graph or smooth convergence hypothesis is used. -/
open MeasureTheory Set
noncomputable section
namespace Hessian
variable {n k : ℕ} {Ω : Set (Point n)}

theorem euclidean_tests (hk : 1 ≤ k) (hkn : k ≤ n) : EuclideanTests n k := by
  apply tests_of_smooth_pos hk
  by_cases h : k = 1
  · subst k
    exact smooth_tests_one hkn
  exact _root_.TW2.smooth_tests_of_input hk
    (_root_.TW2.tests_of_gap (by omega) hkn (_root_.TW2.gap_step hkn))

namespace TW2

theorem smooth_limit (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω) : SmoothLimit k Ω :=
  smoothLimit_of_tests hk hΩ (euclidean_tests hk hkn)

theorem graph_exists (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω) : GraphExists k Ω :=
  graph_of_smoothLimit hk hkn hΩ (smooth_limit hk hkn hΩ)

theorem measure_theory (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω) :
    MeasureTheoryGoal k Ω :=
  (graph_iff_goal hΩ).mp (graph_exists hk hkn hΩ)

end TW2
end Hessian
