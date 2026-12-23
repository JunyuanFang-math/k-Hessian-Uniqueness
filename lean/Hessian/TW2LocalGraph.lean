import Hessian.TW2Interleave
import Hessian.TW2Transport
import Hessian.ApproxCone
import Hessian.TW2Graph

/-! Applications of the arguments from Hessian measures II to the manuscript.
The assumptions in the equivalences are stated using the original fields,
measures and approximations of Hessian.Model. -/
open MeasureTheory Set
noncomputable section
namespace Hessian
variable {n k : ℕ} {Ω : Set (Point n)}

namespace TW2

/-- On an open set, continuity of the measure on the full class follows
from the existence of the smooth approximation graph. -/
theorem graph_iff_goal (hΩ : IsOpen Ω) : GraphExists k Ω ↔ MeasureTheoryGoal k Ω := by
  classical
  constructor
  · intro H
    let M : FieldOn Ω → Measure Ω := fun u =>
      if h : Phi k u then Classical.choose (H h) else 0
    have graph {u : FieldOn Ω} (hu : Phi k u) : HasHessian k u (M u) := by
      simpa only [M, dite_eq_left hu] using Classical.choose_spec (H hu)
    exact ⟨M, graph, fun hv hu hl =>
      HasHessian.localWeak hΩ (fun i => graph (hv i)) (graph hu) hl⟩
  · rintro ⟨M, hM, _⟩ u hu
    exact ⟨M u, hM hu⟩

/-- The two parts of the local measure theorem. In SmoothLimit
the limiting measure may initially depend on the approximating sequence. -/
theorem goal_iff (hΩ : IsOpen Ω) :
    MeasureTheoryGoal k Ω ↔ Approximation k Ω ∧ SmoothLimit k Ω := by
  rw [← graph_iff_goal hΩ]
  constructor
  · intro H
    constructor
    · intro u hu
      obtain ⟨_, h⟩ := H hu
      exact ⟨h.finiteAE, h.integrable, h.approx⟩
    · intro u hu w hw
      obtain ⟨μ, h⟩ := H hu
      exact ⟨μ, h.radon, h.weak w hw⟩
  · exact fun h => smoothLimit_to_graph hΩ h.1 h.2

/-- The sequence-wise Radon limit is the only outstanding assertion in
the local measure theorem. The approximation half is proved from Phi. -/
theorem goal_iff_smoothLimit (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω) :
    MeasureTheoryGoal k Ω ↔ SmoothLimit k Ω := by
  rw [goal_iff hΩ]
  exact ⟨And.right, fun hs => ⟨approximation hk hkn hΩ,hs⟩⟩

theorem graph_of_smoothLimit (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    (hs : SmoothLimit k Ω) : GraphExists k Ω :=
  smoothLimit_to_graph hΩ (approximation hk hkn hΩ) hs

end TW2

end Hessian
