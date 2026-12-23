import Hessian.TW2LocalGraph
import Hessian.Verified

open MeasureTheory Set
noncomputable section
namespace Hessian
variable {n k : ℕ} {Ω : Set (Point n)}

namespace Verified
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Domain.Inputs ι k}
    {M : FieldOn Ω → Measure Ω}

/-- Alternative application when the viscosity-to-submean implication is
available. No separate pointwise order or continuity hypothesis is needed. -/
theorem unique_of_submean (hk : 2 ≤ k) (J : Domain.Chart I Ω)
    (hΩ : Hyperconvex k Ω) (hs : TW2Bridge.SubmeanOn k Ω)
    (hl : Locality.Background k Ω M)
    (hg : ∀ {u}, Phi k u → HasHessian k u (M u))
    (ha : ∀ {u : FieldOn Ω} {z : Ω → ℝ}, Phi k u → Phi k (liftField z) →
      ∀ t : ℝ, 0 < t → Phi k (perturb u t z) ∧
      M u + (ENNReal.ofReal t ^ k) • M (liftField z) ≤ M (perturb u t z))
    {u v : FieldOn Ω} (hu : BoundaryClass k M u) (hv : BoundaryClass k M v)
    (he : M u = M v) : u = v := by
    obtain ⟨L,W⟩ := inputs_of_reps hk J ⟨hl,hg,ha⟩ hΩ.1
      (TW2Bridge.representatives (by omega) hΩ.1 hs)
    exact Manuscript.unique hk J L W hΩ hu hv he

end Verified
end Hessian
