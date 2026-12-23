import Hessian.Boundary

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Manuscript
variable {n : ℕ}

/-- Laws on Ω. The last two are the measure inequality for addition and
the integration-by-parts identity for compact perturbations. -/
structure LocalLaws (k : ℕ) (Ω : Set (Point n)) (M : FieldOn Ω → Measure Ω) : Prop where
  locality : Locality.Background k Ω M
  graph : ∀ {u}, Phi k u → HasHessian k u (M u)
  continuity : ∀ {v : ℕ → FieldOn Ω} {u}, (∀ i, Phi k (v i)) → Phi k u →
    LocalL1 (dx Ω) v u → LocalWeak (fun i => M (v i)) (M u)
  reps : ∀ {u v}, Phi k u → Phi k v → (∀ᵐ x ∂dx Ω, u x ≤ v x) → u ≤ v
  addition : ∀ {u : FieldOn Ω} {z : Ω → ℝ}, Phi k u → Phi k (liftField z) →
    ∀ t : ℝ, 0 < t → Phi k (perturb u t z) ∧
    M u + (ENNReal.ofReal t ^ k) • M (liftField z) ≤ M (perturb u t z)
  balance : ∀ {u v}, Phi k u → Phi k v → ∀ K, IsCompact K →
    (∀ x ∉ K, u x = v x) → M u K = M v K

end Hessian.Manuscript
