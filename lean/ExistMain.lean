import ExistSmooth
import ExistBall
import ExistLocal

/-! Theorem 1.4(ii) from the smooth Dirichlet theorem on balls. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Hessian.Verified
open Restriction
variable {n k : ℕ} {Ω : Set (Point n)}

theorem patch_of_positive (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (h : ∀ x : Ω, ∃ R : Set Ω, x ∈ R ∧ IsOpen R ∧ IsCompact (closure R) ∧
      PositiveDirichlet k (patch R)) : PatchDirichlet k Ω := by
  intro x
  obtain ⟨R,hx,hr,hc,hp⟩ := h x
  exact ⟨R,hx,hr,hc,continuous_trace hk hkn ho R hr hc hp⟩

theorem smooth_data (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (h : SmoothBalls n k) : SmoothDirichlet k Ω :=
  smooth_of_local hk hkn ho (patch_of_positive hk hkn ho (smooth_balls_local hk hkn ho h))

theorem existence_1_3_of_smooth_balls (hk : 1 ≤ k) (hkn : k ≤ n)
    (ho : Hyperconvex k Ω) (h : SmoothBalls n k) (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃! u, BoundaryClass k (hessianMeasure k) u ∧ hessianMeasure k u = μ :=
  existence_of_smooth hk hkn ho (smooth_data hk hkn ho h) μ

end Hessian.Verified
