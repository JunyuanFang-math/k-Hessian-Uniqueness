import ExistNormalized
import ExistPeano
import ExistJets
import ExistTaylor

/-! Existence in Theorem 1.4(ii). The obstacle construction provides
the constant-density ball solutions used in the local mass estimates. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Hessian.Verified

variable {n k : ℕ} {Ω : Set (Point n)}

/-- The weak Dirichlet problem with density one and polynomial boundary values. -/
theorem one_unit (hk : 1 ≤ k) (hkn : k ≤ n) : OneUnit n k := by
  apply Barrier.normalized hk hkn
  intro u C hu hsemi hsub hsuper
  have hD := Barrier.isOpenD n
  have ha := obstacle_phi hk hkn hu hsub hD
  obtain ⟨hd,hgrad⟩ := differentiable_ae_grad hk hkn hu hsemi hsub
  apply taylor_measure hk hkn hD hu ha hsemi
  filter_upwards [ae_restrict_of_ae hgrad,ae_restrict_mem hD.measurableSet] with x hdx hx
  exact peano_at hk hkn hd hdx (hsub x) (hsuper x hx)

/-- Bounded solutions with zero boundary values on the original domain
for smooth nonnegative densities of compact support. -/
theorem smooth_dirichlet (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω) :
    SmoothDirichlet k Ω :=
  smooth_of_one_balls hk hkn ho (one_balls_of_unit hk hkn (one_unit hk hkn))

/-- Theorem 1.4(ii) for any finite nonnegative measure. -/
theorem theorem_1_3_ii (hk : 1 ≤ k) (hkn : k ≤ n) (ho : Hyperconvex k Ω)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃! u, BoundaryClass k (hessianMeasure k) u ∧ hessianMeasure k u = μ :=
  existence_of_smooth hk hkn ho (smooth_dirichlet hk hkn ho) μ

-- Current manuscript number, with the original declaration retained.
alias Paper.theorem_1_4_ii := theorem_1_3_ii

end Hessian.Verified
