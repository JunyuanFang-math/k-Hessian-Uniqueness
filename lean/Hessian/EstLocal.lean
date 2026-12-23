import Hessian.EstGraph
import Hessian.EstApply

/-! Results on an open subset of ℝⁿ for the Hessian measure selected by
the smooth approximation graph. Only the last section uses a chart. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Hessian
variable {n k : ℕ} {Ω : Set (Point n)}

theorem TW2.target : TW2.Target := fun {_ _ _} hk hkn hΩ => TW2.measure_theory hk hkn hΩ

namespace Verified
variable (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    {u v : FieldOn Ω} {K D : Set Ω}

include hk hkn hΩ in
theorem local_background : Background k Ω (hessianMeasure k) :=
  background_of_graph hk hkn hΩ (hessian_graph hk hkn hΩ)

include hk hkn hΩ in
theorem local_laws : Manuscript.LocalLaws k Ω (hessianMeasure k) ∧
    Boundary.WeightedOrder k Ω (hessianMeasure k) := by
  have B := local_background hk hkn hΩ
  exact Integration.laws hk hkn hΩ B.graph B.locality (B.continuity hΩ)
    (Approx.representatives hk hΩ) B.addition

include hk hkn hΩ in
theorem diagonal_weighted : Locality.TW3 k (D := Ω) (hessianMeasure k) :=
  Locality.weighted_limit hk hkn hΩ (hessian_graph hk hkn hΩ)

include hk hkn hΩ in
theorem branch_locality (hu : Phi k u) (hv : Phi k v) :
    BranchLocality (hessianMeasure k) u v :=
  Locality.branch (local_background hk hkn hΩ).locality hu hv

include hk hkn hΩ in
theorem patch_balance (hu : Phi k u) (hv : Phi k v) (hK : IsCompact K)
    (he : ∀ x ∉ K, u x = v x) (hD : MeasurableSet D) (hKD : K ⊆ D) :
    hessianMeasure k u D = hessianMeasure k v D :=
  Integration.patchBalance hk hkn hΩ (hessian_graph hk hkn hΩ) hu hv hK he hD hKD

include hk hkn hΩ in
theorem patch_weighted (hu : Phi k u) (hv : Phi k v) (huv : u ≤ v)
    (hK : IsCompact K) (he : ∀ x ∉ K, u x = v x)
    (hD : IsOpen D) (hKD : K ⊆ D) (hcl : IsCompact (closure D))
    {ψ : Ω → ℝ} (hc : Continuous ψ) (ht : Phi k (liftField ψ)) :
    (∫ x in D, ψ x ∂hessianMeasure k u) ≤ ∫ x in D, ψ x ∂hessianMeasure k v :=
  Integration.patchWeighted hk hkn hΩ (hessian_graph hk hkn hΩ) hu hv huv hK he hD hKD hcl hc ht

section Chart
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Domain.Inputs ι k}
    (hk₂ : 2 ≤ k) (J : Domain.Chart I Ω)
include hk₂ J

theorem maximum_on_domain (ho : IsOpen Ω) (hu : Phi k u) (hv : Phi k v)
    {ν : Measure Ω} (a : ν ≤ hessianMeasure k u) (b : ν ≤ hessianMeasure k v) :
    ν ≤ hessianMeasure k (u ⊔ v) := by
  have hn := Manuscript.dimension J
  exact maximum_of_graph hk₂ J ho (hessian_graph (by omega) (by omega) ho) hu hv a b

theorem comparison_on_domain (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hu : Phi k u) (hv : Phi k v) (hc : CollarOrder u v)
    (hm : hessianMeasure k v ≤ hessianMeasure k u) : u ≤ v := by
  have hn := Manuscript.dimension J
  exact comparison hk₂ J (local_background (by omega) (by omega) ho) ho hb hu hv hc hm

theorem unique_on_domain (ho : Hyperconvex k Ω)
    (hu : BoundaryClass k (hessianMeasure k) u) (hv : BoundaryClass k (hessianMeasure k) v)
    (he : hessianMeasure k u = hessianMeasure k v) : u = v := by
  have hn := Manuscript.dimension J
  exact unique_of_graph hk₂ J ho (hessian_graph (by omega) (by omega) ho.1) hu hv he

end Chart
end Verified
end Hessian
