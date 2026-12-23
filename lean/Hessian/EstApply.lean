import Hessian.EstOrder
import Hessian.EstMeasure
import Hessian.EstAddition
import Hessian.EstClassical
import Hessian.Verified

/-! Construction of the local inputs for the maximum and uniqueness
theorems on the original domain. -/
open MeasureTheory Set
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω}

theorem background_of_graph (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    (hg : ∀ {v}, Phi k v → HasHessian k v (M v)) : Background k Ω M := by
  let _ := hΩ.locallyCompactSpace
  refine ⟨Locality.background_of_patches hk hkn hΩ hg ?_, hg, Addition.addition hk hkn hΩ hg⟩
  intro K hK
  obtain ⟨R,hR,hKR,_⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  have ho := Restriction.isOpen hΩ R
  obtain ⟨N,hN,_⟩ := TW2.measure_theory hk hkn ho
  exact ⟨R,hR,hKR,N,hN,Locality.weighted_limit hk hkn ho hN⟩

theorem background_exists (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω) :
    ∃ M : FieldOn Ω → Measure Ω, Background k Ω M := by
  obtain ⟨M,hg,_⟩ := TW2.measure_theory hk hkn hΩ
  exact ⟨M,background_of_graph hk hkn hΩ hg⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Domain.Inputs ι k}
    {u v : FieldOn Ω} {ν : Measure Ω}

theorem maximum_of_graph (hk : 2 ≤ k) (J : Domain.Chart I Ω) (hΩ : IsOpen Ω)
    (hg : ∀ {v}, Phi k v → HasHessian k v (M v))
    (hu : Phi k u) (hv : Phi k v) (a : ν ≤ M u) (b : ν ≤ M v) : ν ≤ M (u ⊔ v) := by
  have hn := Manuscript.dimension J
  exact maximum hk J (background_of_graph (by omega) (by omega) hΩ hg) hΩ hu hv a b

theorem unique_of_graph (hk : 2 ≤ k) (J : Domain.Chart I Ω) (hΩ : Hyperconvex k Ω)
    (hg : ∀ {v}, Phi k v → HasHessian k v (M v))
    (hu : BoundaryClass k M u) (hv : BoundaryClass k M v) (he : M u = M v) : u = v := by
  have hn := Manuscript.dimension J
  exact unique hk J (background_of_graph (by omega) (by omega) hΩ.1 hg) hΩ hu hv he

end Hessian.Verified
