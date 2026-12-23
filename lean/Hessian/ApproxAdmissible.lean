import Hessian.ApproxDecreasing
import Hessian.ApproxSmoothPhi
import Hessian.Locality
import Hessian.Restriction

/-! The decreasing sequence on an interior domain, in the precise
viscosity formulation used by the locality argument in Lemma 2.1. -/

open MeasureTheory Set Topology
open scoped ContDiff
noncomputable section

namespace Hessian.TW2
variable {n k : ℕ} {Ω D : Set (Point n)} {u : FieldOn Ω}

/-- Smooth admissible approximation from above on any relatively compact
open subdomain. An initially singular field needs no prior integrability
or measure assignment. -/
theorem admissible_approximation (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    (hu : Phi k u) (hD : IsOpen D) (hc : IsCompact (closure D)) (hi : closure D ⊆ Ω) :
    ∃ v : ℕ → Point n → ℝ, (∀ i, ContDiff ℝ ∞ (v i)) ∧
      (∀ i, ∀ x ∈ D, closedCone k (hessian (v i) x)) ∧
      Locality.Decreases k (fun i (x : D) => ↑(v i x.val))
        (u ∘ inclusion (subset_closure.trans hi)) := by
  let K : Set Ω := Subtype.val ⁻¹' closure D
  have hK : IsCompact K := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rwa [show Subtype.val '' K = closure D from
      image_preimage_eq_of_subset (by rwa [Subtype.range_val])]
  obtain ⟨v,hv,hcone,hdec,hlim⟩ := decreasing_approximation hk hkn hΩ hu K hK
  have ha (i) : ∀ x ∈ D, closedCone k (hessian (v i) x) := fun x hx =>
    hcone i ⟨x, hi (subset_closure hx)⟩ (subset_closure hx)
  refine ⟨v,hv,ha,fun i => Approx.smooth_phi hk hkn hD ((hv i).of_le (by simp)) (ha i),
    fun i => continuous_coe_real_ereal.comp ((hv i).continuous.comp continuous_subtype_val),
    fun i x => EReal.coe_ne_bot _, ?_, ?_⟩
  · intro i j hij x
    exact EReal.coe_le_coe_iff.mpr
      (hdec ⟨x.val,hi (subset_closure x.property)⟩ (subset_closure x.property) hij)
  · intro x
    exact hlim ⟨x.val,hi (subset_closure x.property)⟩ (subset_closure x.property)

theorem decreases_on_patch (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    (hu : Phi k u) {R : Set Ω} (hR : IsCompact R) :
    ∃ a, Locality.Decreases k a (u ∘ Restriction.inc R) := by
  have hsub : closure (Restriction.patch R) ⊆ Subtype.val '' R :=
    closure_minimal (image_mono interior_subset) (hR.image continuous_subtype_val).isClosed
  obtain ⟨v,_,_,ha⟩ := admissible_approximation hk hkn hΩ hu (Restriction.isOpen hΩ R)
    ((hR.image continuous_subtype_val).of_isClosed_subset isClosed_closure hsub)
    (hsub.trans (Subtype.coe_image_subset _ _))
  exact ⟨_,ha⟩

end Hessian.TW2
