import Hessian.ApproxAdmissible
import Hessian.ApproxRestrict
import Hessian.ApproxOpen

/-! Applying local approximation to the locality input of the manuscript.
On a system of interior neighborhoods only the Hessian graph and the
weighted convergence law from Hessian measures III are required. -/
open MeasureTheory Set
noncomputable section
namespace Hessian.Locality
variable {n k : ℕ} {Ω : Set (Point n)} {M : FieldOn Ω → Measure Ω}

/-- It suffices to have the graph and the diagonal weighted limit on
interior patches covering each compact set. -/
def PatchMeasures (k : ℕ) (Ω : Set (Point n)) : Prop :=
  ∀ K : Set Ω, IsCompact K →
    ∃ R : Set Ω, IsCompact R ∧ K ⊆ interior R ∧
      ∃ N : FieldOn (Restriction.patch R) → Measure (Restriction.patch R),
        (∀ {f}, Phi k f → HasHessian k f (N f)) ∧ TW3 k N

theorem background_of_patches (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    (hg : ∀ {u}, Phi k u → HasHessian k u (M u)) (hp : PatchMeasures k Ω) :
    Background k Ω M := by
  refine ⟨fun hu => (hg hu).radon, ?_⟩
  intro K hK
  obtain ⟨R,hR,hKR,N,hN,ht⟩ := hp K hK
  have ho := Restriction.isOpen hΩ R
  refine ⟨_,Restriction.patch_subset R,N,ho,?_,fun hf => (hN hf).radon,
    Approx.open_local hkn ho hN,ht,?_⟩
  · change K ⊆ range (Restriction.inc R)
    rwa [Restriction.range_inc]
  · intro f hf
    have hr := Restriction.admissible hΩ R hf
    exact ⟨hr, HasHessian.patch_eq hΩ R (hg hf) (hN hr),
      TW2.decreases_on_patch hk hkn hΩ hf hR⟩

end Hessian.Locality
