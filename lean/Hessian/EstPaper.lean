import Hessian.EstPhi
import Hessian.EstIdentities
import Hessian.EstContinuous
import Hessian.EstUniformBall

/-! The results of Subsection 2.1 for the viscosity class defined in Subsection 1.1. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Hessian.PaperPhi
variable {n k : ℕ} {Ω : Set (Point n)} {u v : FieldOn Ω}
    {K D : Set Ω} (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)

include hk hkn hΩ

theorem graph (hu : PaperPhi k u) : HasHessian k u (hessianMeasure k u) :=
  hessian_graph hk hkn hΩ ((paperPhi_iff hk hkn hΩ).mp hu)

theorem weak {w : ℕ → FieldOn Ω} (hw : ∀ i, PaperPhi k (w i)) (hu : PaperPhi k u)
    (hl : LocalL1 (dx Ω) w u) {φ : Ω → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun i => ∫ x, φ x ∂hessianMeasure k (w i)) atTop
      (𝓝 (∫ x, φ x ∂hessianMeasure k u)) :=
  Verified.continuous_tests hk hkn hΩ (fun i => (paperPhi_iff hk hkn hΩ).mp (hw i))
    ((paperPhi_iff hk hkn hΩ).mp hu) hl hc hs

theorem addition (hu : PaperPhi k u) (hv : PaperPhi k v) :
    PaperPhi k (u+v) ∧ hessianMeasure k u + hessianMeasure k v ≤ hessianMeasure k (u+v) := by
  simp only [paperPhi_iff hk hkn hΩ] at hu hv ⊢
  exact Verified.addition hk hkn hΩ hu hv

theorem branch (hu : PaperPhi k u) (hv : PaperPhi k v) :
    BranchLocality (hessianMeasure k) u v :=
  Verified.branch_locality hk hkn hΩ ((paperPhi_iff hk hkn hΩ).mp hu)
    ((paperPhi_iff hk hkn hΩ).mp hv)

/-- Inequality (2.2), with no assumptions on the behavior at the common poles. -/
theorem off_poles (hu : PaperPhi k u) (hv : PaperPhi k v)
    {ν : Measure Ω} (h₁ : ν ≤ hessianMeasure k u) (h₂ : ν ≤ hessianMeasure k v) :
    ν.restrict (poles u v)ᶜ ≤ hessianMeasure k (u ⊔ v) :=
  Verified.off_poles hk hkn hΩ ((paperPhi_iff hk hkn hΩ).mp hu)
    ((paperPhi_iff hk hkn hΩ).mp hv) h₁ h₂

theorem balance (hu : PaperPhi k u) (hv : PaperPhi k v) (hK : IsCompact K)
    (he : ∀ x ∉ K, u x = v x) (hD : MeasurableSet D) (hKD : K ⊆ D) :
    hessianMeasure k u D = hessianMeasure k v D :=
  Verified.patch_balance hk hkn hΩ ((paperPhi_iff hk hkn hΩ).mp hu)
    ((paperPhi_iff hk hkn hΩ).mp hv) hK he hD hKD

theorem weighted (hu : PaperPhi k u) (hv : PaperPhi k v) (huv : u ≤ v)
    (hK : IsCompact K) (he : ∀ x ∉ K, u x = v x)
    (hD : IsOpen D) (hKD : K ⊆ D) (hcl : IsCompact (closure D))
    {ψ : Ω → ℝ} (hc : Continuous ψ) (ht : PaperPhi k (liftField ψ)) :
    (∫ x in D, ψ x ∂hessianMeasure k u) ≤ ∫ x in D, ψ x ∂hessianMeasure k v :=
  Verified.patch_weighted hk hkn hΩ ((paperPhi_iff hk hkn hΩ).mp hu)
    ((paperPhi_iff hk hkn hΩ).mp hv) huv hK he hD hKD hcl hc
    ((paperPhi_iff hk hkn hΩ).mp ht)

end Hessian.PaperPhi
