import Hessian.RegMix
import Hessian.EstGraph
import Hessian.Mix

/-! The auxiliary measure in Section 4 on an arbitrary negative patch.
The pointwise composition is already admissible, so no additional closure
theorem for local L¹ limits is needed. -/
open MeasureTheory Set
noncomputable section
namespace Hessian.Reg
variable {n k : ℕ} {Ω : Set (Point n)} {u v : FieldOn Ω}

theorem composite_graph (hk : 1 ≤ k) (hkn : k ≤ n) (hΩ : IsOpen Ω)
    (hu : Phi k u) (hv : Phi k v) (su : ∀ x, u x < 0) (sv : ∀ x, v x < 0) :
    HasHessian k (composite u v) (hessianMeasure k (composite u v)) ∧
    ∀ᵐ x ∂dx Ω, composite u v x =
      (Rescaling.mix (fun y => (u y).toReal) (fun y => (v y).toReal) x : EReal) := by
  refine ⟨hessian_graph hk hkn hΩ (composite_phi_on hk hkn hΩ hu hv su sv), ?_⟩
  filter_upwards [(hessian_graph hk hkn hΩ hu).finiteAE,
    (hessian_graph hk hkn hΩ hv).finiteAE] with x hx hy
  rw [composite, ite_eq_right (not_or.mpr ⟨hx,hy⟩)]
  rfl

end Hessian.Reg
