import Hessian.TW2Bridge
import Hessian.TW2Order

/-! Transfer the order of representatives to fields on an open set.
The implication from viscosity tests to ellipsoid means remains explicit. -/

open Set MeasureTheory
noncomputable section
namespace Hessian.TW2Bridge
variable {n k : ℕ} {Ω : Set (Point n)}

/-- Values outside the open set never enter a submean inequality on the set. -/
def extend (u : FieldOn Ω) : Point n → EReal :=
  Function.extend Subtype.val u (fun _ => 0)

@[simp] theorem extend_val (u : FieldOn Ω) (x : Ω) : extend u x.val = u x :=
  Subtype.val_injective.extend_apply _ _ _

/-- Only the forward implication for the submean definition is needed for order. -/
def SubmeanOn (k : ℕ) (Ω : Set (Point n)) : Prop :=
  ∀ {u : FieldOn Ω}, Phi k u → TW2.KConvex k (coord n ⁻¹' Ω) (extend u ∘ coord n)

theorem representatives (hk : 1 ≤ k) (hΩ : IsOpen Ω) (H : SubmeanOn k Ω)
    {u v : FieldOn Ω} (hu : Phi k u) (hv : Phi k v)
    (hle : ∀ᵐ x ∂dx Ω, u x ≤ v x) : u ≤ v := by
  have ha : ∀ᵐ x ∂volume.restrict Ω, extend u x ≤ extend v x := by
    rw [ae_restrict_iff_subtype hΩ.measurableSet]
    simpa only [extend_val, dx] using hle
  have hb := ((coord_volume n).restrict_preimage hΩ.measurableSet).quasiMeasurePreserving.ae ha
  have ho := TW2.KConvex.le_of_ae hk (hΩ.preimage (coord n).continuous) (H hu) (H hv) hb
  intro x
  have hx : (coord n).symm x.val ∈ coord n ⁻¹' Ω := by simp
  simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, extend_val] using
    ho _ hx

end Hessian.TW2Bridge
