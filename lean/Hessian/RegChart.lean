import Hessian.EstTransfer
import Hessian.RegSubmean
import Hessian.Locality
import Hessian.ApproxOrder

/-! Transfer of the local integrability and order of a viscosity representative
on the whole space to Euclidean coordinates. -/
open MeasureTheory Set
noncomputable section
namespace Hessian.Reg
open TW2Bridge

/-- Chart from Euclidean space to the entire coordinate domain. -/
def whole (n : ℕ) : TW2.Space n ≃ₜ (univ : Set (Point n)) :=
  (coord n).toHomeomorph.trans (Homeomorph.Set.univ (Point n)).symm

theorem whole_apply (n : ℕ) (x : TW2.Space n) :
    whole n x = ⟨coord n x, mem_univ _⟩ := rfl

theorem whole_volume (n : ℕ) :
    MeasurePreserving (whole n) volume (dx univ) := by
  have h := measurePreserving_subtype_coe (μa := volume)
    (show MeasurableSet (univ : Set (Point n)) from MeasurableSet.univ)
  rw [Measure.restrict_univ] at h
  exact (MeasurePreserving.symm (Homeomorph.Set.univ (Point n)).toMeasurableEquiv
    (μa := dx univ) (μb := volume) h).comp (coord_volume n)

variable {n k : ℕ} {u : FieldOn (univ : Set (Point n))} {f : TW2.Space n → ℝ}

theorem integrable (hk : 1 ≤ k) (hu : Phi k u)
    (hf : ∀ᵐ x ∂volume, u (whole n x) = (f x : EReal)) :
    LocallyIntegrable f volume := by
  have h : LocallyIntegrable ((fun z => (u z).toReal) ∘ whole n) volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    apply ((whole_volume n).integrableOn_image (whole n).measurableEmbedding).mp
    exact (Approx.local_integrability hk isOpen_univ hu).2 _ (hK.image (whole n).continuous)
  apply h.congr
  filter_upwards [hf] with x hx
  simp only [Function.comp_apply, hx, EReal.toReal_coe]

theorem nonpos (hk : 1 ≤ k) (hu : Phi k u)
    (hf : ∀ᵐ x ∂volume, u (whole n x) = (f x : EReal))
    (hn : ∀ᵐ x ∂volume, f x < 0) : ∀ x, u x ≤ 0 := by
  refine Approx.representatives hk isOpen_univ hu (Locality.zero_admissible isOpen_univ) ?_
  rw [← (whole_volume n).map_eq, (whole n).measurableEmbedding.ae_map_iff]
  filter_upwards [hf, hn] with x hx hneg
  rw [hx]
  exact EReal.coe_nonpos.mpr hneg.le

end Hessian.Reg
