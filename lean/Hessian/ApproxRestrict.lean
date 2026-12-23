import Hessian.Restriction

/-! Compatibility of the Hessian measure with restriction to an open patch. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Hessian

variable {n k : ℕ} {Ω : Set (Point n)} {u : FieldOn Ω} {μ : Measure Ω}

namespace Restriction

private theorem lintegral_inc (hΩ : IsOpen Ω) (R : Set Ω) (A : Set (patch R))
    (f : Ω → ℝ≥0∞) :
    (∫⁻ y in A, f (inc R y) ∂dx (patch R)) = ∫⁻ x in inc R '' A, f x ∂dx Ω := by
  have he := (embedding hΩ R).measurableEmbedding
  have hs : inc R '' A ⊆ interior R := by
    rw [← range_inc]
    exact image_subset_range _ _
  have heq : Measure.map (inc R) ((dx (patch R)).restrict A) =
      (dx Ω).restrict (inc R '' A) := by
    have h := he.restrict_map (dx (patch R)) (inc R '' A)
    rw [volume_map hΩ R, Measure.restrict_restrict_of_subset hs,
      preimage_image_eq A he.injective] at h
    exact h.symm
  rw [← he.lintegral_map f, heq]

theorem approximates (hΩ : IsOpen Ω) (R : Set Ω) {v : ℕ → Point n → ℝ}
    (hv : Approximates k u v) : Approximates k (u ∘ inc R) v := by
  have hi := (embedding hΩ R).continuous
  constructor
  · intro K hK
    refine (hv.1 _ (hK.image hi)).congr ?_
    intro i
    exact (lintegral_inc hΩ R K
      (fun x => ENNReal.ofReal |(↑(v i x.val) : EReal).toReal - (u x).toReal|)).symm
  · intro K hK
    filter_upwards [hv.2 _ (hK.image hi)] with i hi'
    exact fun x hx => hi' (inc R x) ⟨x,hx,rfl⟩

private theorem smooth_inc (hΩ : IsOpen Ω) (R : Set Ω) (v : Point n → ℝ)
    {A : Set (patch R)} (hA : MeasurableSet A) :
    smoothMeasure k (patch R) v A = smoothMeasure k Ω v (inc R '' A) := by
  rw [smoothMeasure, smoothMeasure, withDensity_apply _ hA,
    withDensity_apply _ ((embedding hΩ R).measurableEmbedding.measurableSet_image' hA)]
  exact lintegral_inc hΩ R A (fun x => ENNReal.ofReal (F k v x.val))

end Restriction

open Restriction

/-- A common smooth approximating sequence identifies the measure on an open patch. -/
theorem HasHessian.patch_eq (hΩ : IsOpen Ω) (R : Set Ω) (hu : HasHessian k u μ)
    {ν : Measure (Restriction.patch R)} (hv : HasHessian k (u ∘ Restriction.inc R) ν) :
    ν = Measure.comap (Restriction.inc R) μ := by
  let _ := (Restriction.isOpen hΩ R).locallyCompactSpace
  have he := embedding hΩ R
  have hm := he.measurableEmbedding
  obtain ⟨v, happ⟩ := hu.approx
  have hw := hu.weak v happ
  have hr : Radon (Measure.comap (inc R) μ) := by
    let _ := hu.radon.1
    let _ := hu.radon.2.1
    let _ := hu.radon.2.2
    exact ⟨IsFiniteMeasureOnCompacts.comap' μ he.continuous hm,
      Measure.InnerRegular.comap' μ he, Measure.OuterRegular.comap' μ he.continuous hm⟩
  refine (hv.weak v (approximates hΩ R happ)).unique ?_ hv.radon hr
  constructor
  · intro K hK
    simp only [smooth_inc hΩ R _ hK.measurableSet, hm.comap_apply]
    exact hw.1 _ (hK.image he.continuous)
  · intro U hU
    simp only [smooth_inc hΩ R _ hU.measurableSet, hm.comap_apply]
    exact hw.2 _ (he.isOpenMap U hU)

end Hessian
