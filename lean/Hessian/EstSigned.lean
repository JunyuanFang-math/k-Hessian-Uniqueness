import Hessian.EstTW3Test

open MeasureTheory Set Filter Topology
noncomputable section
namespace Hessian

theorem LocalWeak.tendsto_signed {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {ρ : ℕ → Measure X} {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] (h : LocalWeak ρ μ)
    (hρ : ∀ i, IsFiniteMeasureOnCompacts (ρ i))
    {φ : X → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun i => ∫ x, φ x ∂ρ i) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  let p := fun x => max (φ x) 0
  let q := fun x => max (-φ x) 0
  have hp : Continuous p := hc.max continuous_const
  have hq : Continuous q := hc.neg.max continuous_const
  have hsp : HasCompactSupport p := hs.comp_left (g := fun t => max t 0) (by simp)
  have hsq : HasCompactSupport q := hs.comp_left (g := fun t => max (-t) 0) (by simp)
  have he (ν : Measure X) [IsFiniteMeasureOnCompacts ν] :
      (∫ x, φ x ∂ν) = (∫ x, p x ∂ν) - (∫ x, q x ∂ν) := by
    rw [← integral_sub (hp.integrable_of_hasCompactSupport hsp)
      (hq.integrable_of_hasCompactSupport hsq)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change φ x = max (φ x) 0 - max (-φ x) 0
    rcases le_total (φ x) 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  let _ (i : ℕ) := hρ i
  simp_rw [he]
  exact (h.tendsto_test hρ hp hsp (fun _ => le_max_right _ _)).sub
    (h.tendsto_test hρ hq hsq (fun _ => le_max_right _ _))

end Hessian
