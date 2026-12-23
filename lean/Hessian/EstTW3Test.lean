import Hessian.EstTW3Port

/-! Passage to the limit for fixed continuous nonnegative tests. -/
open Set MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.LocalWeak

theorem tendsto_test {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {ρ : ℕ → Measure X} {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] (h : LocalWeak ρ μ)
    (hρ : ∀ i, IsFiniteMeasureOnCompacts (ρ i))
    {φ : X → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x) :
    Tendsto (fun i => ∫ x, φ x ∂ρ i) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  let ψ (x : X) := ENNReal.ofReal (φ x)
  have hψ : Continuous ψ := ENNReal.continuous_ofReal.comp hc
  have ht (ν : Measure X) [IsFiniteMeasureOnCompacts ν] :
      ν.withDensity ψ univ = ENNReal.ofReal (∫ x, φ x ∂ν) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hs)
      (Eventually.of_forall hn)).symm
  have hK (ν : Measure X) : ν.withDensity ψ (tsupport φ) = ν.withDensity ψ univ := by
    rw [withDensity_apply _ (isClosed_tsupport φ).measurableSet,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_indicator (isClosed_tsupport φ).measurableSet]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      simp only [ψ, image_eq_zero_of_notMem_tsupport hx, ENNReal.ofReal_zero]
  have hlow := h.decreasing_lower (a := fun _ => ψ) hψ
    (fun _ => ENNReal.ofReal_ne_top) (fun _ => le_rfl) isOpen_univ
  have hhigh := h.decreasing_upper (a := fun _ => ψ) (f := ψ) (fun _ => hψ)
    (fun _ _ => ENNReal.ofReal_ne_top) (fun _ _ _ => le_rfl)
    (fun _ => tendsto_const_nhds) _ hs.isCompact
  simp_rw [hK] at hhigh
  have hlim := tendsto_of_le_liminf_of_limsup_le hlow hhigh
  let _ (i : ℕ) := hρ i
  simp_rw [ht] at hlim
  have he (ν : Measure X) := ENNReal.toReal_ofReal
    (show 0 ≤ ∫ x, φ x ∂ν from integral_nonneg hn)
  simpa only [Function.comp_def, he] using
    (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hlim

end Hessian.LocalWeak
