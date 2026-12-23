import StabilityLinearField
import StabilityTail

/-! Uniform integrability at k=1. Extend the compact-set estimate by
inner regularity before taking complements of compact sets. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
variable {n : ℕ} {Ω : Set (Point n)}

theorem linear_integral (hn : 1 ≤ n) (ho : Hyperconvex 1 Ω)
    {d : ℝ≥0∞} (hd : d ≠ ∞) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, BoundaryClass 1 (hessianMeasure 1) v →
      hessianMeasure 1 v univ ≤ d → ∀ E : Set Ω,
      (∫⁻ x in E, ENNReal.ofReal |(v x).toReal| ∂dx Ω) ≤
        ENNReal.ofReal (ε + C * (dx Ω).real E) := by
  let _ := ho.1.locallyCompactSpace
  let _ := stability_volume_finite ho
  obtain ⟨C,hC,h⟩ := linear_field hn ho hd he
  refine ⟨C,hC,?_⟩
  intro v hv hm E
  let w := fun x => ENNReal.ofReal |(v x).toReal|
  let μ := (dx Ω).withDensity w
  have : IsFiniteMeasureOnCompacts μ := by
    constructor
    intro K hK
    unfold μ
    rw [withDensity_apply _ hK.measurableSet]
    exact (h v hv hm K hK).trans_lt ENNReal.ofReal_lt_top
  let S := toMeasurable (dx Ω) E
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hvol : (dx Ω).real S = (dx Ω).real E := by
    rw [measureReal_def,measureReal_def,measure_toMeasurable]
  apply le_trans (lintegral_mono_set (subset_toMeasurable (dx Ω) E))
  change (∫⁻ x in S, w x ∂dx Ω) ≤ _
  rw [← withDensity_apply w hS,hS.measure_eq_iSup_isCompact μ,← hvol]
  refine iSup_le fun K => iSup_le fun hKS => iSup_le fun hK => ?_
  unfold μ
  rw [withDensity_apply w hK.measurableSet]
  exact (h v hv hm K hK).trans (ENNReal.ofReal_le_ofReal
    (add_le_add_right (mul_le_mul_of_nonneg_left (measureReal_mono hKS) hC) _))

theorem linear_bound (hn : 1 ≤ n) (ho : Hyperconvex 1 Ω) :
    ∀ d : ℝ≥0∞, d ≠ ∞ → ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ v, BoundaryClass 1 (hessianMeasure 1) v → hessianMeasure 1 v univ ≤ d →
      (∫⁻ x, ENNReal.ofReal |(v x).toReal| ∂dx Ω) ≤ C := by
  intro d hd
  obtain ⟨C,_,h⟩ := linear_integral hn ho hd one_pos
  refine ⟨ENNReal.ofReal (1 + C * (dx Ω).real univ),ENNReal.ofReal_ne_top,?_⟩
  intro v hv hm
  simpa only [Measure.restrict_univ] using h v hv hm univ

theorem linear_uniform_integrability (hn : 1 ≤ n) (ho : Hyperconvex 1 Ω)
    {d : ℝ≥0∞} (hd : d ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ E : Set Ω, dx Ω E ≤ δ →
      ∀ v, BoundaryClass 1 (hessianMeasure 1) v → hessianMeasure 1 v univ ≤ d →
      (∫⁻ x in E, ENNReal.ofReal |(v x).toReal| ∂dx Ω) ≤ ε := by
  by_cases he : ε = ∞
  · subst ε
    exact ⟨1,one_pos,fun _ _ _ _ _ => le_top⟩
  have hp := ENNReal.toReal_pos hε.ne' he
  obtain ⟨C,hC,h⟩ := linear_integral hn ho hd (half_pos hp)
  have hc : 0 < C + 1 := by positivity
  refine ⟨ENNReal.ofReal (ε.toReal / 2 / (C+1)), ENNReal.ofReal_pos.mpr (by positivity),?_⟩
  intro E hE v hv hm
  refine (h v hv hm E).trans ((ENNReal.ofReal_le_iff_le_toReal he).mpr ?_)
  have hl : (dx Ω).real E ≤ ε.toReal / 2 / (C+1) := by
    have hδ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
    rwa [ENNReal.toReal_ofReal (by positivity)] at hδ
  have hpos : 0 ≤ (dx Ω).real E := ENNReal.toReal_nonneg
  linarith [(le_div_iff₀ hc).mp hl]

theorem linear_tight (hn : 1 ≤ n) (ho : Hyperconvex 1 Ω) :
    ∀ d : ℝ≥0∞, d ≠ ∞ → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ K : Set Ω, IsCompact K ∧ ∀ v, BoundaryClass 1 (hessianMeasure 1) v →
      hessianMeasure 1 v univ ≤ d →
      (∫⁻ x in Kᶜ, ENNReal.ofReal |(v x).toReal| ∂dx Ω) ≤ ε := by
  intro d hd ε hε
  let _ := ho.1.locallyCompactSpace
  let _ := stability_volume_finite ho
  obtain ⟨δ,hδ,hs⟩ := linear_uniform_integrability hn ho hd hε
  obtain ⟨K,_,hK,hsmall⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (measure_ne_top (dx Ω) univ) hδ.ne'
  rw [show univ \ K = Kᶜ by ext x; simp] at hsmall
  exact ⟨K,hK,hs Kᶜ hsmall.le⟩

end Hessian.Verified
