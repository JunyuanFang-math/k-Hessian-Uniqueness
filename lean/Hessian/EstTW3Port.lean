import Hessian.Model
import Mathlib.MeasureTheory.Integral.Layercake

/-! Weighted Portmanteau inequalities. On compact sets a decreasing sequence
of continuous weights can be replaced by any fixed earlier term. On open
sets a continuous limiting weight can be used as a lower bound. -/
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Hessian.LocalWeak
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {ρ : ℕ → Measure X} {μ : Measure X}

private lemma compact_layer [T2Space X] [IsFiniteMeasureOnCompacts μ]
    (h : LocalWeak ρ μ) {f : X → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {K : Set X} (hK : IsCompact K) :
    limsup (fun i => ∫⁻ x in K, ENNReal.ofReal (f x) ∂ρ i) atTop ≤
      ∫⁻ x in K, ENNReal.ofReal (f x) ∂μ := by
  obtain ⟨B,hB,ht⟩ := exists_between (hK.measure_lt_top (μ := μ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((limsup_le_iff).mp (h.1 K hK) B hB)
  obtain ⟨M,hM⟩ := hK.bddAbove_image hf.continuousOn
  let F (i : ℕ) (t : ℝ) := ((ρ (i+N)).restrict K) {x | t ≤ f x}
  have hF (i) : Measurable (F i) := by
    have hanti : Antitone (F i) := fun _ _ hab => measure_mono fun _ hx => hab.trans hx
    exact hanti.measurable
  let g := (Ioc 0 M).indicator (fun _ => B)
  have hg : (∫⁻ t in Ioi 0, g t) ≠ ∞ := by
    unfold g
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,
      setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ht.ne ENNReal.ofReal_ne_top
  have hfg (i) : F i ≤ᵐ[volume.restrict (Ioi 0)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold F g
    rw [Measure.restrict_apply (isClosed_le (continuous_const (y := t)) hf).measurableSet]
    by_cases htm : t ≤ M
    · rw [indicator_of_mem (show t ∈ Ioc 0 M from ⟨ht,htm⟩)]
      exact (measure_mono inter_subset_right).trans (hN _ (Nat.le_add_left N i)).le
    · have he : {x | t ≤ f x} ∩ K = ∅ :=
        eq_empty_of_forall_notMem fun x hx => htm (hx.1.trans (hM ⟨x,hx.2,rfl⟩))
      rw [he, measure_empty]
      exact bot_le
  have hl (ν : Measure X) := lintegral_eq_lintegral_meas_le (ν.restrict K)
    (f := f) (Eventually.of_forall hn) hf.measurable.aemeasurable
  simp_rw [hl]
  rw [← limsup_nat_add _ N]
  apply (limsup_lintegral_le g hF hfg hg).trans
  apply lintegral_mono
  intro t
  have hc := isClosed_le (continuous_const (y := t)) hf
  simp only [F, Measure.restrict_apply hc.measurableSet]
  rw [limsup_nat_add (fun i => ρ i ({x | t ≤ f x} ∩ K)) N]
  exact h.1 _ (hK.inter_left hc)

private lemma open_layer (h : LocalWeak ρ μ)
    {f : X → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {U : Set X} (hU : IsOpen U) :
    (∫⁻ x in U, ENNReal.ofReal (f x) ∂μ) ≤
      liminf (fun i => ∫⁻ x in U, ENNReal.ofReal (f x) ∂ρ i) atTop := by
  let F (i : ℕ) (t : ℝ) := ((ρ i).restrict U) {x | t < f x}
  have hF (i) : Measurable (F i) := by
    have hanti : Antitone (F i) := fun _ _ hab => measure_mono fun _ hx => hab.trans_lt hx
    exact hanti.measurable
  have hl (ν : Measure X) := lintegral_eq_lintegral_meas_lt (ν.restrict U)
    (f := f) (Eventually.of_forall hn) hf.measurable.aemeasurable
  simp_rw [hl]
  refine le_trans ?_ (lintegral_liminf_le (μ := volume.restrict (Ioi 0)) (u := atTop) hF)
  apply lintegral_mono
  intro t
  have ho := isOpen_lt (continuous_const (y := t)) hf
  simp only [Measure.restrict_apply ho.measurableSet]
  exact h.2 _ (ho.inter hU)

omit [MeasurableSpace X] [BorelSpace X] in
private lemma real_weight {a : X → ℝ≥0∞} (ha : Continuous a) (hn : ∀ x, a x ≠ ∞) :
    Continuous (fun x => (a x).toReal) :=
  continuous_iff_continuousAt.mpr fun x => (ENNReal.continuousAt_toReal (hn x)).comp
    ha.continuousAt

theorem decreasing_upper [T2Space X] [IsFiniteMeasureOnCompacts μ]
    (h : LocalWeak ρ μ) {a : ℕ → X → ℝ≥0∞} {f : X → ℝ≥0∞}
    (hc : ∀ i, Continuous (a i)) (hn : ∀ i x, a i x ≠ ∞) (ha : Antitone a)
    (hl : ∀ x, Tendsto (fun i => a i x) atTop (𝓝 (f x))) :
    UpperOnCompacts (fun i => (ρ i).withDensity (a i)) (μ.withDensity f) := by
  intro K hK
  simp_rw [withDensity_apply _ hK.measurableSet]
  have he : f = fun x => ⨅ i, a i x :=
    funext fun x => tendsto_nhds_unique (hl x)
      (tendsto_atTop_iInf (fun _ _ hij => ha hij x))
  have hfin : (∫⁻ x in K, a 0 x ∂μ) ≠ ∞ := by
    obtain ⟨M,hM⟩ := hK.bddAbove_image (real_weight (hc 0) (hn 0)).continuousOn
    refine ne_of_lt ((setLIntegral_mono (g := fun _ => ENNReal.ofReal M) measurable_const
      (fun x hx => ?_)).trans_lt ?_)
    · simpa only [ENNReal.ofReal_toReal (hn 0 x)] using
        ENNReal.ofReal_le_ofReal (hM ⟨x,hx,rfl⟩)
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  rw [he, lintegral_iInf (fun i => (hc i).measurable) ha hfin]
  refine le_iInf fun m => ?_
  have hm := h.compact_layer (real_weight (hc m) (hn m)) (fun _ => ENNReal.toReal_nonneg) hK
  simp only [ENNReal.ofReal_toReal (hn m _)] at hm
  refine (limsup_le_limsup ?_).trans hm
  filter_upwards [eventually_ge_atTop m] with i hi
  exact lintegral_mono (ha hi)

theorem decreasing_lower (h : LocalWeak ρ μ)
    {a : ℕ → X → ℝ≥0∞} {f : X → ℝ≥0∞} (hf : Continuous f) (hn : ∀ x, f x ≠ ∞)
    (ha : ∀ i, f ≤ a i) {U : Set X} (hU : IsOpen U) :
    μ.withDensity f U ≤ liminf (fun i => (ρ i).withDensity (a i) U) atTop := by
  simp_rw [withDensity_apply _ hU.measurableSet]
  have hm := h.open_layer (real_weight hf hn) (fun _ => ENNReal.toReal_nonneg) hU
  simp only [ENNReal.ofReal_toReal (hn _)] at hm
  exact hm.trans (liminf_le_liminf (Eventually.of_forall fun i => lintegral_mono (ha i)))

end Hessian.LocalWeak
