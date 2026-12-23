import Hessian.IntegrationLimit

/-! The compact-set bounds imply both formulas of Lemma 2.2 on any
relatively compact open neighborhood of the set of perturbation. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Hessian.IntegrationLimit
variable {n k : ℕ} {Ω : Set (Point n)} {μa μb μψ : Measure Ω}
  (S : Smoothing k Ω) (N : Linearization n k) (hΩ : IsOpen Ω)
  {a b : FieldOn Ω} {K D : Set Ω}

private theorem inner {μ ν : Measure Ω} (hi : μ.InnerRegular)
    (hk : IsCompact K) (hD : MeasurableSet D) (hKD : K ⊆ D)
    (h : ∀ L, IsCompact L → K ⊆ L → L ⊆ D → μ L ≤ ν L) : μ D ≤ ν D := by
  rw [hD.measure_eq_iSup_isCompact μ]
  refine iSup_le fun L => iSup_le fun hLD => iSup_le fun hL => ?_
  have he := union_subset hKD hLD
  exact (measure_mono (subset_union_right (s := K))).trans
    ((h _ (hk.union hL) subset_union_left he).trans (measure_mono he))

include S N hΩ in
/-- (2.3) on a measurable neighborhood, with no finiteness required. -/
theorem patchBalance (ha : HasHessian k a μa) (hb : HasHessian k b μb) (hk : IsCompact K)
    (he : ∀ x ∉ K, a x = b x) (hD : MeasurableSet D) (hKD : K ⊆ D) : μa D = μb D := by
  have h (L : Set Ω) (hl : IsCompact L) (hin : K ⊆ L) : μa L = μb L :=
    balance S N hΩ ha hb L hl (fun x hx => he x (fun hx' => hx (hin hx')))
  exact le_antisymm
    (inner ha.radon.2.1 hk hD hKD fun L hl hin _ => (h L hl hin).le)
    (inner hb.radon.2.1 hk hD hKD fun L hl hin _ => (h L hl hin).ge)

include S N hΩ in
/-- (2.4) on any relatively compact open neighborhood of K. -/
theorem patchWeighted (ha : HasHessian k a μa) (hb : HasHessian k b μb) (hab : a ≤ b)
    (hk : IsCompact K) (he : ∀ x ∉ K, a x = b x)
    (hD : IsOpen D) (hKD : K ⊆ D) (hcl : IsCompact (closure D))
    {ψ : Ω → ℝ} (hc : Continuous ψ) (ht : HasHessian k (liftField ψ) μψ) :
    (∫ x in D, ψ x ∂μa) ≤ ∫ x in D, ψ x ∂μb := by
  let _ := hΩ.locallyCompactSpace
  let _ := ha.radon.1
  let _ := hb.radon.1
  obtain ⟨C,hC⟩ := (hcl.image hc).bddAbove
  let w := fun x => ENNReal.ofReal (C - ψ x)
  have pos (x) (hx : x ∈ D) : 0 ≤ C - ψ x :=
    sub_nonneg.mpr (hC (mem_image_of_mem ψ (subset_closure hx)))
  have hw (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] :
      IsFiniteMeasureOnCompacts (μ.withDensity w) := by
    constructor
    intro L hl
    obtain ⟨c,hc'⟩ := (hl.image ((continuous_const (y := C)).sub hc)).bddAbove
    rw [withDensity_apply _ hl.measurableSet]
    refine lt_of_le_of_lt (setLIntegral_mono (g := fun _ => ENNReal.ofReal c)
      measurable_const (fun x hx => ENNReal.ofReal_le_ofReal (hc' (mem_image_of_mem _ hx)))) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hl.measure_lt_top
  have aux (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ]
      (L : Set Ω) (hm : MeasurableSet L) (hL : L ⊆ D) :
      μ.real L • C - (∫ x in L, ψ x ∂μ) = ((μ.withDensity w) L).toReal := by
    have hn : 0 ≤ᵐ[μ.restrict L] (fun x => C - ψ x) := by
      filter_upwards [ae_restrict_mem hm] with x hx
      exact pos x (hL hx)
    rw [withDensity_apply _ hm]
    unfold w
    rw [← integral_eq_lintegral_of_nonneg_ae hn (continuous_const.sub hc).aestronglyMeasurable,
      integral_sub ((continuous_const.continuousOn.integrableOn_compact hcl).mono_set
        (hL.trans subset_closure)) ((hc.continuousOn.integrableOn_compact hcl).mono_set
        (hL.trans subset_closure)), setIntegral_const]
  let _ := hw μa
  let _ := hw μb
  have hl : μb.withDensity w D ≤ μa.withDensity w D := by
    apply inner inferInstance hk hD.measurableSet hKD
    intro L hL hin hout
    have hmass := balance S N hΩ ha hb L hL (fun x hx => he x (fun hx' => hx (hin hx')))
    have htest := weighted S N hΩ ha hb hab hL
      (fun x hx => he x (fun hx' => hx (hin hx'))) hc ht
    rw [← ENNReal.toReal_le_toReal hL.measure_lt_top.ne hL.measure_lt_top.ne,
      ← aux _ _ hL.measurableSet hout, ← aux _ _ hL.measurableSet hout,
      Measure.real,Measure.real,hmass]
    exact sub_le_sub_left htest _
  have hf : μa.withDensity w D ≠ ∞ :=
    ne_of_lt ((measure_mono (subset_closure (s := D))).trans_lt hcl.measure_lt_top)
  have h := ENNReal.toReal_mono hf hl
  rw [← aux _ D hD.measurableSet Subset.rfl, ← aux _ D hD.measurableSet Subset.rfl,
    Measure.real, Measure.real, patchBalance S N hΩ ha hb hk he hD.measurableSet hKD] at h
  linarith

end Hessian.IntegrationLimit
