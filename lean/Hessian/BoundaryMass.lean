import Hessian.Capacity

/-! The limiting mass inequality in Lemma 5.1. Only the upper sequence
needs a uniform bound on its total mass. -/
open Filter Topology Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Hessian.BoundaryMass

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [BorelSpace X]
    {a b : ℕ → Measure X} {μ ν : Measure X}

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] in
theorem test_bound (σ : Measure X) {U : Set X} (hU : MeasurableSet U)
    {w : X → ℝ≥0∞} (hw : ∀ x ∈ U, w x = 1) : σ U ≤ ∫⁻ x, w x ∂σ := by
  rw [← setLIntegral_one, ← lintegral_indicator hU]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, hw x hx]
  · rw [indicator_of_notMem hx]
    exact zero_le

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] in
theorem tail_bound (σ : Measure X) {w : X → ℝ≥0∞} (hw : ∀ x, w x ≤ 1)
    {δ C : ℝ≥0∞} (hs : MeasurableSet {x | δ ≤ w x}) (hC : σ univ ≤ C) :
    (∫⁻ x, w x ∂σ) ≤ σ {x | δ ≤ w x} + δ * C := by
  let s := {x | δ ≤ w x}
  calc
    _ ≤ ∫⁻ x, s.indicator (fun _ => (1:ℝ≥0∞)) x + δ ∂σ := by
      apply lintegral_mono
      intro x
      dsimp only
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]
        exact (hw x).trans le_self_add
      · rw [indicator_of_notMem hx, zero_add]
        exact (lt_of_not_ge hx).le
    _ ≤ _ := by
      rw [lintegral_add_left (measurable_const.indicator hs),
        lintegral_indicator hs, setLIntegral_one, lintegral_const]
      exact add_le_add_right (mul_le_mul_right hC _) _

/-- Compare masses on compact subsets by tests whose positive superlevel
sets are compact. This permits escape of mass at the boundary. -/
theorem order (hbound : MassBound a) (ha : LocalWeak a μ) (hb : LocalWeak b ν)
    (hinner : ν.InnerRegular)
    (hw : ∀ K : Set X, IsCompact K → ∃ (U : Set X) (w : X → ℝ≥0∞),
      IsOpen U ∧ K ⊆ U ∧ (∀ x ∈ U, w x = 1) ∧ (∀ x, w x ≤ 1) ∧
      (∀ δ : ℝ≥0∞, 0 < δ → IsCompact {x | δ ≤ w x}) ∧
      ∀ i, (∫⁻ x, w x ∂b i) ≤ ∫⁻ x, w x ∂a i) :
    ν univ ≤ μ univ := by
  obtain ⟨C, hc, hC⟩ := hbound
  rw [MeasurableSet.measure_eq_iSup_isCompact MeasurableSet.univ ν]
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hk => ?_
  obtain ⟨U,w,hU,hKU,hOne,hLe,hCompact,hTest⟩ := hw K hk
  have ht : Tendsto (fun δ : ℝ≥0∞ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim := (ENNReal.Tendsto.mul_const ht (Or.inr hc)).const_add (μ univ)
  rw [zero_mul, add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  let S := {x | δ ≤ w x}
  have hS : IsCompact S := hCompact δ hδ
  have hm : Monotone (fun z : ℝ≥0∞ => z + δ*C) := fun _ _ h => add_le_add_left h _
  calc
    ν K ≤ ν U := measure_mono hKU
    _ ≤ liminf (fun i => b i U) atTop := hb.2 _ hU
    _ ≤ limsup (fun i => b i U) atTop := liminf_le_limsup
    _ ≤ limsup ((fun z => z + δ*C) ∘ (fun i => a i S)) atTop := by
      refine limsup_le_limsup ?_
      exact Eventually.of_forall fun i => (test_bound (b i) hU.measurableSet hOne).trans
        ((hTest i).trans (tail_bound (a i) hLe hS.measurableSet (hC i)))
    _ ≤ μ univ + δ*C := by
      rw [← hm.map_limsup_of_continuousAt _ (continuous_id.add continuous_const).continuousAt]
      exact hm ((ha.1 S hS).trans (measure_mono (subset_univ _)))

def weight (r : X → ℝ) (t : ℝ) (x : X) := ENNReal.ofReal (min 1 (-t * r x))

omit [MeasurableSpace X] [T2Space X] [BorelSpace X] in
theorem compact_weight {r : X → ℝ} (hc : Continuous r) (hz : ZeroTrace (liftField r))
    (t : ℝ) (δ : ℝ≥0∞) (hd : 0 < δ) : IsCompact {x | δ ≤ weight r t x} := by
  have h : Tendsto r (cocompact X) (𝓝 0) := EReal.tendsto_coe.mp (by
    rw [EReal.coe_zero]
    exact hz)
  have ht : Tendsto (weight r t) (cocompact X) (𝓝 0) := by
    unfold weight
    simpa only [mul_zero, min_eq_right zero_le_one, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_const_nhds.min (h.const_mul (-t)) (a₁ := (1 : ℝ)))
  obtain ⟨S,hS,hs⟩ := mem_cocompact.mp (ht.eventually_lt_const hd)
  have hw : Continuous (weight r t) := ENNReal.continuous_ofReal.comp
    (continuous_const.min (continuous_const.mul hc))
  apply hS.of_isClosed_subset (isClosed_le continuous_const hw)
  intro x hx
  by_contra hn
  have hlt : weight r t x < δ := hs hn
  exact hlt.not_ge hx

omit [MeasurableSpace X] [T2Space X] [BorelSpace X] in
theorem choose_weight {r : X → ℝ} (hc : Continuous r) (hn : ∀ x, r x < 0)
    {K : Set X} (hK : IsCompact K) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ K, 1 < -t * r x := by
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, by simp [he]⟩
  obtain ⟨x,_,hx⟩ := hK.exists_isMaxOn hne hc.continuousOn
  have hp := neg_pos.mpr (hn x)
  refine ⟨2 / (-r x), by positivity, ?_⟩
  intro y hy
  rw [neg_mul, ← mul_neg]
  calc
    (1:ℝ) < 2 := by norm_num
    _ = 2 / (-r x) * -r x := (div_mul_cancel₀ _ hp.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (neg_le_neg (isMaxOn_iff.mp hx y hy)) (by positivity)

theorem of_exhaustion {n k : ℕ} {Ω : Set (Point n)}
    {a b : ℕ → Measure Ω} {μ ν : Measure Ω} {r : Ω → ℝ}
    (hbound : MassBound a) (ha : LocalWeak a μ) (hb : LocalWeak b ν)
    (hinner : ν.InnerRegular) (hr : ExhaustionFunction k r)
    (htest : ∀ t : ℝ, 0 < t → ∀ i, (∫⁻ x, weight r t x ∂b i) ≤ ∫⁻ x, weight r t x ∂a i) :
    ν univ ≤ μ univ := by
  apply order hbound ha hb hinner
  intro K hK
  obtain ⟨t,ht,hKt⟩ := choose_weight hr.continuous hr.negative hK
  refine ⟨{x | 1 < -t * r x}, weight r t,
    isOpen_lt continuous_const (continuous_const.mul hr.continuous),
    fun x hx => hKt x hx, ?_, fun _ => ENNReal.ofReal_le_one.mpr (min_le_left _ _),
    compact_weight hr.continuous hr.trace t, htest t ht⟩
  intro x hx
  rw [weight, min_eq_left (le_of_lt hx), ENNReal.ofReal_one]

end Hessian.BoundaryMass
