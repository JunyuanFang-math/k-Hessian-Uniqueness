import Hessian.ApproxIntegrability
import Hessian.ApproxMinorant

open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Approx
variable {n k : ℕ} {Ω : Set (Point n)} {u : FieldOn Ω}

/-- A uniform bound on continuous minorants controls the whole gap, including poles. -/
theorem lintegral_of_minorants {g : Point n → ℝ≥0∞} (hg : LowerSemicontinuous g)
    {D : ℝ} (h : ∀ f : Point n → ℝ, Continuous f → (∀ y, 0 ≤ f y) →
      (∀ y, ENNReal.ofReal (f y) ≤ g y) → (∫ y, f y) ≤ D ∧ Integrable f) :
    (∫⁻ y, g y) ≤ ENNReal.ofReal D := by
  obtain ⟨f, hf, hlim, _⟩ := minorants hg
  have bound (i : ℕ) : (∫⁻ y, ENNReal.ofReal (f i y)) ≤ ENNReal.ofReal D := by
    obtain ⟨hi, hint⟩ := h (f i) (hf i).1 (hf i).2.1 (hf i).2.2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (hf i).2.1)]
    exact ENNReal.ofReal_le_ofReal hi
  have heq : g = fun y => liminf (fun i => ENNReal.ofReal (f i y)) atTop :=
    funext fun y => (hlim y).liminf_eq.symm
  rw [heq]
  refine (lintegral_liminf_le (fun i => (hf i).1.measurable.ennreal_ofReal)).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall bound)).trans_eq tendsto_const_nhds.liminf_eq

/-- Local boundedness above and locally integrable gaps imply real local integrability. -/
private theorem integrable_of_gap_bound (hΩ : IsOpen Ω) (hu : Phi k u)
    (h : ∀ x : Ω, ∃ (V : Set Ω) (C : ℝ) (g : Point n → ℝ≥0∞),
      V ∈ 𝓝 x ∧ Measurable g ∧ (∫⁻ y, g y) ≠ ∞ ∧
      ∀ y ∈ V, u y ≤ ↑C ∧ ((↑C : EReal) - u y).toENNReal ≤ g y.val) :
    (∀ᵐ x ∂dx Ω, u x ≠ ⊥) ∧
    (∀ K : Set Ω, IsCompact K → IntegrableOn (fun x => (u x).toReal) K (dx Ω)) := by
  let _ := hΩ.locallyCompactSpace
  let _ : IsFiniteMeasureOnCompacts (dx Ω) :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe hΩ.measurableSet)
  apply integrable_of_local hΩ hu
  intro x
  obtain ⟨V, C, g, hV, hg, hint, hgap⟩ := h x
  obtain ⟨K, hK, hx, hKV⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hV)
  have hg' : Measurable (fun y : Ω => g y.val) := hg.comp measurable_subtype_coe
  have hfin : (∫⁻ y in K, g y.val ∂dx Ω) ≠ ∞ := by
    rw [dx, setLIntegral_subtype hΩ.measurableSet K g]
    exact ne_top_of_le_ne_top hint (setLIntegral_le_lintegral _ _)
  have hb : Integrable (fun y : Ω => |C| + (g y.val).toReal) ((dx Ω).restrict K) :=
    (integrableOn_const (C := |C|) (hK.measure_lt_top (μ := dx Ω)).ne).add
      (integrable_toReal_of_lintegral_ne_top hg'.aemeasurable hfin)
  refine ⟨K, mem_interior_iff_mem_nhds.mp hx, (∫ y in K, |C| + (g y.val).toReal ∂dx Ω), ?_⟩
  intro m
  have hle : ∀ᵐ y ∂(dx Ω).restrict K,
      |(max (↑(-(m:ℝ)) : EReal) (u y)).toReal| ≤ |C| + (g y.val).toReal := by
    filter_upwards [ae_restrict_mem hK.measurableSet, ae_lt_top hg' hfin] with y hy hfiny
    obtain ⟨hup, hgy⟩ := hgap y (interior_subset (hKV hy))
    have hbot : u y ≠ ⊥ := by
      intro hp
      simp only [hp, EReal.coe_sub_bot, EReal.toENNReal_top] at hgy
      exact hfiny.not_ge hgy
    rw [← EReal.coe_toReal (hu.noTop y) hbot] at hup hgy ⊢
    have hup' := EReal.coe_le_coe_iff.mp hup
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.ofReal_le_iff_le_toReal hfiny.ne] at hgy
    rcases le_total (-(m:ℝ)) (u y).toReal with hm | hm
    · rw [max_eq_right (EReal.coe_le_coe_iff.mpr hm), EReal.toReal_coe]
      exact abs_le.mpr ⟨by linarith [neg_le_abs C], hup'.trans ((le_abs_self C).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg))⟩
    · rw [max_eq_left (EReal.coe_le_coe_iff.mpr hm), EReal.toReal_coe, abs_neg, Nat.abs_cast]
      linarith [neg_le_abs C]
  have hi := hb.mono' (f := fun y : Ω => |(max (↑(-(m:ℝ)) : EReal) (u y)).toReal|)
    (measurable_const.max hu.upper.measurable).ereal_toReal.norm.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs, abs_abs] using hle)
  exact ⟨integral_mono_ae hi hb hle, hi⟩

/-- A bound for the continuous minorants of the local gap suffices. -/
theorem integrable_of_gap (hΩ : IsOpen Ω) (hu : Phi k u)
    (h : ∀ x : Ω, ∃ U : Set (Point n), IsOpen U ∧ IsCompact (closure U) ∧
      x.val ∈ U ∧ ∃ hU : U ⊆ Ω, ∃ C : ℝ, (∀ y : Ω, y.val ∈ U → u y ≤ ↑C) ∧
      ∃ D : ℝ, ∀ f : Point n → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
        (∀ x, ENNReal.ofReal (f x) ≤ gap u C hU x) → (∫ y, f y) ≤ D) :
    (∀ᵐ x ∂dx Ω, u x ≠ ⊥) ∧
    (∀ K : Set Ω, IsCompact K → IntegrableOn (fun x => (u x).toReal) K (dx Ω)) := by
  apply integrable_of_gap_bound hΩ hu
  intro x
  obtain ⟨U, ho, hK, hx, hU, C, hup, D, hD⟩ := h x
  have hg := gap_lsc hu.upper ho hU C
  refine ⟨Subtype.val ⁻¹' U, C, gap u C hU,
    (ho.preimage continuous_subtype_val).mem_nhds hx, hg.measurable, ?_, ?_⟩
  · apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_of_minorants hg (D := D) ?_)
    intro f hf h₀ hle
    refine ⟨hD f hf h₀ hle, hf.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK ?_)⟩
    intro y hy
    by_contra hn
    have hn' : y ∉ U := fun h => hn (subset_closure h)
    have hy' := hle y
    simp only [gap, dite_eq_right hn', nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hy'
    exact hy (le_antisymm hy' (h₀ y))
  · intro y hy
    change y.val ∈ U at hy
    exact ⟨hup y hy, by simp only [gap, dite_eq_left hy, le_refl]⟩

variable {U : Set (Point n)}

/-- For relatively compact patches, the gap is integrable and finite almost everywhere. -/
theorem gap_integrable (hΩ : IsOpen Ω) (hu : Phi k u)
    (hfin : ∀ᵐ x ∂dx Ω, u x ≠ ⊥)
    (hint : ∀ K : Set Ω, IsCompact K → IntegrableOn (fun x => (u x).toReal) K (dx Ω))
    (ho : IsOpen U) (hK : IsCompact (closure U)) (hKΩ : closure U ⊆ Ω)
    (hU : U ⊆ Ω) (C : ℝ) :
    Integrable (fun y => (gap u C hU y).toReal) ∧ (∀ᵐ y ∂volume, gap u C hU y ≠ ∞) := by
  let _ : IsFiniteMeasureOnCompacts (dx Ω) :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe hΩ.measurableSet)
  let K : Set Ω := Subtype.val ⁻¹' closure U
  have heq : Subtype.val '' K = closure U :=
    image_preimage_eq_of_subset (by rwa [Subtype.range_val])
  have hK' : IsCompact K := IsEmbedding.subtypeVal.isCompact_iff.mpr (heq.symm ▸ hK)
  have hi : Integrable (fun y : Ω => |C - (u y).toReal|) ((dx Ω).restrict K) :=
    ((integrableOn_const (C := C) (hK'.measure_lt_top (μ := dx Ω)).ne).sub (hint K hK')).norm
  have hg : Measurable (gap u C hU) := (gap_lsc hu.upper ho hU C).measurable
  have hgap : (∫⁻ y, gap u C hU y) ≠ ∞ := by
    have hsub : (∫⁻ y in K, gap u C hU y.val ∂dx Ω) = ∫⁻ y, gap u C hU y := by
      rw [dx, setLIntegral_subtype hΩ.measurableSet K (gap u C hU), heq,
        ← lintegral_indicator isClosed_closure.measurableSet]
      congr 1
      funext y
      by_cases hy : y ∈ closure U
      · exact indicator_of_mem hy _
      · have hn : y ∉ U := fun h => hy (subset_closure h)
        simp only [indicator_of_notMem hy, gap, dite_eq_right hn]
    rw [← hsub]
    have hb : (∫⁻ y in K, ENNReal.ofReal |C - (u y).toReal| ∂dx Ω) ≠ ∞ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top hb (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_of_ae hfin] with y hy
    by_cases hyU : y.val ∈ U
    · simp only [gap, dite_eq_left hyU]
      rw [← EReal.coe_toReal (hu.noTop y) hy, ← EReal.coe_sub, EReal.real_coe_toENNReal,
        EReal.toReal_coe]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    · simp only [gap, dite_eq_right hyU]
      exact bot_le
  exact ⟨integrable_toReal_of_lintegral_ne_top hg.aemeasurable hgap,
    (ae_lt_top hg hgap).mono fun _ h => h.ne⟩

/-- Continuous minorants converge in integral with any continuous weight for which the product is integrable. -/
theorem minorants_integral {g : Point n → ℝ≥0∞} (hg : LowerSemicontinuous g)
    (hfin : ∀ᵐ x ∂volume, g x ≠ ∞) :
    ∃ f : ℕ → Point n → ℝ,
      (∀ i, Continuous (f i) ∧ (∀ x, 0 ≤ f i x) ∧ (∀ x, ENNReal.ofReal (f i x) ≤ g x)) ∧
      ∀ w : Point n → ℝ, Continuous w → Integrable (fun x => w x * (g x).toReal) →
      Tendsto (fun i => ∫ x, w x * f i x) atTop (𝓝 (∫ x, w x * (g x).toReal)) := by
  obtain ⟨f, hf, hlim, _⟩ := minorants hg
  refine ⟨f, hf, ?_⟩
  intro w hw hi
  apply tendsto_integral_of_dominated_convergence (fun x => ‖w x * (g x).toReal‖)
    (fun i => (hw.mul (hf i).1).aestronglyMeasurable) hi.norm
  · intro i
    filter_upwards [hfin] with x hx
    rw [Pi.mul_apply, norm_mul, norm_mul, Real.norm_eq_abs (f i x), abs_of_nonneg ((hf i).2.1 x),
      Real.norm_eq_abs (g x).toReal, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_iff_le_toReal hx).mp
      ((hf i).2.2 x)) (norm_nonneg _)
  · filter_upwards [hfin] with x hx
    have hl : Tendsto (fun i => f i x) atTop (𝓝 (g x).toReal) := by
      simpa only [Function.comp_def, ENNReal.toReal_ofReal ((hf _).2.1 _)] using
        (ENNReal.tendsto_toReal hx).comp (hlim x)
    exact tendsto_const_nhds.mul hl

end Hessian.Approx

