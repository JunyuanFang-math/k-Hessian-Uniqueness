import Hessian.ApproxLocal
import Hessian.ApproxAverage

/-! Recover pointwise order from almost-everywhere order by heat comparison. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Hessian.Approx
variable {n k : ℕ} {Ω : Set (Point n)} {u v : FieldOn Ω}

private theorem gap_order (hΩ : IsOpen Ω) (ha : ∀ᵐ x ∂dx Ω, u x ≤ v x)
    {U : Set (Point n)} (hU : U ⊆ Ω) (C : ℝ) :
    ∀ᵐ y ∂volume, gap v C hU y ≤ gap u C hU y := by
  have h : ∀ᵐ y ∂volume.restrict Ω, gap v C hU y ≤ gap u C hU y := by
    rw [ae_restrict_iff_subtype hΩ.measurableSet]
    filter_upwards [ha] with y hy
    by_cases hin : y.val ∈ U
    · simp only [gap, dite_eq_left hin, Subtype.coe_eta]
      exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl hy)
    · simp only [gap, dite_eq_right hin, le_refl]
  filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp h] with y hy
  by_cases hm : y ∈ Ω
  · exact hy hm
  · have hn : y ∉ U := fun h => hm (hU h)
    simp only [gap, dite_eq_right hn, le_refl]

private theorem order_of_gap (hu : Phi k u) (hv : Phi k v)
    {U : Set (Point n)} (hU : U ⊆ Ω) {C : ℝ} {x : Ω} (hx : x.val ∈ U)
    (hfin : u x ≠ ⊥) (hup : u x ≤ ↑C)
    (h : gap v C hU x.val ≤ ENNReal.ofReal (C - (u x).toReal)) : u x ≤ v x := by
  by_cases hbot : v x = ⊥
  · simp only [gap, dite_eq_left hx, Subtype.coe_eta, hbot, EReal.coe_sub_bot,
      EReal.toENNReal_top, top_le_iff] at h
    exact (ENNReal.ofReal_ne_top h).elim
  have he := EReal.coe_toReal (hu.noTop x) hfin
  have hc : (u x).toReal ≤ C := EReal.coe_le_coe_iff.mp (he.le.trans hup)
  rw [real_gap hv hU x hx hbot, ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hc),
    sub_le_sub_iff_left] at h
  rw [← he, ← EReal.coe_toReal (hv.noTop x) hbot, EReal.coe_le_coe_iff]
  exact h

/-- A pointwise comparison of the viscosity representatives follows from a.e. comparison. -/
theorem representatives (hk : 1 ≤ k) (hΩ : IsOpen Ω) {u v : FieldOn Ω}
    (hu : Phi k u) (hv : Phi k v) (ha : ∀ᵐ x ∂dx Ω, u x ≤ v x) : u ≤ v := by
  intro x
  by_cases hfin : u x = ⊥
  · rw [hfin]
    exact bot_le
  obtain ⟨K, hc, hx, hi⟩ := exists_compact_subset hΩ x.property
  obtain ⟨L, hl, hxL, hLK⟩ := exists_compact_subset isOpen_interior hx
  let U := interior L
  have ho : IsOpen U := isOpen_interior
  have hcl : IsCompact (closure U) := hl.closure_of_subset interior_subset
  have hlk : closure U ⊆ interior K :=
    (closure_minimal interior_subset hl.isClosed).trans hLK
  have hi' : closure U ⊆ Ω := hlk.trans (interior_subset.trans hi)
  have hU : U ⊆ Ω := subset_closure.trans hi'
  obtain ⟨C, hub⟩ := compact_upper hu hc hi
  apply order_of_gap hu hv hU hxL hfin (hub x (interior_subset hx))
  obtain ⟨hf, hint⟩ := local_integrability hk hΩ hu
  obtain ⟨hg, hgf⟩ := gap_integrable hΩ hu hf hint ho hcl hi' hU C
  have hb : (1 : Mat n).PosDef := Matrix.PosDef.one
  have hbound := heat_gap_bound hΩ hu hb (identity_dual hk) hc hi hub hU ho hcl hlk hg hgf
  obtain ⟨f, hminor, hlim, _⟩ := minorants (gap_lsc hv.upper ho hU C)
  apply le_of_tendsto (hlim x.val)
  apply Eventually.of_forall
  intro i
  obtain ⟨hcont, hn, hle⟩ := hminor i
  have hsupp : HasCompactSupport (f i) :=
    HasCompactSupport.of_support_subset_isCompact hcl
      ((support_minorant hU hn hle).trans subset_closure)
  have hfi : Integrable (f i) := hcont.integrable_of_hasCompactSupport hsupp
  have hminor_ae : ∀ᵐ y ∂volume, f i y ≤ (gap u C hU y).toReal := by
    filter_upwards [gap_order hΩ ha hU C, hgf] with y hy hyfin
    exact (ENNReal.ofReal_le_iff_le_toReal hyfin).mp ((hle y).trans hy)
  have ht : Tendsto (fun s => heat 1 (f i) s x.val)
      (𝓝[>] (0 : ℝ)) (𝓝 (mass (1 : Mat n) * f i x.val)) := by
    have h : Continuous (fun s : ℝ => (s,x.val)) := continuous_id.prodMk continuous_const
    have h' : Continuous (fun s => heat 1 (f i) s x.val) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        (heat_continuous hb hcont hsupp).comp h
    rw [← heat_zero]
    exact h'.continuousWithinAt.tendsto
  have ht' : Tendsto (fun s : ℝ => mass (1 : Mat n) * (C - (u x).toReal) +
      (∫ y, (gap u C hU y).toReal) * s^3)
      (𝓝[>] 0) (𝓝 (mass (1 : Mat n) * (C - (u x).toReal))) := by
    have h : Continuous (fun s : ℝ => mass (1 : Mat n) * (C - (u x).toReal) +
        (∫ y, (gap u C hU y).toReal) * s^3) := by fun_prop
    simpa using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply ENNReal.ofReal_le_ofReal
  apply le_of_mul_le_mul_left _ (mass_pos hb)
  apply le_of_tendsto_of_tendsto ht ht'
  filter_upwards [hbound, self_mem_nhdsWithin] with s hs hs'
  change 0 < s at hs'
  refine le_trans ?_ (hs x (interior_subset hx) hfin)
  rw [heat_swap _ _ hs', heat_swap _ _ hs']
  apply integral_mono_ae (ker_mul_integrable hb hs' hfi x.val)
    (ker_mul_integrable hb hs' hg x.val)
  filter_upwards [hminor_ae] with y hy
  exact mul_le_mul_of_nonneg_left hy (ker_pos _ hs' _).le

end Hessian.Approx
