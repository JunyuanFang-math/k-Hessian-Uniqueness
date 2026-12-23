import Hessian.ApproxBarrier

/-! Local uniform upper estimates for regularizations, including at poles. -/
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal Convolution
noncomputable section
namespace Hessian.Approx

variable {n k : ℕ} {Ω : Set (Point n)} {u : FieldOn Ω}

/-- For a strict upper bound at a point the same bound holds on a fixed
neighborhood for every sufficiently small regularization. -/
theorem upper_limit (hΩ : IsOpen Ω) (hu : Phi k u) {U : Set (Point n)}
    (hU : U ⊆ Ω) (ho : IsOpen U) (C : ℝ)
    (hg : Integrable (fun y => (gap u C hU y).toReal))
    (hgf : ∀ᵐ y ∂volume, gap u C hU y ≠ ∞)
    {ψ : ℕ → Point n → ℝ} (hc : ∀ i, Continuous (ψ i)) (hcc : ∀ i, HasCompactSupport (ψ i))
    (hn : ∀ i z, 0 ≤ ψ i z)
    (hs : ∀ r : ℝ, 0 < r → ∀ᶠ i in atTop, Function.support (ψ i) ⊆ ball 0 r)
    (hm : Tendsto (fun i => ∫ z, ψ i z) atTop (𝓝 1))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (x : Ω) (hx : x.val ∈ U)
    (b : ℝ) (hb : u x < ↑b) :
    ∃ W ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ y ∈ W,
      C + e i - (ψ i ⋆[lsmul ℝ ℝ, volume] (fun z => (gap u C hU z).toReal)) y.val < b := by
  obtain ⟨a, hxa, hab⟩ := EReal.exists_between_coe_real hb
  let V := U ∩ Subtype.val '' (u ⁻¹' Iio (↑a))
  have hV : IsOpen V := ho.inter (hΩ.isOpenMap_subtype_val _ (hu.upper.isOpen_preimage _))
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp
    (hV.mem_nhds (show x.val ∈ V from ⟨hx, x, hxa, rfl⟩))
  have hlim : Tendsto (fun i => C + e i - (∫ z, ψ i z) * (C - a)) atTop (𝓝 a) := by
    simpa only [add_zero, one_mul, sub_sub_cancel] using
      (he.const_add C).sub (hm.mul_const (C - a))
  refine ⟨Subtype.val ⁻¹' ball x.val (δ/2),
    (isOpen_ball.preimage continuous_subtype_val).mem_nhds (mem_ball_self (half_pos hδ)), ?_⟩
  filter_upwards [hs _ (half_pos hδ), hlim.eventually_lt_const (EReal.coe_lt_coe_iff.mp hab)]
    with i hsmall hi
  intro y hy
  apply lt_of_le_of_lt (sub_le_sub_left _ _) hi
  rw [← integral_mul_const, convolution_def]
  refine integral_mono_ae (((hc i).integrable_of_hasCompactSupport (hcc i)).mul_const _)
    ((hcc i).convolutionExists_left _ (hc i) hg.locallyIntegrable y.val) ?_
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume y.val).ae hgf]
    with z hz
  change ψ i z * (C - a) ≤ ψ i z * (gap u C hU (y.val - z)).toReal
  by_cases hz0 : ψ i z = 0
  · simp [hz0]
  apply mul_le_mul_of_nonneg_left _ (hn i z)
  have hzy : dist (y.val - z) y.val < δ/2 := by
    rw [dist_eq_norm_sub', sub_sub_cancel]
    simpa only [mem_ball, dist_zero_right] using hsmall hz0
  have hyx : dist y.val x.val < δ/2 := mem_ball.mp hy
  have hmV : y.val - z ∈ V :=
    hd (mem_ball.mpr (by linarith [dist_triangle (y.val - z) y.val x.val]))
  apply (ENNReal.ofReal_le_iff_le_toReal hz).mp
  obtain ⟨hU', w, hw, hwz⟩ := hmV
  rw [← hwz] at hU' ⊢
  simp only [gap, dite_eq_left hU', Subtype.coe_eta]
  rw [← EReal.real_coe_toENNReal, EReal.coe_sub]
  exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (le_of_lt hw))

end Hessian.Approx
