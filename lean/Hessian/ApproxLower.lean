import Hessian.ApproxCutoff
import Hessian.ApproxAverage
import Hessian.ApproxLocal

/-! The loss from localizing the kernel has the favorable sign on the
nonnegative gap. The scale is chosen uniformly in the cutoff radius. -/
open MeasureTheory Filter Topology Set Metric Matrix ContinuousLinearMap
open scoped ENNReal Convolution
noncomputable section
namespace Hessian.Approx
variable {n k : ℕ} {Ω K U : Set (Point n)} {u : FieldOn Ω}

theorem cutoff_convolution_le {g : Point n → ℝ} (hg : Integrable g)
    (hn : ∀ y, 0 ≤ g y) (i : ℕ) {s : ℝ} (hs : 0 < s) (x : Point n) :
    (cutoff n i s ⋆[lsmul ℝ ℝ, volume] g) x ≤ heat 1 g s x / mass (1 : Mat n) := by
  rw [convolution_eq_swap, heat_swap 1 g hs, ← integral_div]
  have h := (cutoff_compact n i s).convolutionExists_left (lsmul ℝ ℝ)
    (cutoff_smooth n i s).continuous hg.locallyIntegrable x
  refine integral_mono h.integrable_swap
    ((ker_mul_integrable PosDef.one hs hg x).div_const _) ?_
  intro y
  simp only [lsmul_apply, smul_eq_mul, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (cutoff_le n i hs _) (hn y)

theorem cutoff_above (hk : 1 ≤ k) (hΩ : IsOpen Ω) (hu : Phi k u)
    (hc : IsCompact K) (hi : K ⊆ Ω) {C : ℝ} (hub : ∀ y : Ω, y.val ∈ K → u y ≤ ↑C)
    (hU : U ⊆ Ω) (ho : IsOpen U) (hl : IsCompact (closure U)) (hlk : closure U ⊆ interior K)
    (hg : Integrable (fun y => (gap u C hU y).toReal)) (hgf : ∀ᵐ y ∂volume, gap u C hU y ≠ ∞)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i : ℕ, ∀ x : Ω, x.val ∈ K →
      u x < ↑(C + e - (cutoff n i s ⋆[lsmul ℝ ℝ, volume] (fun y => (gap u C hU y).toReal)) x.val) := by
  have hm : 0 < mass (1 : Mat n) := mass_pos PosDef.one
  have ht : Tendsto (fun s => (∫ y, (gap u C hU y).toReal) * s^3)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Tendsto (fun s => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (h.pow 3).const_mul (∫ y, (gap u C hU y).toReal)
  have hb := heat_gap_bound hΩ hu PosDef.one (identity_dual hk) hc hi hub hU ho hl hlk hg hgf
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const (mul_pos he hm), hb]
    with s hs herr hbound
  intro i x hx
  by_cases hfin : u x = ⊥
  · rw [hfin]
    exact EReal.bot_lt_coe _
  have hhigh := hbound x hx hfin
  have hlow := cutoff_convolution_le hg (fun _ => ENNReal.toReal_nonneg) i
    (show 0 < s from hs) x.val
  rw [← EReal.coe_toReal (hu.noTop x) hfin, EReal.coe_lt_coe_iff, lt_sub_comm]
  exact hlow.trans_lt ((div_lt_iff₀ hm).mpr (by linarith))

end Hessian.Approx
