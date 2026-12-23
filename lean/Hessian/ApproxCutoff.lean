import Hessian.ApproxDecay

/-! The heat kernel is localized by a smooth cutoff. The bump equals
one near the origin, so the localized mass tends to one at each fixed
cutoff radius. -/
open MeasureTheory Filter Topology Set Metric Matrix ContinuousLinearMap
open scoped Convolution ContDiff
noncomputable section
namespace Hessian.Approx

def cutoff (n i : ℕ) (s : ℝ) (z : Point n) : ℝ :=
  Mollification.bump n i z * ker (1 : Mat n) s z / mass (1 : Mat n)

theorem ker_smooth_inf {n : ℕ} (B : Mat n) (s : ℝ) : ContDiff ℝ ∞ (ker B s) := by
  have hq : ContDiff ℝ ∞ (q B) := by
    unfold q mulVec dotProduct
    fun_prop
  exact ((hq.neg.div_const _).exp).div_const _

theorem cutoff_smooth (n i : ℕ) (s : ℝ) : ContDiff ℝ ∞ (cutoff n i s) :=
  (((Mollification.bump n i).contDiff (n := ⊤)).mul (ker_smooth_inf 1 s)).div_const _

theorem cutoff_support (n i : ℕ) (s : ℝ) :
    Function.support (cutoff n i s) ⊆ ball 0 (Mollification.bump n i).rOut := by
  rw [← (Mollification.bump n i).support_eq]
  intro z hz h
  exact hz (by simp [cutoff, h])

theorem cutoff_compact (n i : ℕ) (s : ℝ) : HasCompactSupport (cutoff n i s) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    ((cutoff_support n i s).trans ball_subset_closedBall)

theorem cutoff_nonneg (n i : ℕ) {s : ℝ} (hs : 0 < s) (z : Point n) :
    0 ≤ cutoff n i s z :=
  div_nonneg (mul_nonneg (Mollification.bump n i).nonneg (ker_pos 1 hs z).le)
    (mass_pos PosDef.one).le

theorem cutoff_le (n i : ℕ) {s : ℝ} (hs : 0 < s) (z : Point n) :
    cutoff n i s z ≤ ker (1 : Mat n) s z / mass (1 : Mat n) :=
  div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (ker_pos 1 hs z).le (Mollification.bump n i).le_one)
    (mass_pos PosDef.one).le

theorem cutoff_mass (n i : ℕ) :
    Tendsto (fun s => ∫ z, cutoff n i s z) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let φ := Mollification.bump n i
  let f : Point n → ℝ := fun x => φ (-x)
  have hf : Continuous f := φ.continuous.comp continuous_neg
  have hc : HasCompactSupport f := φ.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)
  have hf0 : f 0 = 1 := by
    rw [show f 0 = φ 0 by simp [f]]
    exact φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
  have ha : Continuous (fun s : ℝ => (s, (0 : Point n))) :=
    continuous_id'.prodMk continuous_const
  have h : Continuous (fun s => heat 1 f s 0) := by
    simpa only [Function.comp_def, Function.uncurry_def] using
      (heat_continuous PosDef.one hf hc).comp ha
  have ht := (h.tendsto 0).div_const (mass (1 : Mat n))
  rw [heat_zero, hf0, mul_one, div_self (mass_pos PosDef.one).ne'] at ht
  refine (tendsto_nhdsWithin_of_tendsto_nhds ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [heat_eq 1 f (show 0 < s from hs), convolution_def]
  simp only [cutoff, integral_div, lsmul_apply, smul_eq_mul, f, zero_sub, neg_neg]
  apply congrArg (· / mass (1 : Mat n))
  apply integral_congr_ae
  filter_upwards with z
  exact mul_comm (ker 1 s z) (φ z)

end Hessian.Approx
