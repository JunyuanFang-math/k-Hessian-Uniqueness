import Hessian.Window

/-! A uniform local L¹ approximation estimate for smooth subharmonic
functions. The sign of the error allows the translation to fall on the cutoff. -/
open MeasureTheory Set Filter Metric Topology
noncomputable section
namespace Hessian.Reg.Window

variable {n : ℕ} {R r t : ℝ}
local notation "X" => TW2.Space n
local notation "D" => closedBall (0 : TW2.Space n) 1
local notation "K" => closedBall (0 : TW2.Space n) (R+1)
variable {g : TW2.Space n → ℝ}

private def cutoff (R : ℝ) (x : X) := max (R+1-‖x‖) 0

private lemma cutoff_cont (R : ℝ) : Continuous (cutoff (n := n) R) :=
  (continuous_const.sub continuous_norm).max continuous_const

private lemma cutoff_outside (x : X) (hx : x ∉ K) : cutoff R x = 0 := by
  rw [mem_closedBall,dist_zero_right,not_le] at hx
  exact max_eq_right (sub_nonpos.mpr hx.le)

private lemma cutoff_lip (R : ℝ) (x v : X) :
    |cutoff R (x-v) - cutoff R x| ≤ ‖v‖ := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left]
  have h := abs_norm_sub_norm_le x (x-v)
  rwa [sub_sub_cancel] at h

private lemma shift_error (hg : Continuous g) (hi : Integrable g)
    (v : X) (hv : ‖v‖ ≤ t) :
    (∫ x in K, cutoff R x * (g (x+v) - g x)) ≤ t * ∫ x, |g x| := by
  have hχ := cutoff_cont (n := n) R
  have hc : HasCompactSupport (cutoff (n := n) R) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      (fun x h => Classical.byContradiction fun hx => h (cutoff_outside x hx))
  have ha : Integrable (fun x => cutoff R x * g (x+v)) :=
    (hχ.mul (hg.comp (continuous_id'.add continuous_const))).integrable_of_hasCompactSupport
      hc.mul_right
  have hb : Integrable (fun x => cutoff R x * g x) :=
    (hχ.mul hg).integrable_of_hasCompactSupport hc.mul_right
  have hd : Integrable (fun x => cutoff R (x-v) * g x) := by
    simpa only [sub_add_cancel] using
      (show Integrable (fun x => cutoff R (x-v) * g ((x-v)+v)) from ha.comp_sub_right v)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    mul_eq_zero_of_left (cutoff_outside x hx) _)]
  calc
    _ = (∫ x, cutoff R (x-v) * g x) - (∫ x, cutoff R x * g x) := by
      simp_rw [mul_sub]
      rw [integral_sub ha hb]
      congr 1
      simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (fun x => cutoff R (x-v) * g x) v)
    _ ≤ _ := by
      rw [← integral_sub hd hb, ← integral_const_mul]
      refine integral_mono (hd.sub hb) (hi.abs.const_mul _) (fun x => ?_)
      simp only [← sub_mul]
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((cutoff_lip _ _ _).trans hv) (abs_nonneg _))

lemma mean_integrable (hg : Continuous g) (r t R : ℝ) :
    IntegrableOn (fun x => TW2.meanAt r g x t) (closedBall 0 R) volume := by
  have hc : Continuous (fun p : X × X => TW2.transition.q r p.2 * g (p.1 + t • p.2)) :=
    ((TW2.transition.cq r).comp continuous_snd).mul
      (hg.comp (continuous_fst.add ((continuous_const (y := t)).smul continuous_snd)))
  have h := hc.continuousOn.integrableOn_compact (μ := volume.prod volume)
    ((isCompact_closedBall 0 R).prod (isCompact_closedBall 0 1))
  rw [IntegrableOn, ← Measure.prod_restrict] at h
  exact h.integral_prod_left

private def diff (R r t : ℝ) (g : X → ℝ) (x z : X) :=
  TW2.transition.q r z * (cutoff R x * (g (x+t • z) - g x))

private lemma diff_integrable (hg : Continuous g) (R r t : ℝ) :
    Integrable (Function.uncurry (diff R r t g))
      ((volume.restrict (closedBall (0 : X) (R+1))).prod (volume.restrict D)) := by
  have hc : Continuous (Function.uncurry (diff R r t g)) :=
    ((TW2.transition.cq r).comp continuous_snd).mul
      (((cutoff_cont R).comp continuous_fst).mul
        ((hg.comp (continuous_fst.add ((continuous_const (y := t)).smul continuous_snd))).sub
          (hg.comp continuous_fst)))
  rw [Measure.prod_restrict]
  exact hc.continuousOn.integrableOn_compact
    ((isCompact_closedBall 0 (R+1)).prod (isCompact_closedBall 0 1))

private lemma diff_mean (hg : Continuous g) (R r : ℝ) (ht : 0 < t) (x : X) :
    cutoff R x * (TW2.meanAt r g x t - mass n r * g x) = ∫ z in D, diff R r t g x z := by
  have hq : IntegrableOn (TW2.transition.q r) D volume :=
    (TW2.transition.cq r).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  rw [TW2.meanAt,mass,← integral_mul_const,
    ← integral_sub (wt_integrable hg.locallyIntegrable r x ht) (hq.mul_const _),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z _
  dsimp only [diff]
  ring

private lemma error_bound (hg : Continuous g) (hi : Integrable g) (ht : 0 < t) :
    (∫ x in K, cutoff R x * (TW2.meanAt r g x t - mass n r * g x)) ≤
      mass n r * (t * ∫ x, |g x|) := by
  have h := diff_integrable hg R r t
  simp_rw [diff_mean hg R r ht]
  refine (integral_integral_swap h).le.trans ?_
  rw [mass, ← integral_mul_const]
  have hq : IntegrableOn (TW2.transition.q r) D volume :=
    (TW2.transition.cq r).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  refine setIntegral_mono_on h.integral_prod_right (hq.mul_const _) measurableSet_closedBall ?_
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  have hv : ‖t • z‖ ≤ t := by
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le hz
  change (∫ x in K, diff R r t g x z) ≤ _
  unfold diff
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (shift_error hg hi _ hv) (TW2.weight_nonneg _ _)

/-- Moving the averaging operator to the cutoff costs at most one scale
times the L¹ mass of the smooth extension. -/
lemma approximation (hg : ContDiff ℝ 2 g) (hi : Integrable g)
    (hΔ : ∀ x ∈ ball (0 : X) (R+3), 0 ≤ TW2.F 1 g x)
    (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    (∫ x in ball 0 R, |TW2.meanAt r g x t - mass n r * g x|) ≤
      mass n r * (t * ∫ x, |g x|) := by
  let d (x : X) := TW2.meanAt r g x t - mass n r * g x
  have hd : IntegrableOn d K volume :=
    (mean_integrable hg.continuous r t (R+1)).sub (hi.const_mul _).integrableOn
  have hiχ : IntegrableOn (fun x => cutoff R x * d x) K volume :=
    IntegrableOn.continuousOn_mul (cutoff_cont R).continuousOn hd (isCompact_closedBall _ _)
  have hpos (x : X) (hx : x ∈ K) : 0 ≤ d x := by
    refine sub_nonneg.mpr (TW2.mean_lower hg hr hr1 x ht ?_)
    intro s hs z hz
    apply hΔ
    have hv := scale_mem x hs.1 (hs.2.trans ht1) hz
    rw [mem_closedBall] at hx hv
    exact mem_ball.mpr ((dist_triangle _ x _).trans_lt (by linarith))
  have hsub : ball (0 : X) R ⊆ K :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  calc
    _ ≤ ∫ x in ball 0 R, cutoff R x * d x := by
      refine setIntegral_mono_on (hd.mono_set hsub).abs (hiχ.mono_set hsub) measurableSet_ball ?_
      intro x hx
      have hp := hpos x (hsub hx)
      rw [mem_ball,dist_zero_right] at hx
      change |d x| ≤ _
      rw [abs_of_nonneg hp]
      exact le_mul_of_one_le_left hp (le_max_of_le_left (by linarith))
    _ ≤ ∫ x in K, cutoff R x * d x := by
      refine setIntegral_mono_set hiχ ?_ (Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
      exact mul_nonneg (le_max_right _ _) (hpos x hx)
    _ ≤ _ := error_bound hg.continuous hi ht

end Hessian.Reg.Window
