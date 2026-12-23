import Hessian.Window

/-! Select smooth functions on balls of slowly increasing radii. Both
local L¹ errors and the error on a prescribed test tend to zero. -/
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Reg
open Zoom Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] {k : ℕ}
local notation "Y" => Space ι
local notation "B" => ball (0 : Space ι)

theorem dyadic_int {g : Y → ℝ} (l : ℕ) :
    Integrable g (balls volume l) ↔ IntegrableOn g (B (2^l)) volume :=
  integrable_smul_measure (ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne)
    (ENNReal.inv_ne_top.mpr (measure_ball_pos volume _ (by positivity)).ne')

theorem dyadic_eq (g : Y → ℝ) (l : ℕ) :
    (∫ x in B (2^l), g x) = volume.real (B (2^l)) * ∫ x, g x ∂balls volume l := by
  rw [balls,Oscillation.normalized,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    measureReal_def,← mul_assoc,mul_inv_cancel₀,one_mul]
  exact (ENNReal.toReal_pos (measure_ball_pos volume _ (by positivity)).ne'
    measure_ball_lt_top.ne).ne'

theorem dyadic_local {g : Y → ℝ} (h : ∀ l, Integrable g (balls volume l)) :
    LocallyIntegrable g volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball 0
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
  exact ((dyadic_int l).mp (h l)).mono_set (hR.trans (ball_subset_ball hl.le))

theorem dyadic_conv {u : ℕ → Y → ℝ} {v : Y → ℝ}
    (h : Rescaling.LocalL1 (balls volume) u v) (R : ℝ) :
    Tendsto (fun i => ∫ x in B R, |u i x - v x|) atTop (𝓝 0) := by
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
  have ht := (h.conv l).const_mul (volume.real (B (2^l)))
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => integral_nonneg fun _ => abs_nonneg _)
  intro i
  dsimp only
  rw [← dyadic_eq (fun x => |u i x - v x|) l]
  exact setIntegral_mono_set ((dyadic_int l).mp ((h.seq l i).sub (h.lim l)).abs)
    (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ hx => ball_subset_ball hl.le hx)

variable [DecidableEq ι] {u : ℕ → Space ι → ℝ} {μ : ℕ → Measure (Space ι)}

/-- This common radius works for all fixed smaller balls, eventually. -/
theorem expanding_radii (hu : expands (onBall (ι := ι) k) u μ) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧
      ∀ᶠ i in atTop, onBall (ι := ι) k 0 (r i + 1) (u i) (μ i) := by
  classical
  let P (i l : ℕ) := onBall (ι := ι) k 0 ((l:ℝ)+1) (u i) (μ i)
  let d := fun i => Nat.findGreatest (P i) i
  have hd : Tendsto d atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro l
    filter_upwards [eventually_ge_atTop l,hu ((l:ℝ)+1) (by positivity)] with i hl hi
    exact Nat.le_findGreatest (P := P i) hl hi
  refine ⟨fun i => d i, tendsto_natCast_atTop_atTop.comp hd, ?_⟩
  filter_upwards [hu ((↑(0:ℕ):ℝ)+1) (by positivity)] with i hi
  exact Nat.findGreatest_spec (P := P i) (Nat.zero_le i) hi

theorem window_select (hu : expands (onBall (ι := ι) k) u μ)
    (hi : ∀ i, LocallyIntegrable (u i) volume)
    {ψ : Y → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    ∃ p : ℕ → Y → ℝ,
      (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, window k 0 R (p i)) ∧
      (∀ R : ℝ, 0 < R → Tendsto (fun i => ∫ x in B R, |p i x - u i x|) atTop (𝓝 0)) ∧
      Tendsto (fun i => dist (∫ x, ψ x * op k (p i) x) (∫ x, ψ x ∂μ i)) atTop (𝓝 0) := by
  obtain ⟨r,hr,h⟩ := expanding_radii hu
  obtain ⟨L,hL⟩ := hs.isCompact.isBounded.subset_ball 0
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    ((h.and (hr.eventually (eventually_gt_atTop 0))).and (hr.eventually (eventually_ge_atTop L)))
  choose! p hp using fun i (h : a ≤ i) =>
    (ha i h).1.1 (r i) (ha i h).1.2 (by linarith) ψ hc hs
      (hL.trans (ball_subset_ball (ha i h).2)) (stepSize i) (stepSize_pos i)
  have ht : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨p,?_,?_,?_⟩
  · intro R _
    filter_upwards [eventually_ge_atTop a,hr.eventually (eventually_ge_atTop R)] with i hi hr'
    exact fun x hx => (hp i hi).1 x (ball_subset_ball hr' hx)
  · intro R _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop a,hr.eventually (eventually_ge_atTop R)] with i hai hr'
    have hu' := ((hi i).integrableOn_isCompact (isCompact_closedBall 0 (r i))).mono_set
      ball_subset_closedBall
    exact le_trans (setIntegral_mono_set ((hp i hai).2.1.sub hu').abs
      (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ hx => ball_subset_ball hr' hx)) (hp i hai).2.2.1.le
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [eventually_ge_atTop a] with i hi
    rw [Real.dist_eq]
    exact (hp i hi).2.2.2.le

theorem window_integrable {R : ℝ} {p : Y → ℝ} (hp : window k 0 R p) {r : ℝ} (hr : r < R) :
    IntegrableOn p (B r) volume := by
  have hc : ContinuousOn p (closedBall 0 r) := fun x hx =>
    (hp x (closedBall_subset_ball hr hx)).1.continuousAt.continuousWithinAt
  exact (hc.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall

end Hessian.Reg
