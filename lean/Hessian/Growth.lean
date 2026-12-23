import Hessian.Flux
import Hessian.Cutoff

open MeasureTheory Filter Topology Metric Set
noncomputable section
namespace Hessian.Growth
variable {ι : Type*} [Fintype ι]
local notation "X" => EuclideanSpace ℝ ι

namespace Cut
variable (u : Cut)

theorem smoothNonneg {a : X → ℝ} {R : ℝ}
    (ha : ∀ x ∈ closedBall (0 : X) R, 0 ≤ a x) (r : ℝ) :
    0 ≤ u.mass R a r :=
  setIntegral_nonneg measurableSet_closedBall fun x hx => mul_nonneg (u.nonneg _) (ha x hx)

theorem dmass_nonneg {a : X → ℝ} {R r : ℝ}
    (hc : Continuous a) (ha : ∀ x ∈ closedBall (0 : X) R, 0 ≤ a x) (hr : 0 < r) :
    0 ≤ deriv (u.mass R a) r := by
  rw [(u.dmass hc R r).deriv]
  exact setIntegral_nonneg measurableSet_closedBall fun x hx =>
    mul_nonneg (mul_nonneg hr.le (mul_nonneg (by norm_num) u.mono.deriv_nonneg)) (ha x hx)

variable [DecidableEq ι]
variable {v : ι → EuclideanSpace ℝ ι → ℝ} {a e h : EuclideanSpace ℝ ι → ℝ} {r R d : ℝ}

theorem flux_left (hv : ∀ i, ContDiff ℝ 1 (v i)) (ha : Continuous a) (hh : Continuous h)
    (hh0 : ∀ x ∈ closedBall (0 : X) R, 0 ≤ h x)
    (hdiv : ∀ x ∈ closedBall (0 : X) R, a x ≤ divergence v x + ‖x‖ * h x)
    (hr : 0 < r) (hrR : r ≤ R) :
    u.mass R a r ≤ (∫ x in closedBall (0 : X) R, u.q r x * radial v x) +
      r * ∫ x in closedBall (0 : X) R, h x := by
  have hk := isCompact_closedBall (0 : X) R
  have hc := ((u.cw r).mul (cdiv hv)).continuousOn.integrableOn_compact (μ := volume) hk
  have hj := ((continuous_const (y := r)).mul hh).continuousOn.integrableOn_compact (μ := volume) hk
  erw [← u.parts hv hr hrR, ← integral_const_mul, ← integral_add hc hj]
  apply integral_mono_ae (((u.cw r).mul ha).continuousOn.integrableOn_compact hk) (hc.add hj)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  change u.w r x * a x ≤ u.w r x * divergence v x + r * h x
  rcases le_total r ‖x‖ with ht|ht
  · rw [(u.outside hr x ht).1, zero_mul, zero_mul, zero_add]
    exact mul_nonneg hr.le (hh0 x hx)
  calc
    _ ≤ u.w r x * (divergence v x + ‖x‖ * h x) :=
      mul_le_mul_of_nonneg_left (hdiv x hx) (u.nonneg _)
    _ ≤ _ := by
      rw [mul_add, ← mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (norm_nonneg x) (u.upper _)).trans ht) (hh0 x hx))

omit [DecidableEq ι] in
theorem flux_right (hv : ∀ i, ContDiff ℝ 1 (v i)) (ha : Continuous a) (he : Continuous e)
    (ha0 : ∀ x ∈ closedBall (0 : X) R, 0 ≤ a x) (he0 : ∀ x ∈ closedBall (0 : X) R, 0 ≤ e x)
    (hrad : ∀ x ∈ closedBall (0 : X) R, d * radial v x ≤ ‖x‖ ^ 2 * (a x + d * e x))
    (hd : 0 < d) (hr : 0 < r) :
    d * (∫ x in closedBall (0 : X) R, u.q r x * radial v x) ≤
    r * deriv (u.mass R a) r + d * r * deriv (u.mass R e) r := by
  have hk := isCompact_closedBall (0 : X) R
  have hc := ((continuous_const (y := r)).mul (u.cq (ι := ι) r))
  have h1 := ((hc.mul ha).continuousOn.integrableOn_compact (μ := volume) hk).const_mul r
  have h2 := ((hc.mul he).continuousOn.integrableOn_compact (μ := volume) hk).const_mul (d*r)
  erw [(u.dmass ha R r).deriv, (u.dmass he R r).deriv,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
  apply integral_mono_ae ((((u.cq r).mul (crad hv)).continuousOn.integrableOn_compact hk).const_mul d)
    (h1.add h2)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  change d * (u.q r x * radial v x) ≤ r * (r * u.q r x * a x) + d * r * (r * u.q r x * e x)
  rcases le_total r ‖x‖ with ht|ht
  · simp [(u.outside hr x ht).2]
  have hq : 0 ≤ u.q r x := mul_nonneg (by norm_num) u.mono.deriv_nonneg
  calc
    _ = u.q r x * (d * radial v x) := by ring
    _ ≤ u.q r x * (r ^ 2 * (a x + d * e x)) := by
      apply mul_le_mul_of_nonneg_left ((hrad x hx).trans _) hq
      exact mul_le_mul_of_nonneg_right (by gcongr) (add_nonneg (ha0 x hx) (mul_nonneg hd.le (he0 x hx)))
    _ = _ := by ring

theorem smooth_bound (hv : ∀ i, ContDiff ℝ 1 (v i))
    (ha : Continuous a) (he : Continuous e) (hh : Continuous h)
    (ha0 : ∀ x ∈ closedBall (0 : X) R, 0 ≤ a x) (he0 : ∀ x ∈ closedBall (0 : X) R, 0 ≤ e x)
    (hh0 : ∀ x ∈ closedBall (0 : X) R, 0 ≤ h x)
    (hdiv : ∀ x ∈ closedBall (0 : X) R, a x ≤ divergence v x + ‖x‖ * h x)
    (hrad : ∀ x ∈ closedBall (0 : X) R, d * radial v x ≤ ‖x‖ ^ 2 * (a x + d * e x))
    (hd : 0 < d) (hr : 0 < r) (hrR : r ≤ R) :
    u.mass R a r ≤ (r/R) ^ d * u.mass R a R +
       d * (u.mass R e R + R * ∫ x in closedBall (0 : X) R, h x) := by
  refine comparison hd hr hrR (setIntegral_nonneg measurableSet_closedBall hh0)
    (u.smoothNonneg he0 r) (fun s _ => (u.dmass ha R s).differentiableAt)
    (fun s _ => (u.dmass he R s).differentiableAt)
    (fun s hs => u.dmass_nonneg he he0 (hr.trans_le hs.1)) ?_
  intro s hs
  have hs0 := hr.trans_le hs.1
  have h₁ := mul_le_mul_of_nonneg_left (u.flux_left hv ha hh hh0 hdiv hs0 hs.2) hd.le
  have h₂ := u.flux_right hv ha he ha0 he0 hrad hd hs0
  linarith only [h₁, h₂]

def approx (m : ℕ) : Cut where
  ψ t := Real.smoothTransition (m * t)
  smooth := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  mono _ _ h := Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  nonneg _ := Real.smoothTransition.nonneg _
  upper _ := Real.smoothTransition.le_one _
  vanish _ ht := Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ht)

omit [DecidableEq ι] in
theorem limit (ha : Continuous a) (hr : 0 < r) (hrR : r ≤ R) :
    Tendsto (fun m => (approx m).mass R a r) atTop (𝓝 (∫ x in ball (0 : X) r, a x)) := by
  let S : Set X := closedBall 0 R
  have hs : ball (0 : X) r ⊆ S := ball_subset_closedBall.trans (closedBall_subset_closedBall hrR)
  have heq : (∫ x in S, (ball (0 : X) r).indicator a x) = ∫ x in ball (0 : X) r, a x := by
    rw [setIntegral_indicator measurableSet_ball, inter_eq_self_of_subset_right hs]
  rw [← heq]
  apply tendsto_integral_of_dominated_convergence (fun x => |a x|)
    (fun m => (((approx m).cw r).mul ha).aestronglyMeasurable)
    (ha.abs.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  · intro m
    refine Eventually.of_forall fun x => ?_
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ (approx m).w r x from (approx m).nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((approx m).upper _)
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ ball (0 : X) r
    · rw [indicator_of_mem hx]
      have hp : 0 < r^2 - ‖x‖^2 := by
        simp [mem_ball] at hx
        exact sub_pos.mpr (by gcongr)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / (r^2 - ‖x‖^2)))] with m hm
      change a x = Real.smoothTransition (m * (r^2 - ‖x‖^2)) * a x
      rw [Real.smoothTransition.one_of_one_le ((div_le_iff₀ hp).mp hm), one_mul]
    · rw [indicator_of_notMem hx]
      simp [mem_ball] at hx
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun m => by
        change 0 = (approx m).w r x * a x
        rw [((approx m).outside hr x hx).1, zero_mul])

variable [Nonempty ι]

omit [DecidableEq ι] in
theorem ball_eq_closed (a : X → ℝ) (r : ℝ) :
    (∫ x in ball (0 : X) r, a x) = ∫ x in closedBall (0 : X) r, a x := by
  apply setIntegral_congr_set
  have hz : ∀ᵐ x ∂volume, x ∉ sphere (0 : X) r := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using Measure.addHaar_sphere volume (0 : X) r
  filter_upwards [hz] with x hx
  simp only [mem_sphere] at hx
  exact (show dist x 0 < r ↔ dist x 0 ≤ r from lt_iff_le_and_ne.trans (and_iff_left hx))

theorem two_balls (hv : ∀ i, ContDiff ℝ 1 (v i))
    (ha : Continuous a) (he : Continuous e) (hh : Continuous h)
    (ha0 : ∀ x ∈ closedBall (0 : X) R, 0 ≤ a x) (he0 : ∀ x ∈ closedBall (0 : X) R, 0 ≤ e x)
    (hh0 : ∀ x ∈ closedBall (0 : X) R, 0 ≤ h x)
    (hdiv : ∀ x ∈ closedBall (0 : X) R, a x ≤ divergence v x + ‖x‖ * h x)
    (hrad : ∀ x ∈ closedBall (0 : X) R, d * radial v x ≤ ‖x‖ ^ 2 * (a x + d * e x))
    (hd : 0 < d) (hr : 0 < r) (hrR : r ≤ R) :
    (∫ x in closedBall (0 : X) r, a x) ≤ (r/R) ^ d * (∫ x in closedBall (0 : X) R, a x) +
       d * ((∫ x in closedBall (0 : X) R, e x) + R * ∫ x in closedBall (0 : X) R, h x) := by
  rw [← ball_eq_closed a r, ← ball_eq_closed a R, ← ball_eq_closed e R]
  have hR := hr.trans_le hrR
  exact le_of_tendsto_of_tendsto' (limit ha hr hrR)
    (((limit ha hR le_rfl).const_mul _).add
      (((limit he hR le_rfl).add_const _).const_mul _))
    (fun m => (approx m).smooth_bound hv ha he hh ha0 he0 hh0 hdiv hrad hd hr hrR)
end Cut

open Matrix
variable [DecidableEq ι] [Nonempty ι]
def trace (B : ι → ι → X → ℝ) (x : X) := ∑ i, B i i x
def divNorm (B : ι → ι → X → ℝ) (x : X) :=
  ‖(WithLp.toLp 2 (Divergence.columnDiv (fun i => EuclideanSpace.single i (1 : ℝ)) B x) : X)‖

/-- Revised Lemma 3.2 for globally C¹ fields, as used in the descent. Only
nonnegativity of the trace and the quadratic form upper bound are needed. -/
theorem matrix_growth {B : ι → ι → X → ℝ} {e : X → ℝ} {r R d : ℝ}
    (hB : ∀ i j, ContDiff ℝ 1 (B i j)) (he : Continuous e)
    (ht : ∀ x ∈ closedBall (0 : X) R, 0 ≤ trace B x)
    (he0 : ∀ x ∈ closedBall (0 : X) R, 0 ≤ e x)
    (hform : ∀ x ∈ closedBall (0 : X) R, ∀ w : ι → ℝ, w ⬝ᵥ w = 1 →
      w ⬝ᵥ (Matrix.of (fun i j => B i j x) *ᵥ w) ≤ trace B x / d + e x)
    (hd : 0 < d) (hr : 0 < r) (hrR : r ≤ R) :
    (∫ x in closedBall (0 : X) r, trace B x) ≤ (r/R) ^ d * (∫ x in closedBall (0 : X) R, trace B x) +
       d * ((∫ x in closedBall (0 : X) R, e x) + R * ∫ x in closedBall (0 : X) R, divNorm B x) :=
  Cut.two_balls (Flux.contDiff_V hB) (continuous_finsetSum _ fun i _ => (hB i i).continuous)
    he (Flux.continuous_divNorm hB) ht he0 (fun _ _ => norm_nonneg _)
    (fun x _ => Flux.trace_le hB x) (fun x hx => Flux.radial_le (B := B) hd x (hform x hx))
    hd hr hrR
