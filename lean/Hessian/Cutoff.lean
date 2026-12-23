import Hessian.Rigidity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace
noncomputable section
namespace Hessian.Growth
variable {ι : Type*} [Fintype ι]
local notation "X" => EuclideanSpace ℝ ι

/-! Quantitative growth (revised Lemma 3.2). Use a smooth approximation to the
indicator of a ball to prove the radial flux inequality by integration by parts
in Euclidean coordinates. This avoids a separate surface-measure API. -/

/-- Scalar radial inequality, including non-integral positive exponents. -/
theorem comparison {d : ℝ} (hd : 0 < d) {M E : ℝ → ℝ} {D x R : ℝ}
    (hx : 0 < x) (hxR : x ≤ R) (hD : 0 ≤ D) (hE : 0 ≤ E x)
    (hM' : ∀ r ∈ Icc x R, DifferentiableAt ℝ M r)
    (hE' : ∀ r ∈ Icc x R, DifferentiableAt ℝ E r)
    (hpos : ∀ r ∈ Icc x R, 0 ≤ deriv E r)
    (hflux : ∀ r ∈ Icc x R, d * M r ≤
        r * deriv M r + d * r * (deriv E r + D)) :
    M x ≤ (x / R) ^ d * M R + d * (E R + R * D) := by
  let F := fun r : ℝ => M r / r ^ d + d / x ^ d * (E r + r * D)
  have hdiff : ∀ r ∈ Icc x R, HasDerivAt F
      ((deriv M r * r ^ d - M r * (1 * d * r ^ (d - 1))) / (r ^ d) ^ 2 +
      d / x ^ d * (deriv E r + 1 * D)) r := by
    intro r hr
    have hr0 := hx.trans_le hr.1
    exact ((hM' r hr).hasDerivAt.div ((hasDerivAt_id' r).rpow_const (Or.inl hr0.ne'))
      (Real.rpow_pos_of_pos hr0 d).ne').add
      (((hE' r hr).hasDerivAt.add ((hasDerivAt_id' r).mul_const D)).const_mul _)
  have mono : MonotoneOn F (Icc x R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x R)
      (fun r hr => (hdiff r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hdiff r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hri
    have hr : r ∈ Icc x R := interior_subset hri
    have hr0 := hx.trans_le hr.1
    have hrd := Real.rpow_pos_of_pos hr0 d
    rw [(hdiff r hr).deriv, one_mul, one_mul, Real.rpow_sub hr0, Real.rpow_one]
    apply le_trans _ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hd.le (Real.rpow_pos_of_pos hx d)
          (Real.rpow_le_rpow hx.le hr.1 hd.le)) (add_nonneg (hpos r hr) hD)))
    field_simp
    linarith [hflux r hr]
  have hh := mono (left_mem_Icc.mpr hxR) (right_mem_Icc.mpr hxR) hxR
  have hnonneg : 0 ≤ d / x ^ d * (E x + x * D) := by positivity
  have hmn : M x / x ^ d ≤ F R :=
    (le_add_of_nonneg_right hnonneg).trans hh
  have hR := hx.trans_le hxR
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hx d)] at hmn
  apply hmn.trans_eq
  dsimp [F]
  rw [Real.div_rpow hx.le hR.le]
  field_simp

structure Cut where
  ψ : ℝ → ℝ
  smooth : ContDiff ℝ 1 ψ
  mono : Monotone ψ
  nonneg : ∀ t, 0 ≤ ψ t
  upper : ∀ t, ψ t ≤ 1
  vanish : ∀ t ≤ 0, ψ t = 0

namespace Cut
variable (u : Cut)
def w (r : ℝ) (x : X) := u.ψ (r^2 - ‖x‖^2)
def q (r : ℝ) (x : X) := 2 * deriv u.ψ (r^2 - ‖x‖^2)
def mass (R : ℝ) (a : X → ℝ) (r : ℝ) := ∫ x in closedBall (0 : X) R, u.w r x * a x

theorem cw (r : ℝ) : Continuous (u.w r : X → ℝ) :=
  u.smooth.continuous.comp (continuous_const.sub (continuous_norm.pow 2))
theorem cq (r : ℝ) : Continuous (u.q r : X → ℝ) :=
  continuous_const.mul ((u.smooth.continuous_deriv le_rfl).comp
    (continuous_const.sub (continuous_norm.pow 2)))

theorem outside {r : ℝ} (hr : 0 < r) (x : X) (hx : r ≤ ‖x‖) :
    u.w r x = 0 ∧ u.q r x = 0 := by
  have hw := u.vanish (r^2 - ‖x‖^2) (sub_nonpos.mpr (by gcongr))
  have hmin : IsLocalMin u.ψ (r^2 - ‖x‖^2) :=
    Eventually.of_forall (fun y => hw.le.trans (u.nonneg y))
  exact ⟨hw, by rw [q, hmin.deriv_eq_zero, mul_zero]⟩

set_option maxHeartbeats 800000 in
theorem dmass {a : X → ℝ} (ha : Continuous a) (R r : ℝ) :
    HasDerivAt (u.mass R a) (∫ x in closedBall (0 : X) R, r * u.q r x * a x) r := by
  let D := fun s : ℝ => fun x : X => s * u.q s x * a x
  have hc : Continuous (Function.uncurry D) :=
    (continuous_fst.mul (continuous_const.mul ((u.smooth.continuous_deriv le_rfl).comp
      ((continuous_fst.pow 2).sub (continuous_snd.norm.pow 2))))).mul (ha.comp continuous_snd)
  have hk := isCompact_closedBall (0 : X) R
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r 1).prod hk).exists_bound_of_continuousOn hc.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => u.w s x * a x) (F' := D) (bound := fun _ => C)
    (μ := volume.restrict (closedBall (0 : X) R)) (closedBall_mem_nhds r zero_lt_one)
    (Eventually.of_forall fun s => ((u.cw s).mul ha).aestronglyMeasurable)
    (((u.cw r).mul ha).continuousOn.integrableOn_compact hk)
    (((continuous_const.mul (u.cq r)).mul ha).aestronglyMeasurable) ?_
    ((continuous_const (y := C)).continuousOn.integrableOn_compact hk) (Eventually.of_forall ?_)).2
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact fun s hs => hC (s,x) ⟨hs,hx⟩
  · intro x s _
    have ht := (u.smooth.differentiable one_ne_zero (s^2 - ‖x‖^2)).hasDerivAt
    have hv := (ht.comp s (((hasDerivAt_id' s).pow 2).sub_const (‖x‖^2))).mul_const (a x)
    convert hv using 1
    · rfl
    · dsimp [D, q]
      ring

variable [DecidableEq ι]
def axis (i : ι) : X := EuclideanSpace.single i 1

set_option maxHeartbeats 800000 in
theorem grad (r : ℝ) (x : X) (i : ι) :
    fderiv ℝ (u.w r) x (axis i) = -(u.q r x * x i) := by
  have ht := (u.smooth.differentiable one_ne_zero (r^2 - ‖x‖^2)).hasDerivAt
  have hd := ht.comp_hasFDerivAt x ((hasFDerivAt_id x).norm_sq.const_sub (r^2))
  unfold w q
  rw [show (fun y : X => u.ψ (r^2 - ‖y‖^2)) = u.ψ ∘ (fun y : X => r^2 - ‖id y‖^2) from rfl, hd.fderiv]
  simp [axis, innerSL_apply_apply, EuclideanSpace.inner_single_right]
  ring

set_option maxHeartbeats 600000 in
theorem component {v : X → ℝ} (hv : ContDiff ℝ 1 v) (i : ι) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    (∫ x in closedBall (0 : X) R, u.w r x * fderiv ℝ v x (axis i)) =
    ∫ x in closedBall (0 : X) R, u.q r x * (v x * x i) := by
  let S := closedBall (0 : X) R
  have hk : IsCompact S := isCompact_closedBall _ _
  have ho : ∀ x ∉ S, u.w r x = 0 ∧ u.q r x = 0 := by
    intro x hx
    simp [S, mem_closedBall] at hx
    exact u.outside hr x (hrR.trans hx.le)
  have hc := (hv.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := axis i))
  have hci : Continuous (fun x : X => x i) := (EuclideanSpace.proj i).continuous
  have hi {f : X → ℝ} (hf : Continuous f) (hz : ∀ x ∉ S, f x = 0) :
      Integrable f := by
    have hs : Function.support f ⊆ S :=
      fun x hx => Classical.byContradiction fun hn => hx (hz x hn)
    exact (integrableOn_iff_integrable_of_support_subset (μ := volume) hs).mp
      (hf.continuousOn.integrableOn_compact hk)
  have h1 : Integrable (fun x => u.w r x * fderiv ℝ v x (axis i)) :=
    hi ((u.cw _).mul hc) (fun x hx => by rw [(ho x hx).1, zero_mul])
  have h2 : Integrable (fun x => fderiv ℝ (u.w r) x (axis i) * v x) := by
    simp_rw [grad]
    exact hi (((u.cq _).mul hci).neg.mul hv.continuous)
      (fun x hx => by simp [(ho x hx).2])
  have h3 : Integrable (fun x => u.w r x * v x) :=
    hi ((u.cw _).mul hv.continuous) (fun x hx => by rw [(ho x hx).1, zero_mul])
  have hw : Differentiable ℝ (u.w r : X → ℝ) := fun x =>
    ((u.smooth.differentiable one_ne_zero _).comp x
      ((hasFDerivAt_id x).norm_sq.const_sub (r^2)).differentiableAt)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [(ho x hx).1, zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [(ho x hx).2, zero_mul]),
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 h3 (fun x _ => hw x)
      (fun x _ => hv.differentiable one_ne_zero x), ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [grad]; ring)

def divergence (v : ι → X → ℝ) (x : X) := ∑ i, fderiv ℝ (v i) x (axis i)
def radial (v : ι → X → ℝ) (x : X) := ∑ i, v i x * x i

theorem cdiv {v : ι → X → ℝ} (hv : ∀ i, ContDiff ℝ 1 (v i)) :
    Continuous (divergence v) :=
  continuous_finsetSum _ fun i _ =>
    ((hv i).continuous_fderiv one_ne_zero).clm_apply continuous_const

omit [DecidableEq ι] in
theorem crad {v : ι → X → ℝ} (hv : ∀ i, ContDiff ℝ 1 (v i)) :
    Continuous (radial v) :=
  continuous_finsetSum _ fun i _ =>
    (hv i).continuous.mul (EuclideanSpace.proj i).continuous

theorem parts {v : ι → X → ℝ} (hv : ∀ i, ContDiff ℝ 1 (v i)) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    (∫ x in closedBall (0 : X) R, u.w r x * divergence v x) =
    ∫ x in closedBall (0 : X) R, u.q r x * radial v x := by
  have hk := isCompact_closedBall (0 : X) R
  simp only [divergence, radial, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => u.component (hv i) i hr hrR
  · exact fun i _ => ((u.cq r).mul ((hv i).continuous.mul
      (EuclideanSpace.proj i).continuous)).continuousOn.integrableOn_compact hk
  · exact fun i _ => ((u.cw r).mul (((hv i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).continuousOn.integrableOn_compact hk

end Cut
end Hessian.Growth
