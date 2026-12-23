import Hessian.TW2Green
import Hessian.Growth
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The integral of a radial derivative on a ball is nonnegative when
the Laplacian is nonnegative. First prove this with smooth radial cutoffs,
then pass to the ball and differentiate the rescaled averages. -/
open MeasureTheory Filter Topology Set Metric
open Hessian.Growth
noncomputable section
namespace TW2
variable {n : ℕ} {u : FieldFn n}

private theorem radial_nonneg {v : Fin n → FieldFn n}
    (hv : ∀ i, ContDiff ℝ 1 (v i)) (h : ∀ x, 0 ≤ Cut.divergence v x) :
    0 ≤ ∫ z in ball (0 : Space n) 1, Cut.radial v z := by
  apply ge_of_tendsto' (Cut.limit (Cut.crad hv) zero_lt_one le_rfl)
  intro m
  let c := Cut.approx m
  let F := c.mass 1 (Cut.radial v)
  have hd (r : ℝ) := c.dmass (Cut.crad hv) 1 r
  have hmono : MonotoneOn F (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r _ => (hd r).continuousAt.continuousWithinAt)
      (fun r _ => (hd r).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    rw [interior_Icc] at hr
    rw [show deriv F r = _ from (hd r).deriv]
    simp_rw [mul_assoc]
    rw [integral_const_mul, ← c.parts hv hr.1 hr.2.le]
    exact mul_nonneg hr.1.le (integral_nonneg fun z => mul_nonneg (c.nonneg _) (h z))
  have hz : F 0 = 0 := by
    have he (z : Space n) : c.w 0 z = 0 :=
      c.vanish _ (by simp)
    simp [F, Cut.mass, he]
  exact hz.ge.trans (hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_le_one)

private def scaledInt (u : FieldFn n) (t : ℝ) := ∫ z in ball (0 : Space n) 1, u (t • z)

private theorem scaled_deriv (hu : ContDiff ℝ 2 u) (t : ℝ) :
    HasDerivAt (scaledInt u)
      (∫ z in ball (0 : Space n) 1, fderiv ℝ u (t • z) z) t := by
  let D := fun (s : ℝ) (z : Space n) => fderiv ℝ u (s • z) z
  have hd := hu.continuous_fderiv (by norm_num)
  have hc : Continuous (Function.uncurry D) :=
    (hd.comp (continuous_fst.smul continuous_snd)).clm_apply continuous_snd
  have hF (s : ℝ) : Continuous (fun z : Space n => u (s • z)) :=
    hu.continuous.comp (by fun_prop)
  have hk := isCompact_closedBall (0 : Space n) 1
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod hk).exists_bound_of_continuousOn hc.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s z => u (s • z)) (F' := D) (bound := fun _ => C)
    (μ := volume.restrict (ball (0 : Space n) 1)) (closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    (((hF t).continuousOn.integrableOn_compact hk).mono_set ball_subset_closedBall)
    ((hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (((continuous_const (y := C)).continuousOn.integrableOn_compact hk).mono_set
      ball_subset_closedBall) (Eventually.of_forall ?_)).2
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact fun s hs => hC (s,z) ⟨hs,ball_subset_closedBall hz⟩
  · intro z s _
    have hx : HasDerivAt (fun a : ℝ => a • z) z s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const z
    exact (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hx

private theorem scaled_nondecreasing (hu : ContDiff ℝ 2 u) (hΔ : ∀ z, 0 ≤ F 1 u z)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ deriv (scaledInt u) t := by
  let v := fun (i : Fin n) (z : Space n) => dir (basisVec i) u (t • z)
  have hd (i : Fin n) : ContDiff ℝ 1 (dir (basisVec i) u) :=
    (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hv (i : Fin n) : ContDiff ℝ 1 (v i) := (hd i).comp (contDiff_id.const_smul t)
  have hz (z : Space n) : Cut.radial v z = fderiv ℝ u (t • z) z := by
    have he : ∑ i : Fin n, z i • basisVec i = z := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basisVec]
        using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z
    have hs := congrArg (fderiv ℝ u (t • z)) he
    simp only [map_sum, map_smul, smul_eq_mul] at hs
    exact (Finset.sum_congr rfl fun i _ => mul_comm (v i z) (z i)).trans hs
  have hdiv (z : Space n) : Cut.divergence v z = t * F 1 u (t • z) := by
    have ht' : HasFDerivAt (fun y : Space n => t • y)
        (t • ContinuousLinearMap.id ℝ (Space n)) z :=
      (hasFDerivAt_id (𝕜 := ℝ) z).fun_const_smul t
    simp only [Cut.divergence, F, minors, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hc := (((hd i).differentiable one_ne_zero _).hasFDerivAt.comp z ht').fderiv
    change fderiv ℝ (dir (basisVec i) u ∘ (fun y : Space n => t • y)) z (basisVec i) = _
    rw [hc, ← dir_dir isOpen_univ hu.contDiffOn (mem_univ _) i i]
    simp [dir]
  rw [(scaled_deriv hu t).deriv]
  simp_rw [← hz]
  exact radial_nonneg hv fun z => (mul_nonneg ht (hΔ _)).trans_eq (hdiv z).symm

private theorem scaled_integral (u : FieldFn n) {t : ℝ} (ht : 0 < t) :
    scaledInt u t = (t ^ n)⁻¹ * ∫ y in ball (0 : Space n) t, u y := by
  have he : (ball (0 : Space n) 1).indicator (fun z => u (t • z)) =
      fun z => (ball 0 t).indicator u (t • z) := by
    have hm (z : Space n) : t • z ∈ ball (0 : Space n) t ↔ z ∈ ball 0 1 := by
      rw [mem_ball, mem_ball, dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht]
      simpa only [mul_one] using (mul_lt_mul_iff_right₀ ht (b := ‖z‖) (c := (1 : ℝ)))
    funext z
    by_cases hz : z ∈ ball 0 1
    · rw [indicator_of_mem hz, indicator_of_mem ((hm z).mpr hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt (hm z).mp hz)]
  rw [scaledInt, ← integral_indicator measurableSet_ball, he,
    Measure.integral_comp_smul_of_nonneg volume ((ball 0 t).indicator u) t (hR := ht.le),
    smul_eq_mul, show Module.finrank ℝ (Space n) = n by simp [Space],
    integral_indicator measurableSet_ball]

private theorem scaled_size (h₀ : ∀ z, u z ≤ 0) {t : ℝ} (ht : 0 < t) :
    size (ball 0 t) u / volume.real (ball (0 : Space n) t) =
    -scaledInt u t / volume.real (ball (0 : Space n) 1) := by
  have hvol : volume.real (ball (0 : Space n) 1) =
      (t ^ n)⁻¹ * volume.real (ball (0 : Space n) t) := by
    simpa only [scaledInt, setIntegral_one_eq_measureReal] using
      scaled_integral (n := n) (fun _ => 1) ht
  have hu (x : Space n) := abs_of_nonpos (h₀ x)
  simp_rw [size, hu, integral_neg, scaled_integral u ht, hvol, ← mul_neg]
  exact (mul_div_mul_left _ _ (by positivity : (t ^ n)⁻¹ ≠ 0)).symm

/-- The averages of the absolute value of a nonpositive smooth subharmonic
function on concentric balls decrease with the radius. -/
theorem size_mean_mono (hu : ContDiff ℝ 2 u) (hΔ : ∀ z, 0 ≤ F 1 u z) (h₀ : ∀ z, u z ≤ 0)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    size (ball 0 R) u / volume.real (ball (0 : Space n) R) ≤
    size (ball 0 r) u / volume.real (ball (0 : Space n) r) := by
  have hm : MonotoneOn (scaledInt u) (Icc r R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (scaled_deriv hu t).continuousAt.continuousWithinAt)
      (fun t _ => (scaled_deriv hu t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have h : t ∈ Icc r R := interior_subset ht
    exact scaled_nondecreasing hu hΔ (hr.le.trans h.1)
  rw [scaled_size h₀ (hr.trans_le hrR), scaled_size h₀ hr]
  exact div_le_div_of_nonneg_right
    (neg_le_neg (hm (left_mem_Icc.mpr hrR) (right_mem_Icc.mpr hrR) hrR))
    measureReal_nonneg

end TW2
