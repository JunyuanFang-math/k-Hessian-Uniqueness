import Hessian.EstCutoff
import Hessian.Growth
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The integral of a radial derivative on a ball is nonnegative when
the Laplacian is nonnegative. First prove this with smooth radial cutoffs,
then pass to the ball and differentiate the rescaled averages. -/
open MeasureTheory Filter Topology Set Metric
open Hessian.Growth
open scoped ENNReal
noncomputable section
namespace TW2
variable {n : ℕ} {u : FieldFn n}

private theorem radial_nonneg {v : Fin n → FieldFn n}
    (hv : ∀ i, ContDiff ℝ 1 (v i)) (h : ∀ x ∈ closedBall (0 : Space n) 1, 0 ≤ Cut.divergence v x) :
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
    exact mul_nonneg hr.1.le (setIntegral_nonneg measurableSet_closedBall fun z hz =>
      mul_nonneg (c.nonneg _) (h z hz))
  have hz : F 0 = 0 := by
    have he (z : Space n) : c.w 0 z = 0 :=
      c.vanish _ (by simp)
    simp [F, Cut.mass, he]
  exact hz.ge.trans (hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_le_one)

variable (x : Space n)
private def scaledInt (x : Space n) (u : FieldFn n) (t : ℝ) := ∫ z in ball (0 : Space n) 1, u (x + t • z)

private theorem scaled_deriv (hu : ContDiff ℝ 2 u) (t : ℝ) :
    HasDerivAt (scaledInt x u)
      (∫ z in ball (0 : Space n) 1, fderiv ℝ u (x + t • z) z) t := by
  let D := fun (s : ℝ) (z : Space n) => fderiv ℝ u (x + s • z) z
  have hd := hu.continuous_fderiv (by norm_num)
  have hc : Continuous (Function.uncurry D) :=
    (hd.comp (continuous_const.add (continuous_fst.smul continuous_snd))).clm_apply continuous_snd
  have hF (s : ℝ) : Continuous (fun z : Space n => u (x + s • z)) :=
    hu.continuous.comp (by fun_prop)
  have hk := isCompact_closedBall (0 : Space n) 1
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod hk).exists_bound_of_continuousOn hc.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s z => u (x + s • z)) (F' := D) (bound := fun _ => C)
    (μ := volume.restrict (ball (0 : Space n) 1)) (closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    (((hF t).continuousOn.integrableOn_compact hk).mono_set ball_subset_closedBall)
    ((hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (((continuous_const (y := C)).continuousOn.integrableOn_compact hk).mono_set
      ball_subset_closedBall) (Eventually.of_forall ?_)).2
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact fun s hs => hC (s,z) ⟨hs,ball_subset_closedBall hz⟩
  · intro z s _
    have hx : HasDerivAt (fun a : ℝ => x + a • z) z s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const z).const_add x
    exact (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hx

private theorem scaled_nondecreasing (hu : ContDiff ℝ 2 u) {t : ℝ} (ht : 0 ≤ t)
    (hΔ : ∀ z ∈ closedBall (0 : Space n) 1, 0 ≤ F 1 u (x + t • z)) : 0 ≤ deriv (scaledInt x u) t := by
  let v := fun (i : Fin n) (z : Space n) => dir (basisVec i) u (x + t • z)
  have hd (i : Fin n) : ContDiff ℝ 1 (dir (basisVec i) u) :=
    (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hv (i : Fin n) : ContDiff ℝ 1 (v i) := (hd i).comp (contDiff_const.add (contDiff_id.const_smul t))
  have hz (z : Space n) : Cut.radial v z = fderiv ℝ u (x + t • z) z := by
    have he : ∑ i : Fin n, z i • basisVec i = z := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basisVec]
        using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z
    have hs := congrArg (fderiv ℝ u (x + t • z)) he
    simp only [map_sum, map_smul, smul_eq_mul] at hs
    exact (Finset.sum_congr rfl fun i _ => mul_comm (v i z) (z i)).trans hs
  have hdiv (z : Space n) : Cut.divergence v z = t * F 1 u (x + t • z) := by
    have ht' : HasFDerivAt (fun y : Space n => x + t • y)
        (t • ContinuousLinearMap.id ℝ (Space n)) z :=
      ((hasFDerivAt_id (𝕜 := ℝ) z).fun_const_smul t).const_add x
    simp only [Cut.divergence, F, minors, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hc := (((hd i).differentiable one_ne_zero _).hasFDerivAt.comp z ht').fderiv
    change fderiv ℝ (dir (basisVec i) u ∘ (fun y : Space n => x + t • y)) z (basisVec i) = _
    rw [hc, ← dir_dir isOpen_univ hu.contDiffOn (mem_univ _) i i]
    simp [dir]
  rw [(scaled_deriv x hu t).deriv]
  simp_rw [← hz]
  exact radial_nonneg hv fun z hz' => (mul_nonneg ht (hΔ z hz')).trans_eq (hdiv z).symm

private theorem scaled_integral (u : FieldFn n) {t : ℝ} (ht : 0 < t) :
    scaledInt x u t = (t ^ n)⁻¹ * ∫ y in ball x t, u y := by
  have he : (ball (0 : Space n) 1).indicator (fun z => u (x + t • z)) =
      fun z => (ball x t).indicator u (x + t • z) := by
    have hm (z : Space n) : x + t • z ∈ ball x t ↔ z ∈ ball 0 1 := by
      rw [mem_ball, mem_ball, dist_eq_norm, add_sub_cancel_left, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht]
      simpa only [mul_one] using (mul_lt_mul_iff_right₀ ht (b := ‖z‖) (c := (1 : ℝ)))
    funext z
    by_cases hz : z ∈ ball 0 1
    · rw [indicator_of_mem hz, indicator_of_mem ((hm z).mpr hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt (hm z).mp hz)]
  rw [scaledInt, ← integral_indicator measurableSet_ball, he,
    Measure.integral_comp_smul_of_nonneg volume (fun z => (ball x t).indicator u (x + z)) t (hR := ht.le),
    integral_add_left_eq_self,
    smul_eq_mul, show Module.finrank ℝ (Space n) = n by simp [Space],
    integral_indicator measurableSet_ball]

/-- Submean inequality on any ball where the Laplacian is nonnegative. -/
theorem average_lower {r : ℝ} (hr : 0 < r) (hu : ContDiff ℝ 2 u)
    (hΔ : ∀ z ∈ ball x r, 0 ≤ F 1 u z) :
    volume.real (ball x r) * u x ≤ ∫ z in ball x r, u z := by
  have hm : MonotoneOn (scaledInt x u) (Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (scaled_deriv x hu t).continuousAt.continuousWithinAt)
      (fun t _ => (scaled_deriv x hu t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    apply scaled_nondecreasing x hu ht.1.le
    intro z hz
    apply hΔ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    rw [mem_closedBall, dist_zero_right] at hz
    exact (mul_le_of_le_one_right ht.1.le hz).trans_lt ht.2
  have h := hm (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  have hvol : volume.real (ball (0 : Space n) 1) =
      (r^n)⁻¹ * volume.real (ball x r) := by
    simpa only [scaledInt, setIntegral_one_eq_measureReal] using
      scaled_integral x (fun _ => 1) hr
  rw [scaled_integral x u hr] at h
  simp only [scaledInt, zero_smul, add_zero, setIntegral_const, smul_eq_mul, hvol, mul_assoc] at h
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (r^n)⁻¹)).mp h

variable {x : Space n} {k : ℕ} {R : ℝ}

private theorem interior_bound (hk : 1 ≤ k) (hu : SmoothK k (ball x R) u)
    (hn : ∀ y ∈ ball x R, u y ≤ 0) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    (∫⁻ y in ball x r, ENNReal.ofReal |u y|) ≤
      ENNReal.ofReal (volume.real (ball x R) * (-u x)) := by
  have hV : Interior (ball x r) (ball x R) :=
    ⟨isOpen_ball, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball hrR)⟩
  obtain ⟨W, φ, _, hW, hφ, hs, _, hone, _⟩ := cutoff_exists isOpen_ball hV
  let g := fun z => φ z * u z
  have hgs : tsupport g ⊆ W := tsupport_mul_subset_left.trans hs
  have hg : ContDiff ℝ 2 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ ball x R
    · exact hφ.contDiffAt.mul (hu.1.contDiffAt (isOpen_ball.mem_nhds hz))
    · have he := notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hW.sub (hgs h)))
      exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq he
  have he (y) (hy : y ∈ ball x r) : g y = u y := by simp [g, hone _ hy]
  have hf (y) (hy : y ∈ ball x r) : 0 ≤ F 1 g y := by
    have h : g =ᶠ[𝓝 y] u := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact he z hz
    unfold F hess
    rw [(h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    exact (hu.2 y (hV.sub hy)).2 1 le_rfl hk
  have hi : IntegrableOn u (ball x r) volume := hV.int hu.1.continuousOn
  have hmean := average_lower x hr hg hf
  rw [he x (mem_ball_self hr), setIntegral_congr_fun measurableSet_ball he] at hmean
  rw [← ofReal_integral_eq_lintegral_ofReal hi.abs (Eventually.of_forall fun _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hneg (y) (hy : y ∈ ball x r) := abs_of_nonpos (hn y (hV.sub hy))
  rw [setIntegral_congr_fun measurableSet_ball hneg,integral_neg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (measureReal_mono hV.sub measure_ball_lt_top.ne)
    (neg_nonneg.mpr (hn x (hV.sub (mem_ball_self hr)))))
  rw [mul_neg]
  exact neg_le_neg hmean

/-- No boundary regularity is needed for integrability on the original ball.
The averages on smaller balls are controlled by the value at the center. -/
theorem input_ball (hk : 1 ≤ k) (hR : 0 < R) (hu : SmoothK k (ball x R) u)
    (hn : ∀ y ∈ ball x R, u y ≤ 0) : Input k (ball x R) u := by
  refine ⟨hu, hn, hu.1.continuousOn.aestronglyMeasurable measurableSet_ball, ?_⟩
  obtain ⟨r, hm, hr, ht⟩ := exists_seq_strictMono_tendsto' hR
  have he : ball x R = ⋃ i, ball x (r i) := by
    refine Subset.antisymm ?_ (iUnion_subset fun i => ball_subset_ball (hr i).2.le)
    intro y hy
    obtain ⟨i,hi⟩ := (ht.eventually_const_lt (mem_ball.mp hy)).exists
    exact mem_iUnion.mpr ⟨i, mem_ball.mpr hi⟩
  have hdir : Directed (· ⊆ ·) (fun i => ball x (r i)) :=
    Monotone.directed_le (fun _ _ hij => ball_subset_ball (hm.monotone hij))
  rw [hasFiniteIntegral_iff_norm, he, setLIntegral_iUnion_of_directed _ hdir]
  simp only [Real.norm_eq_abs]
  exact lt_of_le_of_lt (iSup_le fun i => interior_bound hk hu hn (hr i).1 (hr i).2)
    ENNReal.ofReal_lt_top

end TW2
