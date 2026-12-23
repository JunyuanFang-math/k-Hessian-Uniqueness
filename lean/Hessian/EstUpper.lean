import Hessian.EstCutoff
import Hessian.Cutoff

/-! An interior upper bound for smooth k-convex functions.
A radial average is nondecreasing in its scale by the sign of the Laplacian. -/
open MeasureTheory Set Filter Topology Metric
open Hessian.Growth
noncomputable section
namespace TW2

variable {n k : ℕ} {U V : Set (Space n)} {u : FieldFn n}

def transition : Cut where
  ψ := Real.smoothTransition
  smooth := Real.smoothTransition.contDiff
  mono := Real.smoothTransition.monotone
  nonneg := Real.smoothTransition.nonneg
  upper := Real.smoothTransition.le_one
  vanish := fun _ h => Real.smoothTransition.zero_of_nonpos h

theorem weight_nonneg (r : ℝ) (z : Space n) : 0 ≤ transition.q r z :=
  mul_nonneg (by norm_num) transition.mono.deriv_nonneg

/-- Choose a radius for which the nonnegative radial weight is positive at the center. -/
theorem positive_weight (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      0 < ∫ z in closedBall (0 : Space n) 1, transition.q r z := by
  obtain ⟨a, ha, hd⟩ := exists_deriv_eq_slope transition.ψ zero_lt_one
    transition.smooth.continuous.continuousOn
    (transition.smooth.differentiable one_ne_zero).differentiableOn
  have hda : deriv transition.ψ a = 1 := by
    simpa only [transition, Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero,
      div_one] using hd
  let r := Real.sqrt a
  have hr : 0 < r := Real.sqrt_pos.mpr ha.1
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr ha.2.le
  have hq0 : transition.q r (0 : Space n) ≠ 0 := by
    simp [Cut.q, r, Real.sq_sqrt ha.1.le, hda]
  have hout (z : Space n) (hz : z ∉ closedBall (0 : Space n) 1) : transition.q r z = 0 := by
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    exact (transition.outside hr z (hr1.trans hz.le)).2
  have hc : HasCompactSupport (transition.q r : Space n → ℝ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) 1)
      (fun z hz => Classical.byContradiction fun hn => hz (hout z hn))
  refine ⟨r, hr, hr1, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  exact (transition.cq r).integral_pos_of_hasCompactSupport_nonneg_ne_zero hc
    (weight_nonneg r) hq0

def meanAt (r : ℝ) (u : FieldFn n) (x : Space n) (t : ℝ) :=
  ∫ z in closedBall (0 : Space n) 1, transition.q r z * u (x + t • z)

private theorem mean_deriv (hu : ContDiff ℝ 2 u) (r : ℝ) (x : Space n) (t : ℝ) :
    HasDerivAt (meanAt r u x)
      (∫ z in closedBall (0 : Space n) 1,
        transition.q r z * fderiv ℝ u (x + t • z) z) t := by
  let D := fun (s : ℝ) (z : Space n) => transition.q r z * fderiv ℝ u (x + s • z) z
  have hd := hu.continuous_fderiv (by norm_num)
  have hc : Continuous (Function.uncurry D) :=
    ((transition.cq r).comp continuous_snd).mul
      ((hd.comp (continuous_const.add (continuous_fst.smul continuous_snd))).clm_apply continuous_snd)
  have hF (s : ℝ) : Continuous (fun z : Space n => transition.q r z * u (x + s • z)) :=
    (transition.cq r).mul (hu.continuous.comp (by fun_prop))
  have hk := isCompact_closedBall (0 : Space n) 1
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod hk).exists_bound_of_continuousOn hc.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s z => transition.q r z * u (x + s • z)) (F' := D) (bound := fun _ => C)
    (μ := volume.restrict (closedBall (0 : Space n) 1)) (closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).continuousOn.integrableOn_compact hk)
    ((hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ ((continuous_const (y := C)).continuousOn.integrableOn_compact hk)
    (Eventually.of_forall ?_)).2
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact fun s hs => hC (s,z) ⟨hs,hz⟩
  · intro z s _
    have hx : HasDerivAt (fun a : ℝ => x + a • z) z s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const z).const_add x
    exact (((hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hx).const_mul
      (transition.q r z))

/-- Integration by parts converts the derivative of the radial average to
a nonnegative multiple of the Laplacian. -/
private theorem mean_deriv_nonneg (hu : ContDiff ℝ 2 u) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (x : Space n) {t : ℝ} (ht : 0 ≤ t)
    (hΔ : ∀ z ∈ closedBall (0 : Space n) 1, 0 ≤ F 1 u (x + t • z)) :
    0 ≤ deriv (meanAt r u x) t := by
  let v := fun (i : Fin n) (z : Space n) => dir (basisVec i) u (x + t • z)
  have hd (i : Fin n) : ContDiff ℝ 1 (dir (basisVec i) u) :=
    (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hv (i : Fin n) : ContDiff ℝ 1 (v i) :=
    (hd i).comp (contDiff_const.add (contDiff_id.const_smul t))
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
  rw [(mean_deriv hu r x t).deriv]
  simp_rw [← hz]
  rw [← transition.parts hv hr hr1]
  apply setIntegral_nonneg measurableSet_closedBall
  intro z hz'
  rw [hdiv]
  exact mul_nonneg (transition.nonneg _) (mul_nonneg ht (hΔ z hz'))

theorem meanAt_mono (hu : ContDiff ℝ 2 u) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (x : Space n) {δ : ℝ} (_hδ : 0 < δ)
    (hΔ : ∀ t ∈ Icc (0 : ℝ) δ, ∀ z ∈ closedBall (0 : Space n) 1, 0 ≤ F 1 u (x + t • z)) :
    MonotoneOn (meanAt r u x) (Icc (0 : ℝ) δ) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun t _ => (mean_deriv hu r x t).continuousAt.continuousWithinAt
  · exact fun t _ => (mean_deriv hu r x t).differentiableAt.differentiableWithinAt
  · intro t ht
    have h : t ∈ Icc 0 δ := interior_subset ht
    exact mean_deriv_nonneg hu hr hr1 x h.1 (hΔ t h)

theorem mean_lower (hu : ContDiff ℝ 2 u) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (x : Space n) {δ : ℝ} (hδ : 0 < δ)
    (hΔ : ∀ t ∈ Icc (0 : ℝ) δ, ∀ z ∈ closedBall (0 : Space n) 1, 0 ≤ F 1 u (x + t • z)) :
    (∫ z in closedBall (0 : Space n) 1, transition.q r z) * u x ≤ meanAt r u x δ := by
  have hm := meanAt_mono hu hr hr1 x hδ hΔ
  have h := hm (left_mem_Icc.mpr hδ.le) (right_mem_Icc.mpr hδ.le) hδ.le
  simpa only [meanAt, zero_smul, add_zero, integral_mul_const] using h

private theorem mean_upper (hu : ContDiff ℝ 2 u) (hi : Integrable u)
    (r : ℝ) (x : Space n) {δ : ℝ} (hδ : 0 < δ) {B : ℝ}
    (hb : ∀ z ∈ closedBall (0 : Space n) 1, ‖transition.q r z‖ ≤ B) :
    meanAt r u x δ ≤ B * ((δ^n)⁻¹ * ∫ y, |u y|) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb _ (mem_closedBall_self zero_le_one))
  have hq : Continuous (fun z : Space n => transition.q r z * u (x + δ • z)) :=
    (transition.cq r).mul (hu.continuous.comp (by fun_prop))
  have hint : Integrable (fun z => |u (x + δ • z)|) :=
    (hi.abs.comp_add_left x).comp_smul hδ.ne'
  calc
    _ ≤ ∫ z in closedBall (0 : Space n) 1, B * |u (x + δ • z)| := by
      apply setIntegral_mono_on (hq.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
        (hint.const_mul B).integrableOn measurableSet_closedBall
      intro z hz
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hb z hz) (abs_nonneg _))
    _ ≤ ∫ z, B * |u (x + δ • z)| :=
      setIntegral_le_integral (hint.const_mul B)
        (Eventually.of_forall fun _ => mul_nonneg hB (abs_nonneg _))
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
        (fun z => |u (x + z)|) δ (hR := hδ.le), smul_eq_mul,
        integral_add_left_eq_self (fun z => |u z|) x,
        show Module.finrank ℝ (Space n) = n by simp [Space]]

/-- Extend smoothly near a compact interior patch without increasing the L¹ norm. -/
private theorem extend_window (hU : IsOpen U) (hV : Interior V U)
    (hu : ContDiffOn ℝ 2 u U) (hi : IntegrableOn u U volume) :
    ∃ g : FieldFn n, ContDiff ℝ 2 g ∧ Integrable g ∧ (∫ z, |g z|) ≤ size U u ∧
      ∀ y ∈ V, g y = u y ∧ F 1 g y = F 1 u y := by
  obtain ⟨W, φ, _, hW, hφ, hs, hp, hone, _⟩ := cutoff_exists hU hV
  let g := fun z => φ z * u z
  have hgs : tsupport g ⊆ W := tsupport_mul_subset_left.trans hs
  have hc : HasCompactSupport g :=
    hW.compact.of_isClosed_subset (isClosed_tsupport _) (hgs.trans subset_closure)
  have hg : ContDiff ℝ 2 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ U
    · exact hφ.contDiffAt.mul (hu.contDiffAt (hU.mem_nhds hz))
    · have he := notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hW.sub (hgs h)))
      exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq he
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hc
  refine ⟨g, hg, hgi, ?_, ?_⟩
  · have hout (z) (hz : z ∉ U) : |g z| = 0 := by
      have h := image_eq_zero_of_notMem_tsupport (f := g) (fun h => hz (hW.sub (hgs h)))
      rw [h, abs_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    apply setIntegral_mono_on hgi.abs.integrableOn hi.abs hU.measurableSet
    intro z _
    simp only [g, abs_mul, abs_of_nonneg (hp z).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp z).2
  · intro y hy
    have he : g =ᶠ[𝓝 y] u := by
      filter_upwards [hV.isOpen.mem_nhds hy] with z hz
      exact show φ z * u z = u z by rw [hone z hz, one_mul]
    refine ⟨he.eq_of_nhds, ?_⟩
    unfold F hess
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

/-- Uniform interior upper estimate. Only the sign of the first Hessian is needed. -/
theorem interior_upper (hk : 1 ≤ k) (hU : IsOpen U) (hV : Interior V U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, SmoothK k U u → IntegrableOn u U volume →
      ∀ x ∈ V, u x ≤ C * size U u := by
  obtain ⟨W, hW, hVW⟩ := inside_window hU hV.compact hV.inside
  obtain ⟨δ, hδ, hδW⟩ := hV.compact.exists_cthickening_subset_open hW.isOpen hVW
  obtain ⟨r, hr, hr1, hA⟩ := positive_weight n
  let A := ∫ z in closedBall (0 : Space n) 1, transition.q r z
  have hA' : 0 < A := hA
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space n) 1).exists_bound_of_continuousOn
    (transition.cq r).continuousOn
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB _ (mem_closedBall_self zero_le_one))
  refine ⟨B * (δ^n)⁻¹ / A, by positivity, ?_⟩
  intro u hu hi x hx
  obtain ⟨g, hg, hgi, hgsize, he⟩ := extend_window hU hW hu.1 hi
  have hΔ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) δ) (z : Space n)
      (hz : z ∈ closedBall (0 : Space n) 1) : 0 ≤ F 1 g (x + t • z) := by
    have hm : x + t • z ∈ W := by
      apply hδW
      apply closedBall_subset_cthickening (subset_closure hx) δ
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      rw [mem_closedBall, dist_zero_right] at hz
      exact (mul_le_of_le_one_right ht.1 hz).trans ht.2
    rw [(he _ hm).2]
    exact (hu.2 _ (hW.sub hm)).2 1 le_rfl hk
  have h := (mean_lower hg hr hr1 x hδ hΔ).trans (mean_upper hg hgi r x hδ hB)
  rw [(he x (hVW (subset_closure hx))).1] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hA', mul_comm (u x), mul_assoc B]
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hgsize (by positivity)) hb)

end TW2
