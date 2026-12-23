import Hessian.RegKernelLocal
import Hessian.EstUpper
import Hessian.TW2Bridge

/-! Smoothness and admissibility of weighted radial averages. The kernel
is defined using the Euclidean norm and pulled back to the product space
only for the local cone argument. -/
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped Convolution ContDiff
noncomputable section
namespace Hessian
open TW2Bridge
variable {n k : ℕ} {r t c : ℝ}
local notation "Y" => TW2.Space n
local notation "X" => Point n

private def radialKernel (r t c : ℝ) (y : X) :=
  c * (t ^ n)⁻¹ * TW2.transition.q r ((-t⁻¹) • (coord n).symm y)

private theorem radialKernel_smooth : ContDiff ℝ ∞ (radialKernel r t c : X → ℝ) := by
  have hd : ContDiff ℝ ∞ (deriv TW2.transition.ψ) :=
    (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2
  exact contDiff_const.mul (contDiff_const.mul (hd.comp
    (contDiff_const.sub (ContDiff.norm_sq ℝ ((coord n).symm.contDiff.const_smul (-t⁻¹))))))

private theorem radialKernel_compact (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t) :
    HasCompactSupport (radialKernel r t c : X → ℝ) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Y) t).image (coord n).continuous)
  intro y hy
  refine ⟨(coord n).symm y, ?_, (coord n).apply_symm_apply y⟩
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  have hq : r ≤ ‖(-t⁻¹) • (coord n).symm y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos ht]
    exact hr1.trans ((le_inv_mul_iff₀ ht).mpr (by simpa using h.le))
  exact hy (by rw [radialKernel, (TW2.transition.outside hr _ hq).2, mul_zero])

private theorem radialKernel_convolution (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t)
    (c : ℝ) (f : Y → ℝ) :
    ((radialKernel r t c ⋆[lsmul ℝ ℝ,volume] (f ∘ (coord n).symm)) ∘ coord n) =
      (fun x => c * TW2.meanAt r f x t) := by
  funext x
  let g := fun z : Y => TW2.transition.q r z * f (x + t • z)
  have hmean : TW2.meanAt r f x t = ∫ z, g z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    exact mul_eq_zero_of_left (TW2.transition.outside hr _ (hr1.trans hz.le)).2 _
  calc
    _ = ∫ z : Y, radialKernel r t c (coord n z) * f (x-z) := by
      rw [Function.comp_apply, convolution_def, ← (coord_volume n).integral_comp
        (coord n).toHomeomorph.measurableEmbedding]
      simp only [lsmul_apply, smul_eq_mul, Function.comp_apply, map_sub,
        ContinuousLinearEquiv.symm_apply_apply]
    _ = c * (t ^ n)⁻¹ * ∫ z, g ((-t⁻¹) • z) := by
      rw [← integral_const_mul]
      simp only [radialKernel, ContinuousLinearEquiv.symm_apply_apply, g, neg_smul,
        smul_neg, smul_inv_smul₀ ht.ne', sub_eq_add_neg, mul_assoc]
    _ = _ := by
      rw [Measure.integral_comp_smul, show Module.finrank ℝ Y = n by simp [TW2.Space],
        abs_inv, abs_pow, abs_neg, abs_inv, abs_of_pos ht, inv_pow, inv_inv, smul_eq_mul,
        hmean]
      field_simp

/-- Positive multiples of the radial means are smooth and k-convex
on the whole space, including at centers where the original field is infinite. -/
theorem radial_smooth_cone {u : FieldOn (univ : Set X)} {f : Y → ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Phi k u) (hn : ∀ x, u x ≤ 0)
    (hf : ∀ᵐ x ∂volume, u ⟨coord n x,mem_univ _⟩ = (f x : EReal))
    {r t c : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t) (hc : 0 < c) :
    ContDiff ℝ ∞ (fun x => c * TW2.meanAt r f x t) ∧
      ∀ x, TW2.Cone k (TW2.hess (fun x => c * TW2.meanAt r f x t) x) := by
  let v := f ∘ (coord n).symm
  have hv : ∀ᵐ y ∂volume, u ⟨y,mem_univ _⟩ = (v y : EReal) := by
    filter_upwards [(coord_symm_volume n).quasiMeasurePreserving.ae hf] with y hy
    simpa only [v, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hy
  have hp (y : X) : 0 ≤ radialKernel r t c y :=
    mul_nonneg (by positivity) (TW2.weight_nonneg _ _)
  obtain ⟨hs,ha⟩ := Approx.global_convolution hk hkn hu hn hv radialKernel_smooth
    (radialKernel_compact hr hr1 ht) hp
  rw [← radialKernel_convolution hr hr1 ht c f]
  have h := (smoothK_iff (Ω := univ) isOpen_univ k _).mpr
    (fun y _ => ⟨hs.contDiffAt.of_le (by simp),ha y⟩)
  exact ⟨hs.comp (coord n).contDiff,fun x => h.2 x (mem_univ _)⟩

end Hessian
