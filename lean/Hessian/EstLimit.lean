import Hessian.EstPower
import Hessian.TW2Gradient

/-! Removing the regularization of the gradient power on an interior set. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W K : Set (Space n)} {u φ : FieldFn n} {p ε : ℝ}

lemma gp_limit (hU : IsOpen U) (hV : Interior V U) (hu : ContDiffOn ℝ 2 u U)
    (hp : 0 ≤ p) (j : ℕ) :
    Tendsto (fun ε : ℝ => ∫ x in V, gp ε p u x * F j u x) (𝓝[>] 0)
      (𝓝 (gradMass j p V u)) := by
  have hi {ε : ℝ} (he : 0 < ε) := hV.int
    ((gp_cd hU hu he p).continuousOn.mul (continuous_F hU hu j))
  unfold gradMass
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖gp 1 p u x * F j u x‖) ?_ ?_ (hi zero_lt_one).norm ?_
  · filter_upwards [self_mem_nhdsWithin] with ε he using (hi he).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)] with ε hε he
    apply Eventually.of_forall
    intro x
    have hh : 0 < ε := hε
    rw [norm_mul,norm_mul,Real.norm_eq_abs (gp ε p u x),Real.norm_eq_abs (gp 1 p u x),
      abs_of_pos (gp_pos hh _ _ _),abs_of_pos (gp_pos zero_lt_one _ _ _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (gs_pos hh u x).le
      (add_le_add he.le le_rfl) (by positivity)) (norm_nonneg _)
  · apply Eventually.of_forall
    intro x
    have h : Tendsto (fun ε : ℝ => gs ε u x) (𝓝[>] 0) (𝓝 (‖fderiv ℝ u x‖ ^ 2)) := by
      simpa only [zero_add,id_eq,gs] using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0:ℝ)) ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).add_const (‖fderiv ℝ u x‖ ^ 2)))
    have he : (‖fderiv ℝ u x‖ ^ 2) ^ (p/2) = ‖fderiv ℝ u x‖ ^ p := by
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rw [← he]
    exact (h.rpow_const (Or.inr (by positivity : 0 ≤ p/2))).mul_const _

lemma gp_limit_zero (hU : IsOpen U) (hV : Interior V U) (hu : ContDiffOn ℝ 2 u U)
    (hp : 0 ≤ p) : Tendsto (fun ε : ℝ => ∫ x in V, gp ε p u x) (𝓝[>] 0)
      (𝓝 (gradMass 0 p V u)) := by
  simpa only [F,minors,mul_one] using gp_limit hU hV hu hp 0

end TW2
