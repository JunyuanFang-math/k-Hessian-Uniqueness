import Hessian.GradientProduct

/-! The quadratic cutoff for the local gradient estimate. -/
open Set Filter Topology Metric Matrix TW2
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Hessian.Gradient

variable {n k : ℕ} {x a : Space n} {r : ℝ}

def cut (a : Space n) (r : ℝ) (x : Space n) := r^2 - ‖x-a‖^2

theorem cut_cd (a : Space n) (r : ℝ) : ContDiff ℝ 2 (cut a r) :=
  contDiff_const.sub (ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const))

theorem cut_dir (a : Space n) (r : ℝ) (v x : Space n) :
    dir v (cut a r) x = -2 * ⟪v, x-a⟫_ℝ := by
  have hd := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).norm_sq.const_sub (r^2)).fderiv
  unfold dir cut
  simp only [id] at hd
  rw [hd]
  simp [inner_sub_right, real_inner_comm, two_smul]
  ring

theorem cut_dir_bound (hx : x ∈ closedBall a r) (v : Space n) :
    |dir v (cut a r) x| ≤ 2*r*‖v‖ := by
  have h : ‖x-a‖ ≤ r := by rw [← dist_eq_norm]; exact mem_closedBall.mp hx
  rw [cut_dir, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2),
    real_inner_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    (by norm_num)

theorem cut_hess (x a : Space n) (r : ℝ) (i l : Fin n) :
    hess (cut a r) x i l = -2 * ⟪basisVec l, basisVec i⟫_ℝ := by
  rw [← dir_dir isOpen_univ (cut_cd a r).contDiffOn (mem_univ x)]
  let L := innerSL ℝ (basisVec l)
  have he : dir (basisVec l) (cut a r) = fun y => -2 * L (y-a) :=
    funext (cut_dir a r (basisVec l))
  have hd := (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)).const_mul (-2)
  rw [he, dir]
  change fderiv ℝ (fun y => -2 * (L ∘ (fun z => id z - a)) y) x (basisVec i) = _
  rw [hd.fderiv]
  rfl

private theorem cut_hess_bound (x a : Space n) (r : ℝ) (i l : Fin n) :
    |hess (cut a r) x i l| ≤ 2 := by
  rw [cut_hess, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hb (j : Fin n) : ‖basisVec j‖ = 1 := by simp [basisVec]
  have h := abs_real_inner_le_norm (basisVec l) (basisVec i)
  rw [hb, hb, mul_one] at h
  linarith

theorem cut_tap (hk : 2 ≤ k) (hkn : k ≤ n) {A : Hessian.Mat n} (ha : Cone k A)
    (x a : Space n) (r : ℝ) :
    |tap (k-1) A (hess (cut a r) x)| ≤ 2*(n:ℝ)^3*minors (k-1) A := by
  have hj : k-1 < k := by omega
  unfold tap
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, ∑ _l : Fin n, ((n:ℝ) * minors (k-1) A) * 2 := by
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun l _ => ?_
      rw [abs_mul]
      have ht := tensor_entry_le hkn hj ha i l
      exact mul_le_mul ht (cut_hess_bound x a r i l) (abs_nonneg _) ((abs_nonneg _).trans ht)
    _ = _ := by simp; ring

end Hessian.Gradient
