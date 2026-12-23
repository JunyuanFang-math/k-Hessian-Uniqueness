import Hessian.TW2Green

/-! Coordinate formulas for the norm of the differential in Euclidean space. -/
noncomputable section
namespace TW2
variable {n : ℕ}

lemma grad_norm_sq (u : FieldFn n) (x : Space n) :
    ‖fderiv ℝ u x‖^2 = ∑ i, (dir (basisVec i) u x)^2 := by
  let v := (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ u x)
  have he (i : Fin n) : dir (basisVec i) u x = v i := by
    rw [dir, ← InnerProductSpace.toDual_symm_apply, basisVec,
      EuclideanSpace.inner_single_right, one_mul]
    rfl
  simp_rw [he]
  rw [← EuclideanSpace.real_norm_sq_eq, show ‖v‖ = ‖fderiv ℝ u x‖ from
    (InnerProductSpace.toDual ℝ (Space n)).symm.norm_map _]

lemma dir_bound (u : FieldFn n) (x : Space n) (i : Fin n) :
    |dir (basisVec i) u x| ≤ ‖fderiv ℝ u x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs, grad_norm_sq]
  exact Finset.single_le_sum (f := fun j => (dir (basisVec j) u x)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma grad_le_sum (u : FieldFn n) (x : Space n) :
    ‖fderiv ℝ u x‖ ≤ ∑ i, |dir (basisVec i) u x| := by
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [grad_norm_sq]
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i => |dir (basisVec i) u x|) (fun _ _ => abs_nonneg _)

end TW2
