import Hessian.Quadratic
import Hessian.TW2Bridge

/-! The radial power barrier has strictly negative k-th elementary
symmetric function below the exponent 2 − n/k. -/
noncomputable section
open Matrix Finset
namespace Hessian.Reg

variable {k n : ℕ}

private theorem sigma_unit_rank {w : TW2.Space n} (hw : ‖w‖ = 1) (t : ℝ) (j : ℕ) :
    sigma (j+1) (1 + t • vecMulVec (fun i => w i) (fun i => w i) : Mat n) =
      (n.choose (j+1) : ℝ) + t * ((n-1).choose j : ℝ) := by
  have hE (i : Fin n) : MatrixPart.E (fun _ : Fin n => 1) (univ.erase i) (j+1) =
      ((n-1).choose j : ℝ) := by
    simp [MatrixPart.E, Polynomial.coeff_one_add_X_pow, Finset.card_erase_of_mem]
  have hnorm : ∑ i, w i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hw, one_pow]
  have h := MatrixPart.sigma_rank_diagonal (fun _ : Fin n => 1) (fun i => w i) t j
  simp_rw [hE] at h
  rw [← Finset.sum_mul, hnorm, one_mul, diagonal_one, ← Sigma.sigma_eq,
    ← Sigma.sigma_eq, Quadratic.sigma_one] at h
  exact h

private theorem choose_ratio (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n.choose k : ℝ) = ((n : ℝ) / k) * ((n-1).choose (k-1) : ℝ) := by
  have h := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel (hk.trans hkn), Nat.sub_add_cancel hk] at h
  rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_pos.mpr hk : (0 : ℝ) < k).ne']
  exact_mod_cast h.symm

/-- A unit radial direction has Hessian eigenvalue c(β−1), and all
orthogonal directions have eigenvalue c. -/
theorem power_not_cone (hk : 1 ≤ k) (hkn : k ≤ n) (_hn : n < 2*k) {β c : ℝ}
    (_hb : 0 < β) (hβ : β < 2 - (n:ℝ)/k) (hc : 0 < c) {w : TW2.Space n}
    (hw : ‖w‖ = 1) :
    ¬ closedCone k (c • (1 + (β-2) • vecMulVec (fun i => w i) (fun i => w i) : Mat n)) := by
  have hs := sigma_unit_rank hw (β-2) (k-1)
  rw [Nat.sub_add_cancel hk, choose_ratio hk hkn, ← add_mul] at hs
  have hp : 0 < ((n-1).choose (k-1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hkn 1))
  intro h
  have hx := h k hk le_rfl
  rw [Chain.sigma_smul, hs] at hx
  exact hx.not_gt (mul_neg_of_pos_of_neg (pow_pos hc _)
    (mul_neg_of_neg_of_pos (by linarith only [hβ]) hp))

end Hessian.Reg
