import Hessian.GradientMatrix
import Hessian.MixedCone

/-! Projection perpendicular to a strictly negative direction. -/
open Matrix
noncomputable section
namespace Hessian.Reg.Perron
variable {n k : ℕ} {A : Mat n} {e : Point n}

/-- Pinching in the direction e preserves admissibility by averaging the
matrix with its reflection in the hyperplane normal to e. -/
private theorem pinching (hkn : k ≤ n) (ha : Chain.Admissible k A) (he : e ⬝ᵥ e = 1) :
    Chain.Admissible k
      ((1 - vecMulVec e e) * A * (1 - vecMulVec e e) +
        (e ⬝ᵥ (A *ᵥ e)) • vecMulVec e e) := by
  let P := vecMulVec e e
  let U := (1 : Mat n) - (2:ℝ) • P
  have hs : Uᵀ = U := by simp [U,P]
  have ho : Uᵀ * U = 1 := by
    rw [hs]
    unfold U P
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
      he, one_smul, two_smul, two_smul]
    abel
  have hr : Chain.Admissible k (U * A * Uᵀ) := by
    refine ⟨by rw [transpose_mul, transpose_mul, transpose_transpose, ha.1, Matrix.mul_assoc],
      fun j hj hjk => ?_⟩
    rw [Sigma.sigma_eq, MatrixPart.rotate_sigma ho, ← Sigma.sigma_eq]
    exact ha.2 j hj hjk
  have hp : P * A * P = (e ⬝ᵥ (A *ᵥ e)) • P := by
    unfold P
    rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
      ← dotProduct_mulVec]
  have hid : A + U * A * Uᵀ = (2:ℝ) • ((1-P) * A * (1-P) +
      (e ⬝ᵥ (A *ᵥ e)) • P) := by
    rw [hs,←hp]
    unfold U
    simp only [two_smul, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one]
    abel
  have had := (ha.add hr (ConeAddition.mixed hkn)).smul (show 0 ≤ (2:ℝ)⁻¹ by norm_num)
  rw [hid, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at had
  exact had

/-- The elementary symmetric functions of the compression form a
nondecreasing sequence up to order k. -/
theorem compression_ratio (hkn : k ≤ n) (ha : Chain.Admissible k A) (he : e ⬝ᵥ e = 1)
    (hd : e ⬝ᵥ (A *ᵥ e) ≤ -1) :
    let B := (1 - vecMulVec e e) * A * (1 - vecMulVec e e)
    Chain.Admissible k B ∧ ∀ j : ℕ, j < k → sigma j B ≤ sigma (j+1) B := by
  intro B
  let a := e ⬝ᵥ (A *ᵥ e)
  have hneg : a ≤ -1 := hd
  have hc : Chain.Admissible k (B + a • vecMulVec e e) := pinching hkn ha he
  have hb : Chain.Admissible k B := by
    have h := hc.add ((Chain.rank_admissible k e).smul
      (by linarith : 0 ≤ -a)) (ConeAddition.mixed hkn)
    rw [neg_smul, add_neg_cancel_right] at h
    exact h
  have hz : e ⬝ᵥ (B *ᵥ e) ≤ 0 := by
    unfold B
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, he]
    simp
  refine ⟨hb,fun j hj => ?_⟩
  have hr := hc.2 (j+1) (by omega) hj
  rw [Chain.sigma_rank_one] at hr
  have hlow : sigma j B ≤ Chain.newton j B e := by
    by_cases h : j = 0
    · rw [h, Sigma.newton_zero, he, Sigma.sigma_eq, Sigma.sigma_zero]
    have hbj : Chain.Admissible (j+1) B :=
      ⟨hb.1,fun l hl hlj => hb.2 l hl (by omega)⟩
    have hg := Gradient.lower (by omega : 2 ≤ j+1) (by omega) hbj e hz
    rw [Nat.add_sub_cancel, he, mul_one, ← Sigma.tensor_eq _ _ _ hb.1] at hg
    exact hg
  have hn : 0 ≤ sigma j B := by
    by_cases h : j = 0
    · rw [h,Sigma.sigma_eq,Sigma.sigma_zero]; exact zero_le_one
    exact hb.2 j (by omega) (by omega)
  linarith only [hr, hlow, mul_le_mul_of_nonneg_right hneg (hn.trans hlow)]

end Hessian.Reg.Perron
