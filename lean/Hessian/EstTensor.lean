import Hessian.NewtonSection
import Hessian.TW2Bridge
import Hessian.MixedCone

/-! Contraction identities and entry estimates for the Newton tensors. -/
open Matrix Finset Hessian.MatrixPart
noncomputable section
namespace TW2
variable {n k j : ℕ}

theorem tensor_euler (A : Mat n) (hs : A.IsSymm) (j : ℕ) :
    (∑ i, ∑ l, tensor A j i l * A i l) = ((j:ℝ)+1) * minors (j+1) A := by
  have h : HasDerivAt (fun t : ℝ => Hessian.sigma (j+1) (A + t • A))
      (((j:ℝ)+1) * Hessian.sigma (j+1) A) 0 := by
    have hd := ((((hasDerivAt_id' (0:ℝ)).const_add 1).fun_pow (j+1)).mul_const
      (Hessian.sigma (j+1) A))
    have he (t : ℝ) : A + t • A = (1+t) • A := by rw [add_smul, one_smul]
    simp_rw [he, Hessian.Chain.sigma_smul]
    simpa using hd
  rw [Hessian.TW2Bridge.minors_eq_sigma, ← (Hessian.Newton.normalization j A A hs.eq).unique h]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ =>
    congrArg (fun a => tensor A j i l * a) (hs.apply i l).symm

private lemma psd_abs {A : Mat n} (ha : A.PosSemidef) (i l : Fin n) :
    |A i l| ≤ A.trace := by
  have hd (r : Fin n) : A r r ≤ A.trace :=
    single_le_sum (f := fun a => A a a) (fun _ _ => ha.diag_nonneg) (mem_univ r)
  have hp (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
    simpa using ha.dotProduct_mulVec_nonneg v
  have h₁ := hp (Pi.single i 1 + Pi.single l 1)
  have h₂ := hp (Pi.single i 1 - Pi.single l 1)
  have hs := (isHermitian_iff_isSymm.mp ha.isHermitian).apply i l
  simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_one_dotProduct,
    Pi.add_apply, Pi.sub_apply, mulVec_single_one, col_apply, hs] at h₁ h₂
  exact abs_le.mpr ⟨by linarith [hd i,hd l], by linarith [hd i,hd l]⟩

theorem tensor_entry_le (hkn : k ≤ n) (hj : j < k) {A : Mat n}
    (ha : Cone k A) (i l : Fin n) : |tensor A j i l| ≤ n * minors j A := by
  obtain ⟨hs,hc⟩ := (Hessian.TW2Bridge.cone_iff k A).mp ha
  have hp : (tensor A j).PosSemidef := by
    rw [← Hessian.Newton.full_diag j A]
    exact Hessian.Newton.property_iii (hj.trans_le hkn) (fun _ => A) fun _ =>
      ⟨hs.eq, fun a ha' haj => hc a ha' (haj.trans hj)⟩
  have hm : 0 ≤ minors j A := by
    cases j with
    | zero => exact zero_le_one
    | succ j => exact ha.2 _ (Nat.succ_pos _) hj.le
  apply (psd_abs hp i l).trans
  rw [(Hessian.Newton.property_i j A hs.eq).2, ← Hessian.TW2Bridge.minors_eq_sigma]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hm


/-- In an eigenbasis of A the Newton tensor is diagonal, with each entry
obtained by deleting the corresponding eigenvalue. -/
private lemma tensor_repr {A W : Mat n} {x : Fin n → ℝ}
    (hw : Wᵀ * W = 1) (hd : W * A * Wᵀ = diagonal x) (j : ℕ) :
    tensor A j = Wᵀ * diagonal (fun i => E x (univ.erase i) (j+1)) * W := by
  apply polar_recover
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  intro p
  rw [conjugate_diagonal, ← rotate_form hw, hd, newtonForm]
  simp_rw [sigma_rank_diagonal, deriv_affine]

theorem tensor_action (A : Mat n) (hs : A.IsSymm) (j : ℕ) (p : Fin n → ℝ) :
    (∑ i, ∑ l, tensor A j i l * ((∑ r, A i r * p r) * p l)) =
      minors (j+1) A * (∑ i, p i ^ 2) - Hessian.Chain.newton (j+1) A p := by
  obtain ⟨W,x,hw,_,hd⟩ := orthogonal_diag A hs.eq
  have he : (∑ i, ∑ l, tensor A j i l * ((∑ r, A i r * p r) * p l)) =
      (A *ᵥ p) ⬝ᵥ (tensor A j *ᵥ p) := by
    unfold mulVec dotProduct
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun l _ => by ring
  have ha : W *ᵥ A *ᵥ p = diagonal x *ᵥ W *ᵥ p := by
    rw [← hd, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (W * A), hw, Matrix.mul_one]
  rw [he, tensor_repr hw hd, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec (A *ᵥ p) Wᵀ, vecMul_transpose, ha,
    Hessian.TW2Bridge.minors_eq_sigma, Hessian.Sigma.sigma_eq,
    Hessian.Sigma.newton_eq, ← rotate_sigma hw, ← rotate_form hw, hd,
    ← Hessian.ConeAddition.diag_E, show (∑ i, p i ^ 2) = p ⬝ᵥ p by simp [dotProduct, sq],
    ← rotate_dot hw, newtonForm]
  simp_rw [sigma_rank_diagonal, deriv_affine]
  rw [dotProduct, dotProduct, Finset.mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [deletion x (mem_univ i) (j+1), mulVec_diagonal, mulVec_diagonal]
  ring

end TW2
