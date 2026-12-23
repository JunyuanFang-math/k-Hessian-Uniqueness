import Hessian.EstNewton

/-! Newton tensor inequalities for the interior gradient estimate. -/

open Matrix Finset Hessian.MatrixPart Hessian.ConeAddition
noncomputable section
namespace Hessian.Gradient

variable {n k d : ℕ}

-- Symmetrize the two products as in the proof of TW2.newton_sharp.
private theorem sum_pairwise (x a b : Fin n → ℝ) (s : Finset (Fin n))
    (h : ∀ i ∈ s, ∀ j ∈ s, (x i - x j) * (a i * b j - a j * b i) ≤ 0) :
    (∑ i ∈ s, x i * a i) * (∑ j ∈ s, b j) ≤
      (∑ i ∈ s, x i * b i) * (∑ j ∈ s, a j) := by
  have hsum : (∑ i ∈ s, ∑ j ∈ s, ((x i * a i) * b j + b i * (x j * a j))) ≤
      ∑ i ∈ s, ∑ j ∈ s, ((x i * b i) * a j + a i * (x j * b j)) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    linarith only [h i hi j hj]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  linarith only [hsum]

/-- The deleted symmetric functions are ordered oppositely to the coordinates.
The weights may be arbitrary nonnegative real numbers. -/
private theorem weighted {x : Point n} (hx : Good x univ (d+1))
    (b : Point n) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, x i * (b i * E x (univ.erase i) (d+1))) * (∑ i, b i) ≤
      (∑ i, x i * b i) * (∑ i, b i * E x (univ.erase i) (d+1)) := by
  apply sum_pairwise x (fun i => b i * E x (univ.erase i) (d+1)) b univ
  intro i hi j hj
  by_cases h : i = j
  · simp [h]
  have hji : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm h,hj⟩
  have hij : i ∈ univ.erase j := mem_erase.mpr ⟨h,hi⟩
  have hdd : 0 ≤ E x ((univ.erase j).erase i) d := by
    cases d with
    | zero => simp
    | succ a => exact (((hx.erase hj).erase hij) a le_rfl).le
  rw [deletion x hji d, deletion x hij d, erase_right_comm]
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg (x i - x j))
    (mul_nonneg (hb i) (hb j))) hdd]

private theorem diag_form (x w : Point n) (j : ℕ) :
    newtonForm (diagonal x) w j = ∑ i, w i ^ 2 * E x (univ.erase i) (j+1) := by
  rw [newtonForm_eq]
  have he := sigma_rank_diagonal x w 1 j
  rw [one_smul, one_mul] at he
  rw [he, add_sub_cancel_left]

private theorem open_lower {A : Mat n} (ha : cone (d+2) A) (p : Point n) :
    0 ≤ newtonForm A p d ∧
    (MatrixPart.sigma A (d+1) * (p ⬝ᵥ p) - newtonForm A p (d+1)) * (p ⬝ᵥ p) ≤
      (p ⬝ᵥ (A *ᵥ p)) * newtonForm A p d := by
  obtain ⟨W,x,hW,_,hd⟩ := orthogonal_diag A ha.1
  have hq (j : ℕ) : E x univ (j+1) = MatrixPart.sigma A j := by
    rw [diag_E, ← hd, rotate_sigma hW]
  have hx : Good x univ (d+2) := fun j hj => (hq j).symm ▸ ha.2 j hj
  let w := W *ᵥ p
  have hn : p ⬝ᵥ p = ∑ i, w i ^ 2 := by
    rw [← rotate_dot hW]
    simp [w, dotProduct, sq]
  have he : p ⬝ᵥ (A *ᵥ p) = ∑ i, x i * (w i ^ 2) := by
    calc
      _ = w ⬝ᵥ (diagonal x *ᵥ w) := by
        unfold w
        rw [← hd, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hW, Matrix.mul_one,
          ← vecMul_transpose W p, ← dotProduct_mulVec, mulVec_mulVec,
          ← Matrix.mul_assoc, hW, Matrix.one_mul]
      _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        rw [mulVec_diagonal]
        ring
  have hf (j : ℕ) : newtonForm A p j = ∑ i, w i ^ 2 * E x (univ.erase i) (j+1) := by
    rw [← rotate_form hW, hd, diag_form]
  rw [hf, hf, hn, he]
  refine ⟨sum_nonneg fun i hi => mul_nonneg (sq_nonneg _) ((hx.erase hi) d (by omega)).le, ?_⟩
  have hsub : MatrixPart.sigma A (d+1) * (∑ i, w i ^ 2) -
      (∑ i, w i ^ 2 * E x (univ.erase i) (d+2)) =
      ∑ i, x i * (w i ^ 2 * E x (univ.erase i) (d+1)) := by
    rw [← hq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [deletion x hi (d+1)]
    ring
  rw [hsub]
  exact weighted hx.lower (fun i => w i ^ 2) fun _ => sq_nonneg _

theorem lower (hk : 2 ≤ k) (hkn : k ≤ n) {A : Mat n} (hA : Chain.Admissible k A)
    (v : Point n) (hv : v ⬝ᵥ (A *ᵥ v) ≤ 0) :
    Hessian.sigma (k-1) A * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((MatrixPart.tensor A (k-1)) *ᵥ v) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d+2 := ⟨k-2, by omega⟩
  by_cases h : v = 0
  · simp [h]
  have hvv : 0 < v ⬝ᵥ v := by simpa using dotProduct_star_self_pos_iff.mpr h
  have hc := (Sigma.admissible_iff (A := A) hkn).mp hA
  have hvC : Continuous (fun B : Mat n => v ⬝ᵥ (B *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hclosed := closure_minimal (s := {B : Mat n | cone (d+2) B})
    (t := {B : Mat n | 0 ≤ newtonForm B v d} ∩ {B : Mat n |
      (MatrixPart.sigma B (d+1) * (v ⬝ᵥ v) - newtonForm B v (d+1)) * (v ⬝ᵥ v) ≤
        (v ⬝ᵥ (B *ᵥ v)) * newtonForm B v d})
    (fun _ hB => open_lower hB v)
    ((isClosed_le continuous_const (continuous_newtonForm v d)).inter
      (isClosed_le ((((MatrixPart.continuous_sigma (d+1)).mul continuous_const).sub
        (continuous_newtonForm v (d+1))).mul continuous_const)
        (hvC.mul (continuous_newtonForm v d)))) hc
  rw [Sigma.sigma_eq, tensor_form hA.1]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left
    (hclosed.2.trans (mul_nonpos_of_nonpos_of_nonneg hv hclosed.1)) hvv)

private theorem open_trace {A : Mat n} (ha : cone (d+2) A) :
    ((d+2 : ℕ) : ℝ) * MatrixPart.sigma A (d+2) * n ≤
      MatrixPart.sigma A 1 * (((n : ℝ) - (d+1 : ℕ)) * MatrixPart.sigma A (d+1)) := by
  obtain ⟨W,x,hW,_,hd⟩ := orthogonal_diag A ha.1
  have hq (j : ℕ) : E x univ (j+1) = MatrixPart.sigma A j := by
    rw [diag_E, ← hd, rotate_sigma hW]
  have hx : Good x univ (d+2) := fun j hj => (hq j).symm ▸ ha.2 j hj
  have hsum : (∑ i, x i) = MatrixPart.sigma A 1 := by
    simpa [hq 1] using (euler x univ 1).symm
  have h := weighted hx (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul, mul_one, ← euler, trace_formula, hsum, hq, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

theorem strict (hk : 2 ≤ k) (hkn : k ≤ n) {A : Mat n} (hA : Chain.Admissible k A)
    (hp : 0 < Hessian.sigma k A) : 0 < Hessian.sigma (k-1) A := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d+2 := ⟨k-2, by omega⟩
  have hc := (Sigma.admissible_iff (A := A) hkn).mp hA
  have hclosed : ((d+2 : ℕ) : ℝ) * MatrixPart.sigma A (d+2) * n ≤
      MatrixPart.sigma A 1 * (((n : ℝ) - (d+1 : ℕ)) * MatrixPart.sigma A (d+1)) :=
    closure_minimal (s := {B : Mat n | cone (d+2) B}) (t := {B : Mat n |
      ((d+2 : ℕ) : ℝ) * MatrixPart.sigma B (d+2) * n ≤
        MatrixPart.sigma B 1 * (((n : ℝ) - (d+1 : ℕ)) * MatrixPart.sigma B (d+1))})
      (fun _ hB => open_trace hB)
      (isClosed_le ((continuous_const.mul (MatrixPart.continuous_sigma _)).mul continuous_const)
        ((MatrixPart.continuous_sigma _).mul
          (continuous_const.mul (MatrixPart.continuous_sigma _)))) hc
  apply (hA.2 _ (by omega) (by omega)).lt_of_ne
  intro he
  change 0 = Hessian.sigma (d+1) A at he
  rw [Sigma.sigma_eq] at he hp
  rw [← he, mul_zero, mul_zero] at hclosed
  have hn : 0 < n := by omega
  exact (not_lt_of_ge hclosed) (by positivity)

end Hessian.Gradient
