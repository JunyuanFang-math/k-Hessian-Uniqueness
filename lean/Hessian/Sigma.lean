import Hessian.Chain
import Hessian.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Taylor

/-! Identify the principal-minor convention in the PDE with the determinant
pencil in the proof of Lemma 2.5. -/
open Matrix Polynomial Filter Topology
namespace Hessian.Sigma

variable {n : ℕ}

theorem sigma_eq (k : ℕ) (A : Mat n) :
    Hessian.sigma k A = MatrixPart.sigma A k :=
  (Matrix.coeff_det_one_add_X_smul_eq_sum_minors A k).symm

theorem newton_eq (j : ℕ) (A : Mat n) (p : Point n) :
    Chain.newton j A p = MatrixPart.newtonForm A p j := by
  unfold Chain.newton MatrixPart.newtonForm
  simp_rw [sigma_eq]

theorem tensor_eq (j : ℕ) (A : Mat n) (p : Point n) (hs : Aᵀ = A) :
    Chain.newton j A p = p ⬝ᵥ (MatrixPart.tensor A j *ᵥ p) := by
  rw [MatrixPart.tensor_form hs, newton_eq]

theorem sigma_one (A : Mat n) : Hessian.sigma 1 A = A.trace := by
  rw [sigma_eq]
  exact Matrix.coeff_det_one_add_X_smul_one A

theorem newton_zero (A : Mat n) (p : Point n) : Chain.newton 0 A p = p ⬝ᵥ p := by
  rw [Chain.newton_eq, sigma_one, sigma_one, Matrix.trace_add, add_sub_cancel_left]
  rfl


section Closure
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {k : ℕ} {M : Matrix ι ι ℝ}

theorem sigma_charpoly (A : Matrix ι ι ℝ) {j : ℕ} (hj : j ≤ Fintype.card ι) :
    MatrixPart.sigma A j = (-A).charpoly.coeff (Fintype.card ι - j) := by
  have hrev : (-A).charpoly.reverse.coeff j =
      (-A).charpoly.coeff (Fintype.card ι - j) := by
    simp [Polynomial.coeff_reverse, charpoly_natDegree_eq_dim, hj]
  rw [← hrev, reverse_charpoly, charpolyRev, Matrix.map_neg C (map_neg C) A,
    smul_neg, sub_neg_eq_add]
  rfl

theorem sigma_zero (A : Matrix ι ι ℝ) : MatrixPart.sigma A 0 = 1 := by
  rw [sigma_charpoly A (Nat.zero_le _), Nat.sub_zero, ← charpoly_natDegree_eq_dim (-A)]
  exact (-A).charpoly_monic.coeff_natDegree

/-- Positive diagonal shifts put a symmetric matrix satisfying the nonstrict
inequalities into the open cone. The coefficient of degree j is obtained by
translating the characteristic polynomial of -M. Its top contribution is
strictly positive and every other contribution is nonnegative. -/
theorem shift_strict {t : ℝ} (ht : 0 < t)
    (hk : k ≤ Fintype.card ι) (hM : Mᵀ = M)
    (h : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ MatrixPart.sigma M j) :
    MatrixPart.cone k (M + t • 1) := by
  refine ⟨by rw [transpose_add, transpose_smul, transpose_one, hM], ?_⟩
  intro j hj
  have hjn := hj.trans hk
  have hshift : -(M + t • 1) = -M - scalar ι t := by
    rw [neg_add, smul_one_eq_diagonal, scalar_apply, sub_eq_add_neg]
  rw [sigma_charpoly _ hjn, hshift, charpoly_sub_scalar, ← taylor_apply,
    taylor_coeff, eval_eq_sum_range, natDegree_hasseDeriv, charpoly_natDegree_eq_dim,
    Nat.sub_sub_self hjn]
  apply Finset.sum_pos'
  · intro i hi
    have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [hasseDeriv_coeff]
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (pow_pos ht i).le
    have hmin : 0 ≤ MatrixPart.sigma M (j - i) := by
      by_cases he : j - i = 0
      · rw [he, sigma_zero]
        exact zero_le_one
      exact h _ (by omega) (by omega)
    rw [sigma_charpoly _ (show j - i ≤ Fintype.card ι by omega),
      show Fintype.card ι - (j - i) = i + (Fintype.card ι - j) by omega] at hmin
    exact hmin
  · refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    rw [hasseDeriv_coeff, Nat.add_sub_of_le hjn]
    have he := (-M).charpoly_monic.coeff_natDegree
    rw [charpoly_natDegree_eq_dim] at he
    rw [he, mul_one]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le _ _))) (pow_pos ht j)

/-- Closure membership without any appeal to mixed-Hessian positivity. -/
theorem in_closure (hk : k ≤ Fintype.card ι) (hM : Mᵀ = M)
    (h : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ MatrixPart.sigma M j) :
    M ∈ closure {B | MatrixPart.cone k B} := by
  have hlim : Tendsto (fun t : ℝ => M + t • 1) (𝓝[>] 0) (𝓝 M) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (ht.smul_const (1 : Matrix ι ι ℝ)).const_add M
  apply mem_closure_of_tendsto hlim
  exact Eventually.mono self_mem_nhdsWithin fun t ht => shift_strict ht hk hM h

theorem closure_iff (hk : k ≤ Fintype.card ι) :
    M ∈ closure {B | MatrixPart.cone k B} ↔
    Mᵀ = M ∧ ∀ j, 1 ≤ j → j ≤ k → 0 ≤ MatrixPart.sigma M j := by
  refine ⟨fun h => ⟨MatrixPart.closure_symmetric h, ?_⟩, fun h => in_closure hk h.1 h.2⟩
  intro j _ hj
  exact closure_minimal (s := {B | MatrixPart.cone k B})
    (t := {B | 0 ≤ MatrixPart.sigma B j}) (fun _ hB => (hB.2 j hj).le)
    (isClosed_le continuous_const (MatrixPart.continuous_sigma j)) h

end Closure

theorem admissible_iff {A : Mat n} {k : ℕ} (hk : k ≤ n) :
    Chain.Admissible k A ↔ A ∈ closure {B | MatrixPart.cone k B} := by
  rw [closure_iff (by simpa using hk)]
  unfold Chain.Admissible closedCone
  simp_rw [sigma_eq]


section Transport

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
open MatrixPart

theorem sigma_transport (A : Matrix ι ι ℝ) (e : κ ≃ ι) (k : ℕ) :
    MatrixPart.sigma (A.submatrix e e) k = MatrixPart.sigma A k := by
  have he : pencil (A.submatrix e e) = (pencil A).submatrix e e := by
    ext i l : 1
    simp [pencil, Matrix.one_apply]
  unfold MatrixPart.sigma
  rw [he, det_submatrix_equiv_self]

theorem form_transport (A : Matrix ι ι ℝ) (e : κ ≃ ι) (v : ι → ℝ) (k : ℕ) :
    newtonForm (A.submatrix e e) (v ∘ e) k = newtonForm A v k := by
  rw [newtonForm_eq, newtonForm_eq, sigma_transport]
  change MatrixPart.sigma ((A + vecMulVec v v).submatrix e e) _ - _ = _
  rw [sigma_transport]

theorem lin_transport (A : Matrix ι ι ℝ) (e : κ ≃ ι) (p w : ι → ℝ) (k : ℕ) :
    linearized (A.submatrix e e) (p ∘ e) (w ∘ e) k = linearized A p w k := by
  rw [linearized_eq, linearized_eq, form_transport]
  change newtonForm ((A + vecMulVec p p).submatrix e e) (w ∘ e) _ - _ = _
  rw [form_transport]

omit [DecidableEq ι] [DecidableEq κ] in
theorem dot_transport (e : κ ≃ ι) (v w : ι → ℝ) : (v ∘ e) ⬝ᵥ (w ∘ e) = v ⬝ᵥ w :=
  e.sum_comp (fun i => v i * w i)

omit [DecidableEq ι] [DecidableEq κ] in
theorem mat_transport (A : Matrix ι ι ℝ) (e : κ ≃ ι) (v : ι → ℝ) :
    A.submatrix e e *ᵥ (v ∘ e) = (A *ᵥ v) ∘ e := by
  funext i
  exact dot_transport e (A (e i)) v

theorem dTensor_transport (A : Matrix ι ι ℝ) (e : κ ≃ ι) (p : ι → ℝ) (k : ℕ) :
    dTensor (A.submatrix e e) (p ∘ e) k = (dTensor A p k).submatrix e e := by
  have he (i : κ) : (Pi.single i 1 : κ → ℝ) = (Pi.single (e i) 1 : ι → ℝ) ∘ e := by
    funext l
    simp [Pi.single_apply]
  ext i l
  rw [dTensor_polar, dTensor_polar]
  simp only [polar, Matrix.of_apply, submatrix_apply, he]
  have hsum : (Pi.single (e i) 1 : ι → ℝ) ∘ e + (Pi.single (e l) 1 : ι → ℝ) ∘ e =
      (Pi.single (e i) 1 + Pi.single (e l) 1 : ι → ℝ) ∘ e := rfl
  rw [hsum, lin_transport, lin_transport, lin_transport]

theorem dTrace_transport (A : Matrix ι ι ℝ) (e : κ ≃ ι) (p : ι → ℝ) (k : ℕ) :
    (dTensor (A.submatrix e e) (p ∘ e) k).trace = (dTensor A p k).trace := by
  rw [dTensor_transport]
  exact e.sum_comp (fun i => dTensor A p k i i)

theorem transport_form {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (e : Unit ⊕ κ ≃ ι)
    (p w : ι → ℝ) (k : ℕ) :
    w ⬝ᵥ (dTensor A p (k+1) *ᵥ w) = linearized A p w (k+1) := by
  have hs' : (A.submatrix e e)ᵀ = A.submatrix e e := by rw [transpose_submatrix, hs]
  have he := dTensor_form hs' (p ∘ e) (w ∘ e) k
  rwa [dTensor_transport, mat_transport, dot_transport, lin_transport] at he

theorem transport_trace {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (e : Unit ⊕ κ ≃ ι)
    (p : ι → ℝ) (k : ℕ) :
    (dTensor A p (k+1)).trace = ((Fintype.card ι : ℝ) - ((k : ℝ)+1)) * newtonForm A p k := by
  have hs' : (A.submatrix e e)ᵀ = A.submatrix e e := by rw [transpose_submatrix, hs]
  have he := dTensor_trace hs' (p ∘ e) k
  rwa [tensor_form hs', form_transport, dTrace_transport, Fintype.card_congr e] at he


end Transport

open MatrixPart

noncomputable def split (hn : 0 < n) : Unit ⊕ Fin (n-1) ≃ Fin n :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega)

theorem split_closure {A : Mat n} {k : ℕ} (hA : Chain.Admissible k A)
    (hk : k ≤ n) (hn : 0 < n) :
    A.submatrix (split hn) (split hn) ∈ closure {B | cone k B} := by
  apply in_closure
  · rwa [Fintype.card_congr (split hn), Fintype.card_fin]
  · rw [transpose_submatrix, hA.1]
  · intro j hj hjk
    rw [sigma_transport, ← sigma_eq]
    exact hA.2 j hj hjk

/-- The trace identity (2.7) in the principal-minor convention. -/
theorem trace {A : Mat n} (hs : Aᵀ = A) (hn : 0 < n) (p : Point n) (j : ℕ) :
    (dTensor A p (j+1)).trace =
    ((n : ℝ) - ((j : ℝ)+1)) * Chain.newton j A p := by
  rw [transport_trace hs (split hn), Fintype.card_fin, newton_eq]

/-- The positivity part of Lemma 2.5, with no closure hypothesis. -/
theorem positive {A : Mat n} (p : Point n) (k : ℕ) (hk : k + 2 ≤ n)
    (hA : Chain.Admissible (k+2) A) : (dTensor A p (k+1)).PosSemidef := by
  have hn : 0 < n := by omega
  have he := split_closure hA hk hn
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (dTensor_hermitian _ _ _)
  intro w
  rw [star_trivial, transport_form hA.1 (split hn)]
  have hp := positive_closed k he (p ∘ split hn) (w ∘ split hn)
  rwa [lin_transport] at hp

/-- The j=1 upper bound with the actual derivative matrix. -/
theorem first {A : Mat n} (p : Point n) (hn : 2 ≤ n) (hs : Aᵀ = A) :
    (((dTensor A p 1).trace / ((n : ℝ) - 1)) • (1 : Mat n) -
      dTensor A p 1).PosSemidef := by
  have hp : 0 < n := by omega
  let e := split hp
  let : Nonempty (Fin (n-1)) := ⟨⟨0, by omega⟩⟩
  have hs' : (A.submatrix e e)ᵀ = A.submatrix e e := by rw [transpose_submatrix, hs]
  have h := dTensor_first (p ∘ e) hs'
  rw [dTrace_transport, Fintype.card_congr e, Fintype.card_fin, dTensor_transport] at h
  have hh := h.submatrix e.symm
  have hone : (1 : Matrix (Unit ⊕ Fin (n - 1)) (Unit ⊕ Fin (n - 1)) ℝ).submatrix
      e.symm e.symm = 1 := by
    ext i j
    simp [Matrix.one_apply]
  simpa only [submatrix_sub, submatrix_smul, Pi.sub_apply, Pi.smul_apply,
    hone, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using hh

/-- Rayleigh version of (2.8) in the notation of the chain rule. -/
theorem rayleigh {A : Mat n} (p w : Point n) (k : ℕ) (hk : k + 3 ≤ n)
    (hA : Chain.Admissible (k+3) A) (hw : w ⬝ᵥ w = 1) :
    (max (w ⬝ᵥ (dTensor A p (k+2) *ᵥ w) - Chain.newton (k+1) A p) 0) ^ 3 ≤
    cubicConstant k * (p ⬝ᵥ p) ^ 2 * Hessian.sigma k A * Hessian.sigma (k+1) A *
      Chain.newton (k+2) A p := by
  have hn : 0 < n := by omega
  let : Nonempty (Fin (n-1)) := ⟨⟨0, by omega⟩⟩
  have he := split_closure hA hk hn
  have hl := spectral_closed (p ∘ split hn) (w ∘ split hn) k he
    ((dot_transport _ _ _).trans hw)
  rw [lin_transport, form_transport, dot_transport, sigma_transport, sigma_transport,
    form_transport] at hl
  rw [transport_form hA.1 (split hn), newton_eq, newton_eq, sigma_eq, sigma_eq]
  exact hl

/-- Equation (2.8) for every real symmetric matrix satisfying the nonstrict
principal-minor inequalities, with the order in the paper given by j=k+2. -/
theorem cubic [NeZero n] {A : Mat n} (p : Point n) (k : ℕ) (hk : k + 3 ≤ n)
    (hA : Chain.Admissible (k+3) A) :
    (max (largestEigenvalue (dTensor_hermitian A p (k+2)) -
      (dTensor A p (k+2)).trace / ((n : ℝ) - ((k : ℝ)+2))) 0) ^ 3 ≤
    cubicConstant k * (p ⬝ᵥ p) ^ 2 * Hessian.sigma k A * Hessian.sigma (k+1) A *
      (p ⬝ᵥ (tensor A (k+2) *ᵥ p)) := by
  have hn : 0 < n := by omega
  obtain ⟨w,hw,he⟩ := largestEigenvalue_attained (dTensor_hermitian A p (k+2))
  have hd : 0 < (n : ℝ) - ((k : ℝ)+2) := by
    have h' : (k : ℝ) + 3 ≤ n := by exact_mod_cast hk
    linarith
  rw [← he, trace hA.1 hn, Nat.cast_add, Nat.cast_one,
    show (k : ℝ) + 1 + 1 = k + 2 by ring, mul_div_cancel_left₀ _ hd.ne',
    ← tensor_eq _ _ _ hA.1]
  exact rayleigh p w k hk hA hw


section FormBounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Finset

/-- Directional form bounds in the adapted coordinates. -/
theorem form_open {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}
    (p : Unit ⊕ ι → ℝ) (j : ℕ) (h : cone (j+1) A) :
    0 ≤ newtonForm A p j ∧
    newtonForm A p j ≤ ((j : ℝ)+1) * (p ⬝ᵥ p) * MatrixPart.sigma A j := by
  obtain ⟨U,a,r,b,x,hU,_,hp,he⟩ := adapted A p h.1
  have hc := arrow_cone h hU he
  rw [← rotate_form hU A p, ← rotate_dot hU p, ← rotate_sigma hU A j, he, hp, axis_dot,
    sigma_arrow, newtonForm_arrow]
  refine ⟨mul_nonneg (sq_nonneg _) (restriction a b x univ j hc).le, ?_⟩
  rw [mul_comm ((j : ℝ) + 1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (trace_bound a b x univ j hc) (sq_nonneg r)

theorem form_closed {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}
    (p : Unit ⊕ ι → ℝ) (j : ℕ) (h : A ∈ closure {B | cone (j+1) B}) :
    0 ≤ newtonForm A p j ∧
    newtonForm A p j ≤ ((j : ℝ)+1) * (p ⬝ᵥ p) * MatrixPart.sigma A j := by
  apply closure_minimal (s := {B | cone (j+1) B})
    (t := {B | 0 ≤ newtonForm B p j} ∩
      {B | newtonForm B p j ≤ ((j : ℝ)+1) * (p ⬝ᵥ p) * MatrixPart.sigma B j})
    (fun _ hb => form_open p j hb) _ h
  exact (isClosed_le continuous_const (continuous_newtonForm p j)).inter
    (isClosed_le (continuous_newtonForm p j) (continuous_const.mul (continuous_sigma j)))

end FormBounds

/-- The pointwise estimate for the forms appearing in E_j. The bound uses
the principal-minor cone and does not require mixed-Hessian positivity. -/
theorem newton_bounds {A : Mat n} (p : Point n) (j : ℕ) (hj : j+1 ≤ n)
    (hA : Chain.Admissible (j+1) A) :
    0 ≤ Chain.newton j A p ∧
    Chain.newton j A p ≤ ((j : ℝ)+1) * (p ⬝ᵥ p) * Hessian.sigma j A := by
  have hn : 0 < n := by omega
  have h := form_closed (p ∘ split hn) j (split_closure hA hj hn)
  rw [form_transport, dot_transport, sigma_transport, ← sigma_eq, ← newton_eq] at h
  exact h

/-- The zero-order form of the Newton tensor is the ordinary squared norm. -/
theorem energy_zero (A : Mat n) (w : Point n) (Z : ℝ) :
    Chain.newton 0 A (Z • w) / |Z| = |Z| * (w ⬝ᵥ w) := by
  rw [newton_zero, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, ← sq_abs]
  by_cases h : Z = 0
  · simp [h]
  field_simp

end Hessian.Sigma
