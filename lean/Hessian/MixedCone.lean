import Hessian.ConeAddition
import Mathlib.Analysis.Convex.Birkhoff

/-! Transfer the quotient inequalities to real symmetric matrices by diagonalizing
the sum. The diagonal in any orthonormal basis is a doubly stochastic average
of the eigenvalues. A final closure argument handles the boundary of the cone. -/

open Matrix Finset Set Hessian.MatrixPart
noncomputable section
namespace Hessian.ConeAddition
variable {n k : ℕ} {x y : Point n} {A B : Mat n}

theorem diag_E (x : Point n) (l : ℕ) :
    E x univ (l+1) = MatrixPart.sigma (diagonal x) l := by
  rw [MatrixPart.sigma, pencil_diag, det_diagonal]
  rfl

theorem E_smul (c : ℝ) (x : Point n) (l : ℕ) :
    E (c • x) univ (l+1) = c^l * E x univ (l+1) := by
  rw [diag_E, diagonal_smul, ← Sigma.sigma_eq, Chain.sigma_smul, diag_E, Sigma.sigma_eq]

theorem Q_smul {c : ℝ} (hc : 0 < c) (x : Point n) (l : ℕ) :
    Q (c • x) univ l = c * Q x univ l := by
  rw [Q,Q,E_smul,E_smul,pow_succ,mul_assoc,mul_div_mul_left _ _ (pow_pos hc l).ne',
    mul_div_assoc]

theorem Good.smul (hx : Good x univ k) {c : ℝ} (hc : 0 < c) : Good (c • x) univ k := by
  intro l hl
  rw [E_smul]
  exact mul_pos (pow_pos hc l) (hx l hl)

theorem E_perm (π : Equiv.Perm (Fin n)) (x : Point n) (l : ℕ) :
    E (x ∘ π) univ (l+1) = E x univ (l+1) := by
  unfold E
  exact congrArg (fun p : Polynomial ℝ => p.coeff l)
    (Equiv.prod_comp π (fun i => 1 + Polynomial.C (x i) * Polynomial.X))

/-- The next symmetric quotient cannot decrease under doubly stochastic averaging. -/
theorem mixing (hx : Good x univ k) (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    Good (A *ᵥ x) univ k ∧ Q x univ k ≤ Q (A *ᵥ x) univ k := by
  let S := {M : Mat n | Good (M *ᵥ x) univ k ∧ Q x univ k ≤ Q (M *ᵥ x) univ k}
  have hc : Convex ℝ S := by
    intro U hU V hV a b ha hb hab
    rcases ha.eq_or_lt with he|ha
    · subst a
      simpa [show b = 1 by linarith] using hV
    rcases hb.eq_or_lt with he|hb
    · subst b
      simpa [show a = 1 by linarith] using hU
    rcases hU with ⟨hu,hu'⟩
    rcases hV with ⟨hv,hv'⟩
    simp only [S, mem_ofPred_eq, Matrix.add_mulVec, Matrix.smul_mulVec]
    obtain ⟨h1,h2⟩ := add (hu.smul ha) (hv.smul hb)
    refine ⟨h1,le_trans ?_ h2⟩
    rw [Q_smul ha,Q_smul hb]
    exact (show Q x univ k = a * Q x univ k + b * Q x univ k by
      rw [← add_mul, hab, one_mul]).le.trans
      (add_le_add (mul_le_mul_of_nonneg_left hu' ha.le) (mul_le_mul_of_nonneg_left hv' hb.le))
  have hp : {M | ∃ π : Equiv.Perm (Fin n), π.permMatrix ℝ = M} ⊆ S := by
    rintro _ ⟨π,rfl⟩
    simp only [S, mem_ofPred_eq, permMatrix_mulVec, Good, Q, E_perm, le_refl, and_true]
    exact hx
  have h : A ∈ (doublyStochastic ℝ (Fin n) : Set (Mat n)) := hA
  rw [doublyStochastic_eq_convexHull_permMatrix] at h
  exact convexHull_min hp hc h

/-- Apply the quotient estimate successively to recover the coefficients. -/
theorem mix_E (hx : Good x univ k) (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    E x univ (k+1) ≤ E (A *ᵥ x) univ (k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hz := (mixing hx hA).1
    have h := mul_le_mul (mixing hx.lower hA).2 (ih hx.lower) (hx k (by omega)).le hz.pos.le
    unfold Q at h
    rwa [div_mul_cancel₀ _ (hx k (by omega)).ne',div_mul_cancel₀ _ (hz k (by omega)).ne'] at h

theorem add_E (hx : Good x univ (k+1)) (hy : Good y univ (k+1)) :
    E x univ (k+2) + E y univ (k+2) ≤ E (x+y) univ (k+2) := by
  have hz := (add hx hy).1
  induction k with
  | zero => simpa [Q] using (add hx.lower hy.lower).2
  | succ k ih =>
    have h₁ := ih hx.lower hy.lower hz.lower
    have h₂ := mul_le_mul (add hx.lower hy.lower).2 h₁
      (add_pos (hx (k+1) (by omega)) (hy (k+1) (by omega))).le hz.pos.le
    rw [add_mul, mul_add, mul_add] at h₂
    have h₃ := mul_nonneg hx.pos.le (hy (k+1) (by omega)).le
    have h₄ := mul_nonneg hy.pos.le (hx (k+1) (by omega)).le
    unfold Q at h₂ h₃ h₄
    rw [div_mul_cancel₀ _ (hx (k+1) (by omega)).ne',
      div_mul_cancel₀ _ (hy (k+1) (by omega)).ne',
      div_mul_cancel₀ _ (hz (k+1) (by omega)).ne'] at h₂
    linarith only [h₂,h₃,h₄]


/-- Diagonal entries are convex combinations of permuted eigenvalues. -/
theorem diagonal_bound (hA : cone k A) :
    Good A.diag univ k ∧ MatrixPart.sigma A k ≤ E A.diag univ (k+1) := by
  obtain ⟨U,x,hU,hU',hd⟩ := orthogonal_diag A hA.1
  have hq (l : ℕ) : E x univ (l+1) = MatrixPart.sigma A l := by
    rw [diag_E, ← hd, rotate_sigma hU]
  have hx : Good x univ k := fun l hl => (hq l).symm ▸ hA.2 l hl
  let W : Mat n := Matrix.of fun i j => (U j i)^2
  have hw : W ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ => sq_nonneg _, fun i => ?_, fun j => ?_⟩
    · simpa [W, Matrix.mul_apply, sq] using congrArg (fun M => M i i) hU
    · simpa [W, Matrix.mul_apply, sq] using congrArg (fun M => M j j) hU'
  have he : A = Uᵀ * diagonal x * U := by
    rw [← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.mul_assoc, hU, Matrix.mul_one]
  have hh : A.diag = W *ᵥ x := by
    rw [he]
    funext i
    rw [Matrix.diag_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,
      Matrix.transpose_apply, Matrix.mulVec, dotProduct, W, Matrix.of_apply]
    exact sum_congr rfl fun j _ => by ring
  rw [hh, ← hq]
  exact ⟨(mixing hx hw).1, mix_E hx hw⟩

theorem rotated {U : Mat n} (hU : Uᵀ * U = 1) (hA : cone k A) :
    cone k (U * A * Uᵀ) := by
  refine ⟨?_, fun l hl => by rw [rotate_sigma hU]; exact hA.2 _ hl⟩
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.1,
    Matrix.mul_assoc]

/-- Superadditivity first on the open cone. -/
theorem open_add (hA : cone (k+1) A) (hB : cone (k+1) B) :
    MatrixPart.sigma A (k+1) + MatrixPart.sigma B (k+1) ≤ MatrixPart.sigma (A+B) (k+1) := by
  obtain ⟨U,x,hU,_,hd⟩ := orthogonal_diag (A+B) (by rw [transpose_add, hA.1, hB.1])
  obtain ⟨ha,ha'⟩ := diagonal_bound (rotated hU hA)
  obtain ⟨hb,hb'⟩ := diagonal_bound (rotated hU hB)
  rw [rotate_sigma hU] at ha' hb'
  refine ((add_le_add ha' hb').trans (add_E ha hb)).trans ?_
  rw [← diag_add, ← Matrix.add_mul, ← Matrix.mul_add, hd, diag_diagonal, diag_E, ← hd,
      rotate_sigma hU]

/-- Superadditivity on the closed cone for the principal-minor definition. -/
theorem mixed (hk : k ≤ n) : Chain.MixedPositivity n k := by
  intro A B ha hb j hj hjk
  cases j with
  | zero => omega
  | succ l =>
    rw [Sigma.sigma_eq, Sigma.sigma_eq, Sigma.sigma_eq]
    have ha' := (Sigma.admissible_iff hk).mp ha
    have hb' := (Sigma.admissible_iff hk).mp hb
    have lower {M : Mat n} (h : cone k M) : cone (l+1) M :=
      ⟨h.1,fun i hi => h.2 i (hi.trans hjk)⟩
    refine closure_minimal (s := {M | cone k M}) (t := {C | MatrixPart.sigma C (l+1) +
      MatrixPart.sigma B (l+1) ≤ MatrixPart.sigma (C+B) (l+1)}) ?_ ?_ ha'
    · intro C hc
      exact closure_minimal (s := {M | cone k M}) (t := {D | MatrixPart.sigma C (l+1) +
        MatrixPart.sigma D (l+1) ≤ MatrixPart.sigma (C+D) (l+1)})
        (fun _ hd => open_add (lower hc) (lower hd))
        (isClosed_le (continuous_const.add (MatrixPart.continuous_sigma _))
          ((MatrixPart.continuous_sigma _).comp (continuous_const.add continuous_id))) hb'
    · exact isClosed_le ((MatrixPart.continuous_sigma _).add continuous_const)
        ((MatrixPart.continuous_sigma _).comp (continuous_id.add continuous_const))

end Hessian.ConeAddition
