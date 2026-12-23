import Hessian.SigmaRoots

/-! Nonvanishing for the two initial complex matrix pencils. The representation
by powers of linear forms agrees with the real restriction polynomial and hence
also with its complexification. -/
open Matrix Polynomial

namespace Hessian.Sigma

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type} [Fintype S]
    {c : S → ℝ} {L : S → Matrix ι ι ℝ →ₗ[ℝ] ℝ} {d : ℕ}
    (hd : d ≤ Fintype.card ι)
    (rep : ∀ A : Matrix ι ι ℝ, MatrixPart.sigma A d = ∑ s, c s * (L s A) ^ d)

include hd rep

private theorem complex_root {A : Matrix ι ι ℝ} (ha : Aᵀ = A) {w : ℂ}
    (h : (∑ s, (c s : ℂ) * ((L s A : ℂ) + w * (L s 1 : ℂ)) ^ d) = 0) :
    ∃ t : ℝ, (t : ℂ) = w ∧ MatrixPart.sigma (A + t • 1) d = 0 := by
  obtain ⟨p, hp, hn, he⟩ := real_roots hd ha
  have eq : p = ∑ s, C (c s) * (C (L s A) + X * C (L s 1)) ^ d := by
    apply Polynomial.funext
    intro t
    rw [he, rep, eval_finsetSum]
    simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, map_add, map_smul, smul_eq_mul]
  have hw : (p.map Complex.ofRealHom).IsRoot w := by
    rw [IsRoot, eval_map, eq, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_add, eval₂_pow, eval₂_C, eval₂_X]
    exact h
  rw [← mem_roots (map_ne_zero hn), hp.roots_map, Multiset.mem_map] at hw
  obtain ⟨t, ht, hw⟩ := hw
  exact ⟨t, hw, (he t).symm.trans ((mem_roots hn).mp ht)⟩

/-- The identity is a direction of hyperbolicity for σ_d. -/
theorem no_real {A : Matrix ι ι ℝ} (ha : Aᵀ = A) :
    (∑ s, (c s : ℂ) * ((L s A : ℂ) + Complex.I * (L s 1 : ℂ)) ^ d) ≠ 0 := by
  intro h
  obtain ⟨t, ht, _⟩ := complex_root hd rep ha h
  exact zero_ne_one (α := ℝ) (by simpa using congrArg Complex.im ht)

/-- The second pencil has no zero in the closed upper half-plane when B lies
in the open cone. For z ≠ 0 the real part of i/z is nonnegative. -/
theorem start {B : Matrix ι ι ℝ} (hb : MatrixPart.cone d B) (z : ℂ) (hz : 0 ≤ z.im) :
    (∑ s, (c s : ℂ) * (Complex.I * (L s 1 : ℂ) + z * (L s B : ℂ)) ^ d) ≠ 0 := by
  by_cases h0 : z = 0
  · simpa [h0] using no_real hd rep (A := 0) (by simp)
  have hf : (∑ s, (c s : ℂ) * (Complex.I * (L s 1 : ℂ) + z * (L s B : ℂ)) ^ d) =
      z ^ d * ∑ s, (c s : ℂ) * ((L s B : ℂ) + Complex.I / z * (L s 1 : ℂ)) ^ d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_left_comm (z ^ d), ← mul_pow, mul_add, ← mul_assoc z (Complex.I / z),
      mul_div_cancel₀ _ h0, add_comm]
  rw [hf]
  refine mul_ne_zero (pow_ne_zero _ h0) ?_
  intro h
  obtain ⟨t, ht, hroot⟩ := complex_root hd rep hb.1 h
  have htn : 0 ≤ t := by
    rw [← Complex.ofReal_re t, ht, Complex.div_re]
    simpa using (div_nonneg hz (Complex.normSq_nonneg z))
  rcases htn.eq_or_lt with he | hpos
  · subst t
    exact (hb.2 d le_rfl).ne' (by simpa using hroot)
  have hcone := shift_strict hpos hd hb.1 (fun j _ hj => (hb.2 j hj).le)
  exact (hcone.2 d le_rfl).ne' hroot

end Hessian.Sigma


