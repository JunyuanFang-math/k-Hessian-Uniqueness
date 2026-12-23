import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Splits

/-! The logarithmic derivative of a nonconstant complex polynomial with
all roots strictly below the real axis has strictly negative imaginary
part at zero. We use this for a sum of powers restricted to a line. -/
open Polynomial
noncomputable section
namespace Hessian.Stable

theorem logderiv {p : ℂ[X]} (hd : 0 < p.natDegree)
    (h : ∀ z : ℂ, 0 ≤ z.im → p.eval z ≠ 0) :
    (p.derivative.eval 0 / p.eval 0).im < 0 := by
  have hs := IsAlgClosed.splits p
  have h0 := h 0 le_rfl
  have hp : p ≠ 0 := fun he => h0 (by rw [he,eval_zero])
  rw [hs.eval_derivative_div_eval_of_ne_zero h0]
  have hn : ∀ z ∈ p.roots, (1 / (0 - z) : ℂ).im < 0 := by
    intro z hz
    have hl : z.im < 0 := lt_of_not_ge fun hg => h z hg ((mem_roots hp).mp hz)
    have hne : z ≠ 0 := by rintro rfl; exact (lt_irrefl _ hl)
    rw [zero_sub,one_div,inv_neg,Complex.neg_im,Complex.inv_im, neg_div,neg_neg]
    exact div_neg_of_neg_of_pos hl (Complex.normSq_pos.mpr hne)
  rw [hs.natDegree_eq_card_roots] at hd
  obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp hd
  change Complex.imAddGroupHom _ < 0
  rw [map_multiset_sum, Multiset.map_map]
  simpa using (Multiset.sum_lt_sum (s := p.roots)
    (f := fun z => (1 / (0 - z) : ℂ).im) (g := fun _ => (0 : ℝ))
    (fun z hz => (hn z hz).le) ⟨z,hz,hn z hz⟩)

variable {S : Type*} [Fintype S] (c : S → ℝ) (u : S → ℂ) (v : S → ℝ) (d : ℕ)

def line : ℂ[X] :=
  ∑ s, C (c s : ℂ) * (C (u s) + C (v s : ℂ) * X)^d

theorem eval_line (z : ℂ) :
    (line c u v d).eval z = ∑ s, (c s : ℂ) * (u s + z * (v s : ℂ))^d := by
  simp [line, eval_finsetSum, mul_comm z]

theorem degree_line (h : 0 < ∑ s, c s * v s ^ d) :
    (line c u v d).natDegree = d ∧
    (line c u v d).leadingCoeff = ((∑ s, c s * v s ^ d : ℝ) : ℂ) := by
  have hb (s : S) : (C (u s) + C (v s : ℂ) * X).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  have hr : (line c u v d).coeff d = ((∑ s, c s * v s ^ d : ℝ) : ℂ) := by
    rw [line,finsetSum_coeff,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hc := coeff_pow_of_natDegree_le (m := d) (hb s)
    rw [mul_one] at hc
    simp [coeff_C_mul,hc,coeff_C]
  have hd : (line c u v d).natDegree = d := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (hr ▸ (by exact_mod_cast h.ne'))
    refine natDegree_sum_le_of_forall_le _ _ fun s _ => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left d (hb s)).trans_eq (Nat.mul_one _)
  exact ⟨hd,by rw [leadingCoeff,hd,hr]⟩

theorem line_derivative :
    (line c u v (d+1)).derivative.eval 0 =
    ((d+1 : ℕ) : ℂ) * ∑ s, ((c s * v s : ℝ) : ℂ) * u s ^ d := by
  rw [line, derivative_sum,eval_finsetSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [derivative_pow]
  ring


theorem derivative_im (hp : 0 < ∑ s, c s * v s ^ (d+1))
    (h : ∀ z : ℂ, 0 ≤ z.im → (∑ s, (c s : ℂ) * (u s + z * (v s : ℂ))^(d+1)) ≠ 0) :
    (((d+1 : ℕ) : ℂ) * (∑ s, ((c s * v s : ℝ) : ℂ) * u s ^ d) /
      (∑ s, (c s : ℂ) * u s ^ (d+1))).im < 0 := by
  have hd := (degree_line c u v (d+1) hp).1
  have hr := logderiv (p := line c u v (d+1)) (by rw [hd]; exact Nat.succ_pos _)
    (fun z hz => by rw [eval_line]; exact h z hz)
  simpa only [line_derivative,eval_line,zero_mul,add_zero] using hr

theorem real_axis (a : S → ℝ) :
    (∑ s, (c s : ℂ) * (Complex.I * a s)^d) =
    Complex.I ^ d * ((∑ s, c s * a s ^ d : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by push_cast; ring

private theorem pos_im {p q : ℝ} (hp : 0 < p)
    (h : (((d+1 : ℕ) : ℂ) * (Complex.I ^ d * (q : ℂ)) /
      (Complex.I ^ (d+1) * (p : ℂ))).im < 0) : 0 < q := by
  have hne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : ((d+1 : ℕ) : ℂ) * (Complex.I ^ d * (q : ℂ)) /
      (Complex.I ^ (d+1) * (p : ℂ)) =
      -Complex.I * (((((d+1 : ℕ) : ℝ) * q / p : ℝ) : ℂ)) := by
    push_cast
    rw [pow_succ]
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [he, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im] at h
  by_contra! hq
  have hn := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (d+1)) hq) hp.le
  linarith

theorem next_pos (a : S → ℝ) (ha : 0 < ∑ s, c s * a s ^ (d+1))
    (hp : 0 < ∑ s, c s * v s ^ (d+1))
    (h : ∀ z : ℂ, 0 ≤ z.im →
      (∑ s, (c s : ℂ) * (Complex.I * a s + z * (v s : ℂ))^(d+1)) ≠ 0) :
    0 < ∑ s, c s * v s * a s ^ d := by
  have hr := derivative_im c (fun s => Complex.I * a s) v d hp h
  rw [real_axis (fun s => c s * v s), real_axis c] at hr
  exact pos_im d ha hr

end Hessian.Stable
