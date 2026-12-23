import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The matrix inequality of Lemma 2.5 and Appendix A

We use a common Newton margin δ, i.e. both Newton factors in (A.2) are at
most 1 - δ. All scalars here are real. In particular there is no assumption
that the deleted symmetric functions of order j + 1 are positive.
-/

namespace Hessian.MatrixPart

open Finset

/-- The step from (A.4) to monotonicity of the corrections from the off-diagonal
entries. The terms involving the i-th eigenvalue cancel. -/
theorem correction_step {X Y : ℝ} {ι : Type*} [Fintype ι]
    (b eig l m r : ι → ℝ) (a : ℝ) (hx : 0 < X) (hy : 0 < Y)
    (hX : ∀ i, X = m i + eig i * l i) (hY : ∀ i, Y = r i + eig i * m i)
    (hNewton : ∀ i, l i * r i ≤ m i ^ 2) :
    a - (∑ i, b i ^ 2 * m i) / Y ≤ a - (∑ i, b i ^ 2 * l i) / X := by
  apply sub_le_sub_left
  rw [div_le_div_iff₀ hx hy, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [hX i, hY i]
  linarith only [hNewton i]

/-- The scalar estimate for any negative eigenvalue -t of H, with its deletion D.
L,Q,P,R,S are the symmetric functions of D of successive degrees j-3 through j+1.
Set L = 0 for j = 2. X and Y denote σ_{j-2}(A) and σ_{j-1}(A).
N bounds the two trace factors. The block inequalities use a = a_j and b = a_{j-2}.

A single estimate δ R² ≤ (R - tP)(R + aP) covers both cases in the draft. -/
theorem negative_entry {δ N t L Q P R S X Y a b : ℝ}
    (hd : 0 < δ) (hn : 0 < N)
    (ht : 0 < t) (hl : 0 ≤ L) (hq : 0 < Q) (hp : 0 < P)
    (hz : 0 < R - t * P)
    (hL : P * L ≤ Q ^ 2) (hR : R * Q ≤ (1 - δ) * P ^ 2)
    (hS : S * P ≤ (1 - δ) * R ^ 2)
    (hX : Q - t * L ≤ N * X) (hY : P - t * Q ≤ N * Y)
    (hab : a ≤ b)
    (hsmall : P - t * Q + b * (Q - t * L) ≤ Y)
    (hbig : 0 ≤ S - t * R + a * (R - t * P)) :
    (t * Q) ^ 3 ≤ (N * (N + δ) / δ ^ 4) * X * Y * (R - t * P) := by
  have htp : t * P ≤ R := by linarith only [hz]
  have hr : 0 < R := lt_of_lt_of_le (mul_pos ht hp) htp
  have htq : t * Q ≤ (1 - δ) * P := by
    apply le_of_mul_le_mul_right _ hp
    calc
      t * Q * P = t * P * Q := by ring
      _ ≤ R * Q := by gcongr
      _ ≤ (1 - δ) * P ^ 2 := hR
      _ = _ := by ring
  have hy : δ * P ≤ P - t * Q := by linarith only [htq]
  have htq' : t * Q ≤ P := by linarith only [hy, mul_pos hd hp]
  have hq' : δ * Q ≤ Q - t * L := by
    have htl : t * L ≤ (1 - δ) * Q := by
      apply le_of_mul_le_mul_right _ hp
      calc
        t * L * P = t * (P * L) := by ring
        _ ≤ t * Q ^ 2 := by gcongr
        _ = t * Q * Q := by ring
        _ ≤ (1 - δ) * P * Q := by gcongr
        _ = _ := by ring
    linarith only [htl]
  have hqx := hq'.trans hX
  have hpy := hy.trans hY
  have hxpos : 0 < X := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hd hq) hqx) hn.le
  have hypos : 0 < Y := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hd hp) hpy) hn.le
  have hqpos : 0 < Q - t * L := lt_of_lt_of_le (mul_pos hd hq) hq'
  have ha : a * (Q - t * L) ≤ Y :=
    (mul_le_mul_of_nonneg_right hab hqpos.le).trans (by
      linarith only [hsmall, hy, mul_pos hd hp])
  have hinit : δ * R ^ 2 ≤ (R - t * P) * (R + a * P) := by
    linarith only [hS, mul_nonneg hbig hp.le]
  have haux : (R + a * P) * (Q - t * L) ≤ P * (P + Y) := by
    have h0 : R * (Q - t * L) ≤ R * Q :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg ht.le hl)) hr.le
    linarith only [h0, hR, mul_nonneg hd.le (sq_nonneg P), mul_le_mul_of_nonneg_left ha hp.le]
  have hpow : t ^ 3 * Q * P ≤ R ^ 2 := by
    calc
      _ = (t * Q) * (t ^ 2 * P) := by ring
      _ ≤ P * (t ^ 2 * P) := by gcongr
      _ = (t * P) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hmain : δ ^ 2 * t ^ 3 * Q ^ 2 ≤ (R - t * P) * (P + Y) := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = δ * (t ^ 3 * Q * P) * (δ * Q) := by ring
      _ ≤ δ * R ^ 2 * (Q - t * L) := by gcongr
      _ ≤ (R - t * P) * (R + a * P) * (Q - t * L) :=
        mul_le_mul_of_nonneg_right hinit hqpos.le
      _ = (R - t * P) * ((R + a * P) * (Q - t * L)) := by ring
      _ ≤ (R - t * P) * (P * (P + Y)) := mul_le_mul_of_nonneg_left haux hz.le
      _ = _ := by ring
  have hsum : δ * (P + Y) ≤ (N + δ) * Y := by linarith only [hpy]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (pow_pos hd 4)]
  calc
    _ = (δ ^ 2 * t ^ 3 * Q ^ 2) * (δ * Q) * δ := by ring
    _ ≤ (R - t * P) * (P + Y) * (N * X) * δ := by gcongr
    _ = (R - t * P) * (N * X) * (δ * (P + Y)) := by ring
    _ ≤ (R - t * P) * (N * X) * ((N + δ) * Y) := by gcongr
    _ = _ := by ring


section Symmetric
open Polynomial
variable {ι : Type*}

/-- Shifted indexing permits σ_{-1} = 0 without truncated subtraction.
For l ≥ 0, E x s (l+1) is σ_l of the entries x restricted to s. -/
noncomputable def E (x : ι → ℝ) (s : Finset ι) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (∏ i ∈ s, (1 + C (x i) * X : ℝ[X])).coeff k

@[simp] theorem E_zero (x : ι → ℝ) (s : Finset ι) : E x s 0 = 0 := rfl

@[simp] theorem E_one (x : ι → ℝ) (s : Finset ι) : E x s 1 = 1 := by
  simp [E, coeff_zero_eq_eval_zero, eval_prod]

variable [DecidableEq ι]

theorem deletion (x : ι → ℝ) {s : Finset ι} {i : ι} (hi : i ∈ s) (k : ℕ) :
    E x s (k + 1) = E x (s.erase i) (k + 1) + x i * E x (s.erase i) k := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [E]
    rw [← Finset.mul_prod_erase s (fun a => (1 + C (x a) * X : ℝ[X])) hi,
      add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]

theorem euler (x : ι → ℝ) (s : Finset ι) (k : ℕ) :
    (k : ℝ) * E x s (k + 1) = ∑ i ∈ s, x i * E x (s.erase i) k := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [E, Nat.cast_succ]
    rw [mul_comm, ← coeff_derivative, derivative_prod_finset, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    simp only [derivative_add, derivative_one, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, mul_one, coeff_mul_C]
    ring

/-- Newton's inequality with the dimension-free factor k/(k+1). The induction
uses a sum of squares and is valid for arbitrary real eigenvalues. -/
theorem newton (x : ι → ℝ) (s : Finset ι) (k : ℕ) :
    ((k : ℝ) + 1) * E x s (k + 2) * E x s k ≤
      (k : ℝ) * E x s (k + 1) ^ 2 := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [← Nat.cast_succ, euler, sq, ← mul_assoc, euler,
      Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have h : E x (s.erase i) (k + 2) * E x (s.erase i) k ≤
        E x (s.erase i) (k + 1) ^ 2 := by
      apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ) + 1 by positivity)
      linarith only [ih (s.erase i), sq_nonneg (E x (s.erase i) (k + 1))]
    rw [deletion x hi k, deletion x hi (k + 1)]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (x i))]

/-- The trace formula in the basis diagonalizing H. -/
theorem trace_formula (x : ι → ℝ) (s : Finset ι) (k : ℕ) :
    ∑ i ∈ s, E x (s.erase i) (k + 1) = ((s.card : ℝ) - k) * E x s (k + 1) := by
  rw [sub_mul, euler, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ s, E x s (k + 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (deletion x hi k).symm
    _ = _ := by simp

end Symmetric

section Arrow
variable {ι : Type*} [DecidableEq ι]

theorem newton_weak (x : ι → ℝ) (s : Finset ι) (k : ℕ) :
    E x s (k + 2) * E x s k ≤ E x s (k + 1) ^ 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ) + 1 by positivity)
  linarith only [newton x s k, sq_nonneg (E x s (k + 1))]

/-- Interlacing across deletion of any entry. No sign assumptions. -/
theorem deletion_pair (x : ι → ℝ) {s : Finset ι} {i : ι} (hi : i ∈ s) (k : ℕ) :
    E x s (k + 2) * E x (s.erase i) k ≤ E x s (k + 1) * E x (s.erase i) (k + 1) := by
  rw [deletion x hi k, deletion x hi (k+1)]
  linarith only [newton_weak x (s.erase i) k]

theorem deletion_pos (x : ι → ℝ) {s : Finset ι} {i : ι} (hi : i ∈ s) (k : ℕ)
    (h : ∀ l ≤ k + 1, 0 < E x s (l+1)) : 0 < E x (s.erase i) (k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun l hl => h l (by omega))
    exact pos_of_mul_pos_right
      (lt_of_lt_of_le (mul_pos (h (k+2) le_rfl) hprev) (deletion_pair x hi (k+1)))
      (h (k+1) (by omega)).le

/-- Symmetric functions of the arrowhead matrix with first entry a,
off-diagonal vector b and lower-right diagonal x, expanded in the first row. -/
noncomputable def block (a : ℝ) (b x : ι → ℝ) (s : Finset ι) (l : ℕ) : ℝ :=
  E x s (l+1) + a * E x s l - ∑ i ∈ s, b i ^ 2 * E x (s.erase i) (l-1)

@[simp] theorem block_zero (a : ℝ) (b x : ι → ℝ) (s : Finset ι) :
    block a b x s 0 = 1 := by simp [block]

/-- The numerator comparison for the correction coefficients of (A.4),
with no division and no signs imposed on the eigenvalues. -/
theorem correction_pair (a : ℝ) (b x : ι → ℝ) (s : Finset ι) (k : ℕ) :
    (block a b x s (k+1) - E x s (k+2)) * E x s k ≤
    (block a b x s k - E x s (k+1)) * E x s (k+1) := by
  cases k with
  | zero => simp
  | succ l =>
    have h : (∑ i ∈ s, b i ^ 2 * E x (s.erase i) l) * E x s (l+2) ≤
        (∑ i ∈ s, b i ^ 2 * E x (s.erase i) (l+1)) * E x s (l+1) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      linarith only [mul_le_mul_of_nonneg_left (deletion_pair x hi l) (sq_nonneg (b i))]
    simp only [block, Nat.add_sub_cancel]
    linarith only [h]

theorem block_pair (a : ℝ) (b x : ι → ℝ) (s : Finset ι) (k : ℕ) :
    block a b x s (k+1) * E x s k ≤ block a b x s k * E x s (k+1) := by
  linarith only [correction_pair a b x s k, newton_weak x s k]

/-- Restriction to H preserves the cone of one lower order. -/
theorem restriction (a : ℝ) (b x : ι → ℝ) (s : Finset ι) (k : ℕ)
    (h : ∀ l ≤ k + 1, 0 < block a b x s l) : 0 < E x s (k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun l hl => h l (by omega))
    exact pos_of_mul_pos_right
      (lt_of_lt_of_le (mul_pos (h (k+2) le_rfl) hprev) (block_pair a b x s (k+1)))
      (h (k+1) (by omega)).le

theorem trace_bound (a : ℝ) (b x : ι → ℝ) (s : Finset ι) (k : ℕ)
    (h : ∀ l ≤ k + 1, 0 < block a b x s l) :
    E x s (k+1) ≤ ((k : ℝ) + 1) * block a b x s k := by
  have he := restriction a b x s k h
  have hprev : 0 ≤ E x s k := by
    cases k with
    | zero => simp
    | succ k => exact (restriction a b x s k (fun l hl => h l (by omega))).le
  have hk : 0 < (k : ℝ) + 1 := by positivity
  apply le_of_mul_le_mul_right _ he
  linarith only [mul_le_mul_of_nonneg_left (correction_pair a b x s k) hk.le, newton x s k,
    mul_nonneg hk.le (mul_nonneg (h (k+1) le_rfl).le hprev)]

/-- Correction a_k in (A.4), with the index shifted by one. -/
noncomputable def corr (a : ℝ) (b x : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  (block a b x s (k+1) - E x s (k+2)) / E x s (k+1)

theorem corr_eq (a : ℝ) (b x : ι → ℝ) (s : Finset ι) (k : ℕ) (h : 0 < E x s (k+1)) :
    E x s (k+2) + corr a b x s k * E x s (k+1) = block a b x s (k+1) := by
  rw [corr, div_mul_cancel₀ _ h.ne']
  ring

theorem corr_le (a : ℝ) (b x : ι → ℝ) (s : Finset ι) (k : ℕ)
    (h : 0 < E x s (k+1)) (h' : 0 < E x s (k+2)) :
    corr a b x s (k+1) ≤ corr a b x s k :=
  (div_le_div_iff₀ h' h).mpr (correction_pair a b x s (k+1))

end Arrow

section Cubic
variable {ι : Type*} [DecidableEq ι]

theorem newton_margin (x : ι → ℝ) (s : Finset ι) (k : ℕ)
    {δ : ℝ} (h : δ * ((k : ℝ) + 1) ≤ 1) :
    E x s (k+2) * E x s k ≤ (1 - δ) * E x s (k+1) ^ 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ) + 1 by positivity)
  linarith only [newton x s k, mul_le_mul_of_nonneg_right h (sq_nonneg (E x s (k+1)))]

/-- A uniform constant for j = k + 2. -/
noncomputable def cubicConstant (k : ℕ) : ℝ :=
  let N := (k : ℝ) + 3
  let δ := 1 / N
  N * (N + δ) / δ ^ 4

theorem cubicConstant_pos (k : ℕ) : 0 < cubicConstant k := by
  unfold cubicConstant
  dsimp
  positivity

/-- The cubic inequality (2.8) for every diagonal entry after the change of basis
in the draft. The only hypothesis on a, b and x is positivity of their expanded
symmetric functions through degree j+1. One may take any index, without proving
the extremizer occurs at the smallest eigenvalue. Here j = k + 2. -/
theorem entry_cubic (a : ℝ) (b x : ι → ℝ) {s : Finset ι} {i : ι} (hi : i ∈ s)
    (k : ℕ) (h : ∀ l ≤ k+3, 0 < block a b x s l) :
    (max (E x (s.erase i) (k+2) - E x s (k+2)) 0) ^ 3 ≤
      cubicConstant k * block a b x s k * block a b x s (k+1) * E x s (k+3) := by
  let N := (k : ℝ) + 3
  let δ := 1 / N
  have hn : 0 < N := by unfold N; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hf : ∀ l ≤ k+2, 0 < E x s (l+1) := by
    intro l hl
    exact restriction a b x s l (fun m hm => h m (by omega))
  have hg : ∀ l ≤ k+1, 0 < E x (s.erase i) (l+1) := by
    intro l hl
    exact deletion_pos x hi l (fun m hm => hf m (by omega))
  have hq := hg k (by omega)
  have hp := hg (k+1) le_rfl
  have hz := hf (k+2) le_rfl
  have hy := hf (k+1) (by omega)
  have hx := hf k (by omega)
  have hX := h k (by omega)
  have hY := h (k+1) (by omega)
  have hbig := h (k+3) le_rfl
  have heq (l : ℕ) : E x (s.erase i) (l+1) - -x i * E x (s.erase i) l =
      E x s (l+1) := by rw [deletion x hi l]; ring
  by_cases ht : 0 < -x i
  · have hl : 0 ≤ E x (s.erase i) k := by
      cases k with
      | zero => simp
      | succ k => exact (hg k (by omega)).le
    have hdx : δ * (((k+1 : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [show δ = 1 / N from rfl, one_div, inv_mul_le_iff₀ hn]
      unfold N
      push_cast
      linarith
    have hdy : δ * (((k+2 : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [show δ = 1 / N from rfl, one_div, inv_mul_le_iff₀ hn]
      unfold N
      push_cast
      linarith
    have hb : corr a b x s (k+2) ≤ corr a b x s k :=
      (corr_le a b x s (k+1) hy hz).trans (corr_le a b x s k hx hy)
    have hX' : E x s (k+1) ≤ N * block a b x s k :=
      (trace_bound a b x s k (fun l hl => h l (by omega))).trans
        (mul_le_mul_of_nonneg_right (by unfold N; linarith) hX.le)
    have hY' : E x s (k+2) ≤ N * block a b x s (k+1) :=
      (trace_bound a b x s (k+1) (fun l hl => h l (by omega))).trans
        (mul_le_mul_of_nonneg_right (by unfold N; push_cast; linarith) hY.le)
    have hest := negative_entry hd hn ht hl hq hp
      (show 0 < E x (s.erase i) (k+3) - -x i * E x (s.erase i) (k+2) by
        rw [heq (k+2)]; exact hz)
      (newton_weak x (s.erase i) k)
      (newton_margin x (s.erase i) (k+1) hdx)
      (newton_margin x (s.erase i) (k+2) hdy)
      ((heq k).le.trans hX') ((heq (k+1)).le.trans hY') hb
      (by rw [heq k, heq (k+1), corr_eq a b x s k hx])
      (by rw [heq (k+3), heq (k+2), corr_eq a b x s (k+2) hz]; exact hbig.le)
    rw [heq (k+2)] at hest
    rw [show E x (s.erase i) (k+2) - E x s (k+2) = -x i * E x (s.erase i) (k+1)
        by linarith only [heq (k+1)], max_eq_left (mul_pos ht hq).le]
    exact hest
  · have hnon : E x (s.erase i) (k+2) ≤ E x s (k+2) := by
      rw [deletion x hi (k+1)]
      exact le_add_of_nonneg_right (mul_nonneg (by linarith only [ht]) hq.le)
    rw [max_eq_right (sub_nonpos.mpr hnon), zero_pow (by decide : 3 ≠ 0)]
    exact (mul_pos (mul_pos (mul_pos (cubicConstant_pos k) hX) hY) hz).le

end Cubic

open Matrix Polynomial
section Determinant
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [IsDomain R]

/-- Schur's formula with denominators cleared. -/
theorem det_border (A : Matrix Unit Unit R) (B : Matrix Unit ι R)
    (C : Matrix ι Unit R) (D : Matrix ι ι R) (hD : D.det ≠ 0) :
    (fromBlocks A B C D).det = D.det * A () () - (B * D.adjugate * C) () () := by
  let L := fromBlocks (D.det • (1 : Matrix Unit Unit R)) (-(B * D.adjugate)) (0 : Matrix ι Unit R)
    (1 : Matrix ι ι R)
  have hL : L.det = D.det := by
    unfold L
    rw [det_fromBlocks_zero₂₁, det_unique]
    simp
  have hzero : (D.det • (1 : Matrix Unit Unit R)) * B + -(B * D.adjugate) * D = 0 := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc, adjugate_mul,
      Matrix.mul_smul, Matrix.mul_one, add_neg_cancel]
  apply mul_left_cancel₀ hD
  conv_lhs => lhs; rw [← hL]
  rw [← det_mul]
  unfold L
  rw [fromBlocks_multiply, hzero, Matrix.zero_mul, Matrix.one_mul, Matrix.zero_mul,
    Matrix.one_mul, zero_add, zero_add, det_fromBlocks_zero₁₂, det_unique, Matrix.smul_mul,
    Matrix.one_mul, Matrix.neg_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]
  rw [mul_comm D.det (_ - _), sub_eq_add_neg]

/-- Explicit determinant of the bordered diagonal matrix. -/
theorem det_arrow (a : R) (b c d : ι → R) (h : (diagonal d).det ≠ 0) :
    (fromBlocks (a • (1 : Matrix Unit Unit R)) (replicateRow Unit b)
      (replicateCol Unit c) (diagonal d)).det =
      a * (∏ i, d i) - ∑ i, (b i * c i) * ∏ l ∈ univ.erase i, d l := by
  rw [det_border _ _ _ _ h, det_diagonal, adjugate_diagonal]
  simp only [Matrix.smul_apply, smul_eq_mul, one_apply_eq, mul_one]
  rw [mul_comm _ a, Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, replicateRow_apply, replicateCol_apply]
  ring

end Determinant

section Characteristic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def pencil (A : Matrix ι ι ℝ) : Matrix ι ι ℝ[X] :=
  1 + (X : ℝ[X]) • A.map (Polynomial.C : ℝ →+* ℝ[X])

/-- σ_l(A) as the coefficient of X^l in det(I + XA). -/
noncomputable def sigma (A : Matrix ι ι ℝ) (l : ℕ) : ℝ :=
  (pencil A).det.coeff l

noncomputable def arrow (a : ℝ) (b x : ι → ℝ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  fromBlocks (a • (1 : Matrix Unit Unit ℝ)) (replicateRow Unit b)
    (replicateCol Unit b) (diagonal x)

omit [Fintype ι] in
theorem pencil_diag (x : ι → ℝ) :
    pencil (diagonal x) = diagonal (fun i => 1 + C (x i) * X) := by
  ext i j
  by_cases h : i = j <;> simp [pencil, h]

theorem pencil_diag_det_ne (x : ι → ℝ) :
    (diagonal (fun i => 1 + C (x i) * X)).det ≠ 0 := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  simp [det_diagonal, eval_prod] at h'

omit [Fintype ι] in
theorem pencil_arrow (a : ℝ) (b x : ι → ℝ) :
    pencil (arrow a b x) =
    fromBlocks ((1 + C a * X) • (1 : Matrix Unit Unit ℝ[X]))
      (replicateRow Unit (fun i => C (b i) * X))
      (replicateCol Unit (fun i => C (b i) * X))
      (diagonal (fun i => 1 + C (x i) * X)) := by
  ext i j
  cases i with
  | inl i =>
    cases j <;> simp [pencil, arrow]
  | inr i =>
    cases j with
    | inl j => simp [pencil, arrow]
    | inr j =>
      by_cases h : i = j <;>
        simp [pencil, arrow, h]

theorem sigma_arrow (a : ℝ) (b x : ι → ℝ) (l : ℕ) :
    sigma (arrow a b x) l = block a b x univ l := by
  rw [sigma, pencil_arrow, det_arrow _ _ _ _ (pencil_diag_det_ne x), block]
  rw [add_mul, one_mul, mul_assoc, coeff_sub, coeff_add, coeff_C_mul, finsetSum_coeff]
  congr 1
  · cases l <;> simp only [E, coeff_X_mul, coeff_X_mul_zero, mul_zero]
  · apply Finset.sum_congr rfl
    intro i _
    rw [show C (b i) * X * (C (b i) * X) = C (b i ^ 2) * (X * X) by rw [map_pow]; ring,
      mul_assoc, mul_assoc, coeff_C_mul]
    cases l with
    | zero => simp [E]
    | succ l =>
      cases l <;> simp [E, coeff_X_mul]

end Characteristic

section Directions
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Direction p in an adapted basis, of arbitrary scale. -/
noncomputable def axis (r : ℝ) : Unit ⊕ ι → ℝ := Sum.elim (fun _ => r) (fun _ => 0)

/-- The quadratic evaluation p · T_j(A) p directly by directional differentiation. -/
noncomputable def newtonForm (A : Matrix ι ι ℝ) (p : ι → ℝ) (j : ℕ) : ℝ :=
  deriv (fun t : ℝ => sigma (A + t • vecMulVec p p) (j+1)) 0

/-- The quadratic evaluation of the linearized Newton tensor.
The argument w is applied to both free indices. -/
noncomputable def linearized (A : Matrix ι ι ℝ) (p w : ι → ℝ) (j : ℕ) : ℝ :=
  deriv (fun t : ℝ => newtonForm (A + t • vecMulVec p p) w j) 0

theorem sigma_axis (A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) (r t : ℝ) (j : ℕ) :
    sigma (A + t • vecMulVec (axis r) (axis r)) (j+1) =
      sigma A (j+1) + t * r ^ 2 * sigma A.toBlocks₂₂ j := by
  let i : Unit ⊕ ι := Sum.inl ()
  let v : Unit ⊕ ι → ℝ[X] := Sum.elim (fun _ => C (t * r ^ 2) * X) (fun _ => 0)
  have he : pencil (A + t • vecMulVec (axis r) (axis r)) =
      (pencil A).updateRow i (pencil A i + v) := by
    ext x y : 1
    cases x <;> cases y <;>
      simp [pencil, Matrix.updateRow_apply, v, i, axis, Matrix.vecMulVec_apply]; ring
  have hv : (pencil A).updateRow i v =
      fromBlocks ((C (t * r ^ 2) * X) • (1 : Matrix Unit Unit ℝ[X]))
        (0 : Matrix Unit ι ℝ[X]) (pencil A).toBlocks₂₁ (pencil A.toBlocks₂₂) := by
    ext x y : 1
    cases x <;> cases y <;>
      simp [pencil, Matrix.updateRow_apply, v, i, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
        Matrix.one_apply]
  unfold sigma
  rw [he, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, hv, det_fromBlocks_zero₁₂,
    det_unique (n := Unit), Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_assoc,
    coeff_add, coeff_C_mul, coeff_X_mul]

theorem sigma_rank_diagonal (x w : ι → ℝ) (t : ℝ) (j : ℕ) :
    sigma (diagonal x + t • vecMulVec w w) (j+1) =
      sigma (diagonal x) (j+1) + t * ∑ i, w i ^ 2 * E x (univ.erase i) (j+1) := by
  let b := fun i => -(C (w i) : ℝ[X])
  let c := fun i => C (t * w i) * (X : ℝ[X])
  let d := fun i => 1 + C (x i) * (X : ℝ[X])
  have h : pencil (diagonal x + t • vecMulVec w w) =
      diagonal d - replicateCol Unit c * replicateRow Unit b := by
    ext i l : 1
    by_cases hi : i = l <;>
      simp [pencil, b, c, d, hi, Matrix.mul_apply, Matrix.vecMulVec_apply] <;> ring
  have hb : ∀ i, b i * c i = C (-(t * w i ^ 2)) * X := by
    intro i
    simp [b, c]
    ring
  unfold sigma
  rw [h, ← det_fromBlocks_one₁₁, pencil_diag]
  have hone : (1 : Matrix Unit Unit ℝ[X]) = (1 : ℝ[X]) • (1 : Matrix Unit Unit ℝ[X]) :=
    (one_smul _ _).symm
  rw [hone, det_arrow _ _ _ _ (pencil_diag_det_ne x), one_mul, det_diagonal,
    coeff_sub, finsetSum_coeff, sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hb, mul_assoc, coeff_C_mul, coeff_X_mul, neg_mul, neg_neg, mul_assoc]
  rfl

theorem newtonForm_axis (A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) (r : ℝ) (j : ℕ) :
    newtonForm A (axis r) j = r ^ 2 * sigma A.toBlocks₂₂ j := by
  unfold newtonForm
  simp_rw [sigma_axis, mul_assoc]
  rw [deriv_const_add, deriv_mul_const (show DifferentiableAt ℝ (fun t : ℝ => t) 0 from differentiableAt_id), deriv_id'', one_mul]


theorem pencil_det_ne (A : Matrix ι ι ℝ) : (pencil A).det ≠ 0 := by
  have h : (evalRingHom 0).mapMatrix (pencil A) = (1 : Matrix ι ι ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [pencil, RingHom.mapMatrix_apply, Matrix.one_apply, hij]
  intro heq
  have he := (evalRingHom (0 : ℝ)).map_det (pencil A)
  rw [heq, map_zero, h, det_one] at he
  exact zero_ne_one he

theorem sigma_affine (A : Matrix ι ι ℝ) (w : ι → ℝ) (l : ℕ) :
    ∃ d : ℝ, ∀ t : ℝ, sigma (A + t • vecMulVec w w) l = sigma A l + t * d := by
  let B := replicateRow Unit (fun i => C (w i) : ι → ℝ[X])
  let U := replicateCol Unit (fun i => C (w i) * X : ι → ℝ[X])
  refine ⟨((B * (pencil A).adjugate * U) () ()).coeff l, ?_⟩
  intro t
  have h : pencil (A + t • vecMulVec w w) = pencil A - (-(C t) • U) * B := by
    ext i j : 1
    simp [pencil, B, U, Matrix.mul_apply, vecMulVec_apply]
    ring
  unfold sigma
  rw [h, ← det_fromBlocks_one₁₁, det_border _ _ _ _ (pencil_det_ne A),
    one_apply_eq, mul_one, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, neg_mul, sub_neg_eq_add,
    coeff_add, coeff_C_mul]

theorem deriv_affine (a b : ℝ) : deriv (fun t : ℝ => a + t * b) 0 = b := by
  simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a).deriv

/-- Computing the second variation for the axis direction of the draft. -/
theorem linearized_arrow (a r : ℝ) (b x : ι → ℝ) (w : Unit ⊕ ι → ℝ) (j : ℕ) :
    linearized (arrow a b x) (axis r) w (j+1) =
      r ^ 2 * ∑ i, w (Sum.inr i) ^ 2 * E x (univ.erase i) (j+1) := by
  let A := arrow a b x
  let v := fun i => w (Sum.inr i)
  let q := ∑ i, v i ^ 2 * E x (univ.erase i) (j+1)
  obtain ⟨d, hd⟩ := sigma_affine A w (j+2)
  have he (t s : ℝ) :
      sigma (A + t • vecMulVec (axis r) (axis r) + s • vecMulVec w w) (j+2) =
        (sigma A (j+2) + t * r ^ 2 * sigma (diagonal x) (j+1)) + s * (d + t * (r ^ 2 * q)) := by
    have hD : (A + s • vecMulVec w w).toBlocks₂₂ = diagonal x + s • vecMulVec v v := rfl
    rw [add_right_comm, sigma_axis, hd, hD, sigma_rank_diagonal]
    dsimp [q]
    ring
  change deriv (fun t : ℝ => deriv (fun s : ℝ =>
      sigma (A + t • vecMulVec (axis r) (axis r) + s • vecMulVec w w) (j+2)) 0) 0 = r ^ 2 * q
  simp_rw [he, deriv_affine]

theorem newtonForm_arrow (a r : ℝ) (b x : ι → ℝ) (j : ℕ) :
    newtonForm (arrow a b x) (axis r) j = r ^ 2 * E x univ (j+1) := by
  rw [newtonForm_axis]
  have h : (arrow a b x).toBlocks₂₂ = diagonal x := rfl
  rw [h, sigma, pencil_diag, det_diagonal]
  rfl

end Directions

section Orthogonal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rotate_sigma {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (A : Matrix ι ι ℝ) (j : ℕ) :
    sigma (U * A * Uᵀ) j = sigma A j := by
  let f : ℝ →+* ℝ[X] := C
  have hp : ∀ M : Matrix ι ι ℝ, pencil M = 1 + (X : ℝ[X]) • f.mapMatrix M := by
    intro M
    rfl
  unfold sigma
  rw [hp, hp, map_mul, map_mul, ← Matrix.mul_smul, det_one_add_mul_comm,
    Matrix.smul_mul, ← Matrix.mul_assoc, ← map_mul, hU, map_one, Matrix.one_mul]

omit [DecidableEq ι] in
theorem rotate_perturb (U A : Matrix ι ι ℝ) (p : ι → ℝ) (t : ℝ) :
    U * (A + t • vecMulVec p p) * Uᵀ =
      U * A * Uᵀ + t • vecMulVec (U *ᵥ p) (U *ᵥ p) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

theorem rotate_form {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix ι ι ℝ) (p : ι → ℝ) (j : ℕ) :
    newtonForm (U * A * Uᵀ) (U *ᵥ p) j = newtonForm A p j := by
  unfold newtonForm
  simp_rw [← rotate_perturb, rotate_sigma hU]

theorem rotate_lin {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix ι ι ℝ) (p w : ι → ℝ) (j : ℕ) :
    linearized (U * A * Uᵀ) (U *ᵥ p) (U *ᵥ w) j = linearized A p w j := by
  unfold linearized
  simp_rw [← rotate_perturb, rotate_form hU]

theorem rotate_dot {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (p : ι → ℝ) :
    (U *ᵥ p) ⬝ᵥ (U *ᵥ p) = p ⬝ᵥ p := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

/-- Reflection sending one vector to another of equal length. -/
theorem reflect (p q : ι → ℝ) (h : p ⬝ᵥ p = q ⬝ᵥ q) :
    ∃ U : Matrix ι ι ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ U *ᵥ p = q := by
  by_cases he : p = q
  · exact ⟨1, by simp, by simp, by simpa⟩
  let v := p - q
  let d := 2 / (v ⬝ᵥ v)
  have h0 : v ⬝ᵥ v ≠ 0 := by
    rw [Ne, dotProduct_self_eq_zero]
    exact sub_ne_zero.mpr he
  have hv : d * (v ⬝ᵥ v) = 2 := div_mul_cancel₀ _ h0
  let U := (1 : Matrix ι ι ℝ) - d • vecMulVec v v
  have hs : Uᵀ = U := by
    unfold U
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  have hu : U * U = 1 := by
    unfold U
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
      ← mul_smul d (v ⬝ᵥ v), hv, two_smul, smul_add]
    abel
  refine ⟨U, by rw [hs, hu], by rw [hs, hu], ?_⟩
  have hp : d * (v ⬝ᵥ p) = 1 := by
    have h2 : v ⬝ᵥ v = 2 * (v ⬝ᵥ p) := by
      unfold v
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, sub_dotProduct,
        dotProduct_comm p q, h]
      ring
    rw [h2] at hv
    linarith only [hv]
  unfold U
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  ext i
  change p i - d * (v i * (v ⬝ᵥ p)) = q i
  rw [mul_comm (v i), ← mul_assoc, hp, one_mul]
  simp [v]

theorem orthogonal_diag (A : Matrix ι ι ℝ) (hs : Aᵀ = A) :
    ∃ (U : Matrix ι ι ℝ) (x : ι → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      U * A * Uᵀ = diagonal x := by
  have hA : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hs]
  let V := hA.eigenvectorUnitary
  refine ⟨(V : Matrix ι ι ℝ)ᵀ, hA.eigenvalues, ?_, ?_, ?_⟩
  · simpa [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self V
  · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self V
  · have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rw [Matrix.transpose_transpose]
    exact h

end Orthogonal

section Adapted
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem axis_dot (r : ℝ) : (axis r : Unit ⊕ ι → ℝ) ⬝ᵥ axis r = r ^ 2 := by
  simp [dotProduct, Fintype.sum_sum_type, axis, sq]

omit [Fintype ι] in
theorem arrow_identity {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} {x : ι → ℝ}
    (hA : Aᵀ = A) (hD : A.toBlocks₂₂ = diagonal x) :
    A = arrow (A (Sum.inl ()) (Sum.inl ())) (fun i => A (Sum.inl ()) (Sum.inr i)) x := by
  ext i j
  cases i with
  | inl i => cases j <;> simp [arrow]
  | inr i =>
    cases j with
    | inl j =>
      change A (Sum.inr i) (Sum.inl ()) = A (Sum.inl ()) (Sum.inr i)
      exact congrArg (fun M => M (Sum.inl ()) (Sum.inr i)) hA
    | inr j => exact congrArg (fun M => M i j) hD

/-- Simultaneous adaptation of the axis to p and diagonalization on the
orthogonal hyperplane. The index type has dimension 1 + card ι. -/
theorem adapted (A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) (p : Unit ⊕ ι → ℝ)
    (hA : Aᵀ = A) :
    ∃ (U : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) (a r : ℝ) (b x : ι → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ U *ᵥ p = axis r ∧ U * A * Uᵀ = arrow a b x := by
  have hpos : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg (fun i _ => mul_self_nonneg (p i))
  let r := Real.sqrt (p ⬝ᵥ p)
  obtain ⟨W, hW, hW', hWp⟩ := reflect p (axis r) (by rw [axis_dot, Real.sq_sqrt hpos])
  let B := W * A * Wᵀ
  have hb : Bᵀ = B := by
    unfold B
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]
  have hD : B.toBlocks₂₂ᵀ = B.toBlocks₂₂ := by
    ext i j
    exact congrArg (fun M => M (Sum.inr i) (Sum.inr j)) hb
  obtain ⟨V, x, hv, hv', hvd⟩ := orthogonal_diag _ hD
  let L := fromBlocks (1 : Matrix Unit Unit ℝ) (0 : Matrix Unit ι ℝ)
    (0 : Matrix ι Unit ℝ) V
  have hL : Lᵀ * L = 1 := by
    unfold L
    rw [fromBlocks_transpose, fromBlocks_multiply]
    simp [hv]
  have hL' : L * Lᵀ = 1 := by
    unfold L
    rw [fromBlocks_transpose, fromBlocks_multiply]
    simp [hv']
  have hLP : L *ᵥ axis r = axis r := by
    unfold L
    rw [fromBlocks_mulVec]
    simp [axis, Function.comp_def]
    rw [show V *ᵥ (fun _ => (0 : ℝ)) = (fun _ => (0 : ℝ)) from Matrix.mulVec_zero V]
  have hLD : (L * B * Lᵀ).toBlocks₂₂ = diagonal x := by
    rw [← hvd]
    conv_lhs => rw [← fromBlocks_toBlocks B]
    unfold L
    rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp
  have hLB : (L * B * Lᵀ)ᵀ = L * B * Lᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hb, Matrix.mul_assoc L B]
  refine ⟨L * W, (L * B * Lᵀ) (Sum.inl ()) (Sum.inl ()), r, (fun i => (L * B * Lᵀ) (Sum.inl ()) (Sum.inr i)), x, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᵀ, hL, Matrix.one_mul, hW]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW', Matrix.one_mul, hL']
  · rw [← Matrix.mulVec_mulVec, hWp, hLP]
  · rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc L W, Matrix.mul_assoc L]
    exact arrow_identity hLB hLD

end Adapted

section Estimate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Trace in the standard orthonormal basis. -/
noncomputable def linTrace (A : Matrix ι ι ℝ) (p : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ i, linearized A p (Pi.single i 1) j

theorem trace_identity (A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) (p : Unit ⊕ ι → ℝ)
    (hA : Aᵀ = A) (k : ℕ) :
    linTrace A p (k+1) =
      ((Fintype.card (Unit ⊕ ι) : ℝ) - ((k : ℝ) + 1)) * newtonForm A p k := by
  obtain ⟨U,a,r,b,x,hU,hu,hp,h⟩ := adapted A p hA
  have hrow (i : ι) : ∑ l, (U *ᵥ Pi.single l 1) (Sum.inr i) ^ 2 = 1 := by
    have hr := congrArg (fun M => M (Sum.inr i) (Sum.inr i)) hu
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hr
    simpa [Matrix.mulVec_single, sq, Matrix.col] using hr
  have he (w : Unit ⊕ ι → ℝ) : linearized A p w (k+1) =
      r ^ 2 * ∑ i, (U *ᵥ w) (Sum.inr i) ^ 2 * E x (univ.erase i) (k+1) := by
    rw [← rotate_lin hU, hp, h, linearized_arrow]
  rw [linTrace, ← rotate_form hU A p, hp, h, newtonForm_arrow]
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hrow, one_mul]
  rw [trace_formula, Finset.card_univ, Fintype.card_sum, Fintype.card_unit, Nat.cast_add,
    Nat.cast_one]
  ring

/-- Positivity of σ through degree l, including the trivial order zero. -/
def cone (l : ℕ) (A : Matrix ι ι ℝ) : Prop :=
  Aᵀ = A ∧ ∀ i ≤ l, 0 < sigma A i

theorem arrow_cone {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} {l : ℕ}
    (h : cone l A) {a : ℝ} {b x : ι → ℝ} {U : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}
    (hU : Uᵀ * U = 1) (he : U * A * Uᵀ = arrow a b x) :
    ∀ i ≤ l, 0 < block a b x univ i := by
  intro i hi
  rw [← sigma_arrow, ← he, rotate_sigma hU]
  exact h.2 i hi

theorem linearized_nonneg {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (k : ℕ)
    (h : cone (k+2) A) (p w : Unit ⊕ ι → ℝ) :
    0 ≤ linearized A p w (k+1) := by
  obtain ⟨U,a,r,b,x,hU,_,hp,he⟩ := adapted A p h.1
  rw [← rotate_lin hU, he, hp, linearized_arrow]
  apply mul_nonneg (sq_nonneg _)
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg (sq_nonneg _)
  apply le_of_lt
  apply deletion_pos x hi k
  intro l hl
  exact restriction a b x univ l (fun m hm => arrow_cone h hU he m (by omega))

omit [DecidableEq ι] in
theorem sum_tail_le (w : Unit ⊕ ι → ℝ) (hw : w ⬝ᵥ w = 1) :
    ∑ i, w (Sum.inr i) ^ 2 ≤ 1 := by
  unfold dotProduct at hw
  rw [Fintype.sum_sum_type, Fintype.sum_unique] at hw
  simp only [sq]
  linarith only [hw, mul_self_nonneg (w (Sum.inl default))]

theorem first_order (A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) (p w : Unit ⊕ ι → ℝ)
    (hA : Aᵀ = A) (hw : w ⬝ᵥ w = 1) :
    linearized A p w 1 ≤ newtonForm A p 0 := by
  obtain ⟨U,a,r,b,x,hU,_,hp,he⟩ := adapted A p hA
  rw [← rotate_lin hU, ← rotate_form hU A p, he, hp, linearized_arrow,
    newtonForm_arrow]
  simp only [Nat.zero_add, E_one, mul_one]
  simpa using mul_le_mul_of_nonneg_left
    (sum_tail_le (U *ᵥ w) ((rotate_dot hU w).trans hw)) (sq_nonneg r)

variable [Nonempty ι]

theorem adapted_cubic (a r : ℝ) (b x : ι → ℝ) (w : Unit ⊕ ι → ℝ) (k : ℕ)
    (h : ∀ l ≤ k+3, 0 < block a b x univ l) (hw : w ⬝ᵥ w = 1) :
    (max (linearized (arrow a b x) (axis r) w (k+2) -
      newtonForm (arrow a b x) (axis r) (k+1)) 0) ^ 3 ≤
    cubicConstant k * (r ^ 2) ^ 2 * block a b x univ k *
      block a b x univ (k+1) * newtonForm (arrow a b x) (axis r) (k+2) := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image univ
    (fun i => E x (univ.erase i) (k+2)) Finset.univ_nonempty
  have hm0 : 0 ≤ E x (univ.erase i) (k+2) := by
    apply le_of_lt
    apply deletion_pos x hi (k+1)
    intro l hl
    exact restriction a b x univ l (fun m hm => h m (by omega))
  have hsum : ∑ l, w (Sum.inr l) ^ 2 * E x (univ.erase l) (k+2) ≤
      E x (univ.erase i) (k+2) := by
    calc
      _ ≤ ∑ l, w (Sum.inr l) ^ 2 * E x (univ.erase i) (k+2) :=
        Finset.sum_le_sum (fun l hl => mul_le_mul_of_nonneg_left (hm l hl) (sq_nonneg _))
      _ = (∑ l, w (Sum.inr l) ^ 2) * E x (univ.erase i) (k+2) := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_of_le_one_left hm0 (sum_tail_le w hw)
  rw [linearized_arrow, newtonForm_arrow, newtonForm_arrow, ← mul_sub,
    ← mul_zero (r ^ 2), ← mul_max_of_nonneg _ _ (sq_nonneg r), mul_pow]
  calc
    _ ≤ (r ^ 2) ^ 3 * (max (E x (univ.erase i) (k+2) - E x univ (k+2)) 0) ^ 3 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right hsum _) le_rfl) _
    _ ≤ (r ^ 2) ^ 3 * (cubicConstant k * block a b x univ k *
        block a b x univ (k+1) * E x univ (k+3)) :=
      mul_le_mul_of_nonneg_left (entry_cubic a b x hi k h) (by positivity)
    _ = _ := by ring

/-- The spectral estimate tested against every unit vector w.
The center is the normalized trace by trace_identity. -/
theorem spectral_open {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (p w : Unit ⊕ ι → ℝ) (k : ℕ)
    (h : cone (k+3) A) (hw : w ⬝ᵥ w = 1) :
    (max (linearized A p w (k+2) - newtonForm A p (k+1)) 0) ^ 3 ≤
    cubicConstant k * (p ⬝ᵥ p) ^ 2 * sigma A k * sigma A (k+1) * newtonForm A p (k+2) := by
  obtain ⟨U,a,r,b,x,hU,_,hp,he⟩ := adapted A p h.1
  have hc := arrow_cone h hU he
  have hw' := (rotate_dot hU w).trans hw
  rw [← rotate_lin hU, ← rotate_form hU A p, ← rotate_form hU A p, ← rotate_dot hU p,
    ← rotate_sigma hU A k, ← rotate_sigma hU A (k+1), he, hp, axis_dot, sigma_arrow, sigma_arrow]
  exact adapted_cubic a r b x _ k hc hw'

end Estimate

section ClosedCone
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coefficientwise continuity of the determinant pencil. -/
theorem continuous_sigma (j : ℕ) :
    Continuous (fun A : Matrix ι ι ℝ => sigma A j) := by
  have entry (i l : ι) (k : ℕ) :
      Continuous (fun A : Matrix ι ι ℝ => (pencil A i l).coeff k) := by
    simp only [pencil, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      coeff_add, coeff_mul_C]
    exact continuous_const.add (continuous_const.mul (continuous_id.matrix_elem i l))
  have prod (π : Equiv.Perm ι) (s : Finset ι) (k : ℕ) :
      Continuous (fun A : Matrix ι ι ℝ => (∏ i ∈ s, pencil A (π i) i).coeff k) := by
    induction s using Finset.induction_on generalizing k with
    | empty => simp; exact continuous_const
    | @insert i s hi ih =>
      simp_rw [Finset.prod_insert hi, coeff_mul]
      exact continuous_finsetSum _ (fun l _ => (entry _ _ _).mul (ih _))
  simp_rw [sigma, det_apply', finsetSum_coeff, coeff_mul]
  apply continuous_finsetSum
  intro π _
  apply continuous_finsetSum
  intro l _
  exact continuous_const.mul (prod π univ l.2)

/-- The first derivative is the unit finite difference because the rank-one
perturbation is affine. -/
theorem newtonForm_eq (A : Matrix ι ι ℝ) (p : ι → ℝ) (j : ℕ) :
    newtonForm A p j = sigma (A + vecMulVec p p) (j+1) - sigma A (j+1) := by
  obtain ⟨d, hd⟩ := sigma_affine A p (j+1)
  have h := hd 1
  rw [one_smul, one_mul] at h
  unfold newtonForm
  simp_rw [hd, deriv_affine, h]
  ring

theorem linearized_eq (A : Matrix ι ι ℝ) (p w : ι → ℝ) (j : ℕ) :
    linearized A p w j = newtonForm (A + vecMulVec p p) w j - newtonForm A w j := by
  obtain ⟨d, hd⟩ := sigma_affine A p (j+1)
  obtain ⟨e, he⟩ := sigma_affine (A + vecMulVec w w) p (j+1)
  have h (t : ℝ) : newtonForm (A + t • vecMulVec p p) w j =
      newtonForm A w j + t * (e - d) := by
    rw [newtonForm_eq, add_right_comm, hd, he, newtonForm_eq]
    ring
  have h' := h 1
  rw [one_smul, one_mul] at h'
  unfold linearized
  simp_rw [h, deriv_affine, h']
  ring

theorem continuous_newtonForm (p : ι → ℝ) (j : ℕ) :
    Continuous (fun A : Matrix ι ι ℝ => newtonForm A p j) := by
  simp_rw [newtonForm_eq]
  exact ((continuous_sigma _).comp (continuous_id.add continuous_const)).sub (continuous_sigma _)

theorem continuous_linearized (p w : ι → ℝ) (j : ℕ) :
    Continuous (fun A : Matrix ι ι ℝ => linearized A p w j) := by
  simp_rw [linearized_eq]
  exact ((continuous_newtonForm w j).comp (continuous_id.add continuous_const)).sub
    (continuous_newtonForm w j)

theorem closure_symmetric {A : Matrix ι ι ℝ} {l : ℕ} (h : A ∈ closure {B | cone l B}) :
    Aᵀ = A :=
  closure_minimal (s := {B : Matrix ι ι ℝ | cone l B}) (t := {B : Matrix ι ι ℝ | Bᵀ = B}) (fun _ hb => hb.1)
    (isClosed_eq continuous_id.matrix_transpose continuous_id) h

theorem positive_closed {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (k : ℕ)
    (h : A ∈ closure {B | cone (k+2) B}) (p w : Unit ⊕ ι → ℝ) :
    0 ≤ linearized A p w (k+1) :=
  closure_minimal (t := {B | 0 ≤ linearized B p w (k+1)})
    (fun _ hb => linearized_nonneg k hb p w)
    (isClosed_le continuous_const (continuous_linearized p w _)) h

/-- Normalization of the trace in (2.7) for j = k+1. -/
theorem normalize_trace {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (hA : Aᵀ = A)
    (p : Unit ⊕ ι → ℝ) (k : ℕ) (hk : k < Fintype.card ι) :
    linTrace A p (k+1) / ((Fintype.card ι : ℝ) - (k : ℝ)) = newtonForm A p k := by
  rw [trace_identity A p hA, Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one]
  have h : (k : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hk
  rw [show 1 + (Fintype.card ι : ℝ) - ((k : ℝ) + 1) = Fintype.card ι - (k : ℝ) by ring]
  exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr h.ne')

variable [Nonempty ι]

/-- Equation (2.8) on the closed cone, in its Rayleigh quotient form.
Here j = k+2 and n = 1 + card ι. -/
theorem spectral_closed {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (p w : Unit ⊕ ι → ℝ) (k : ℕ)
    (h : A ∈ closure {B | cone (k+3) B}) (hw : w ⬝ᵥ w = 1) :
    (max (linearized A p w (k+2) - newtonForm A p (k+1)) 0) ^ 3 ≤
    cubicConstant k * (p ⬝ᵥ p) ^ 2 * sigma A k * sigma A (k+1) * newtonForm A p (k+2) := by
  refine closure_minimal (t := {M | (max (linearized M p w (k+2) -
    newtonForm M p (k+1)) 0) ^ 3 ≤ cubicConstant k * (p ⬝ᵥ p) ^ 2 * sigma M k *
      sigma M (k+1) * newtonForm M p (k+2)}) (fun _ hb => spectral_open p w k hb hw)
        (isClosed_le ?_ ?_) h
  · exact (((continuous_linearized p w _).sub (continuous_newtonForm p _)).max
      continuous_const).pow 3
  · exact ((continuous_const.mul (continuous_sigma k)).mul (continuous_sigma (k+1))).mul
      (continuous_newtonForm p _)

end ClosedCone

section Representation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric matrix representing a real quadratic form by polarization. -/
noncomputable def polar (q : (ι → ℝ) → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i l => (q (Pi.single i 1 + Pi.single l 1) - q (Pi.single i 1) -
    q (Pi.single l 1)) / 2

omit [Fintype ι] in
theorem polar_symm (q : (ι → ℝ) → ℝ) : (polar q)ᵀ = polar q := by
  ext i l
  simp only [Matrix.transpose_apply, polar, Matrix.of_apply]
  rw [add_comm]
  ring

theorem polar_recover {q : (ι → ℝ) → ℝ} {M : Matrix ι ι ℝ}
    (hs : Mᵀ = M) (h : ∀ w, q w = w ⬝ᵥ M *ᵥ w) : polar q = M := by
  ext i l
  have hm : M l i = M i l := congrArg (fun N => N i l) hs
  simp only [polar, Matrix.of_apply, h, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    single_dotProduct, Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply, hm]
  ring

theorem conjugate_diagonal (U : Matrix ι ι ℝ) (d w : ι → ℝ) :
    w ⬝ᵥ ((Uᵀ * diagonal d * U) *ᵥ w) = ∑ i, (U *ᵥ w) i ^ 2 * d i := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

/-- T_j(A) is the matrix of the first variation. -/
noncomputable def tensor (A : Matrix ι ι ℝ) (j : ℕ) : Matrix ι ι ℝ :=
  polar (fun w => newtonForm A w j)

/-- DT_j(A)[p ⊗ p], obtained by differentiating each entry. -/
noncomputable def dTensor (A : Matrix ι ι ℝ) (p : ι → ℝ) (j : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i l => deriv (fun t : ℝ => tensor (A + t • vecMulVec p p) j i l) 0

theorem tensor_form {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (p : ι → ℝ) (j : ℕ) :
    p ⬝ᵥ (tensor A j *ᵥ p) = newtonForm A p j := by
  obtain ⟨U, x, hu, _, hd⟩ := orthogonal_diag A hs
  let d := fun i => E x (univ.erase i) (j+1)
  have hm : (Uᵀ * diagonal d * U)ᵀ = Uᵀ * diagonal d * U := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have h (w : ι → ℝ) :
      newtonForm A w j = w ⬝ᵥ ((Uᵀ * diagonal d * U) *ᵥ w) := by
    rw [conjugate_diagonal, ← rotate_form hu, hd, newtonForm]
    simp_rw [sigma_rank_diagonal, deriv_affine]
    rfl
  rw [tensor, polar_recover hm h]
  exact (h p).symm

theorem dTensor_polar (A : Matrix ι ι ℝ) (p : ι → ℝ) (j : ℕ) :
    dTensor A p j = polar (fun w => linearized A p w j) := by
  have h (t : ℝ) (w : ι → ℝ) : newtonForm (A + t • vecMulVec p p) w j =
      newtonForm A w j + t * linearized A p w j := by
    obtain ⟨d, hd⟩ := sigma_affine A p (j+1)
    obtain ⟨e, he⟩ := sigma_affine (A + vecMulVec w w) p (j+1)
    have h' (s : ℝ) : newtonForm (A + s • vecMulVec p p) w j =
        newtonForm A w j + s * (e - d) := by
      rw [newtonForm_eq, add_right_comm, hd, he, newtonForm_eq]
      ring
    unfold linearized
    simp_rw [h', deriv_affine]
  ext i l
  have ht (t : ℝ) : tensor (A + t • vecMulVec p p) j i l =
      tensor A j i l + t * polar (fun w => linearized A p w j) i l := by
    simp only [tensor, polar, Matrix.of_apply, h]
    ring
  simp only [dTensor, Matrix.of_apply, ht, deriv_affine]

theorem dTensor_form {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (hs : Aᵀ = A)
    (p w : Unit ⊕ ι → ℝ) (k : ℕ) :
    w ⬝ᵥ (dTensor A p (k+1) *ᵥ w) = linearized A p w (k+1) := by
  obtain ⟨U, a, r, b, x, hu, _, hp, he⟩ := adapted A p hs
  let d : Unit ⊕ ι → ℝ := Sum.elim (fun _ => 0)
      (fun i => r ^ 2 * E x (univ.erase i) (k+1))
  have hm : (Uᵀ * diagonal d * U)ᵀ = Uᵀ * diagonal d * U := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have h (v : Unit ⊕ ι → ℝ) :
      linearized A p v (k+1) = v ⬝ᵥ ((Uᵀ * diagonal d * U) *ᵥ v) := by
    rw [conjugate_diagonal, ← rotate_lin hu, he, hp, linearized_arrow, Fintype.sum_sum_type]
    simp only [d, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [dTensor_polar, polar_recover hm h]
  exact (h w).symm

end Representation

section MatrixStatements
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dTensor_hermitian (A : Matrix ι ι ℝ) (p : ι → ℝ) (j : ℕ) :
    (dTensor A p j).IsHermitian := by
  rw [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, dTensor_polar, polar_symm]

theorem trace_basis (M : Matrix ι ι ℝ) :
    M.trace = ∑ i, Pi.single i 1 ⬝ᵥ (M *ᵥ Pi.single i 1) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mulVec_single_one, single_dotProduct,
    one_mul, Matrix.col, Matrix.transpose_apply]

theorem dTensor_trace_eq {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (hs : Aᵀ = A)
    (p : Unit ⊕ ι → ℝ) (k : ℕ) :
    (dTensor A p (k+1)).trace = linTrace A p (k+1) := by
  rw [trace_basis, linTrace]
  apply Finset.sum_congr rfl
  intro i _
  exact dTensor_form hs p (Pi.single i 1) k

/-- Equation (2.7), with j = k+1 and n = card (Unit ⊕ ι). -/
theorem dTensor_trace {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (hs : Aᵀ = A)
    (p : Unit ⊕ ι → ℝ) (k : ℕ) :
    (dTensor A p (k+1)).trace =
    ((Fintype.card (Unit ⊕ ι) : ℝ) - ((k : ℝ)+1)) * (p ⬝ᵥ (tensor A k *ᵥ p)) := by
  rw [dTensor_trace_eq hs, trace_identity A p hs, tensor_form hs]

/-- Positive semidefiniteness in Lemma 2.5 for j = k+1. -/
theorem dTensor_posSemidef {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}
    (p : Unit ⊕ ι → ℝ) (k : ℕ) (h : A ∈ closure {B | cone (k+2) B}) :
    (dTensor A p (k+1)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (dTensor_hermitian _ _ _)
  intro w
  rw [star_trivial, dTensor_form (closure_symmetric h)]
  exact positive_closed k h p w

/-- The maximum of the actual eigenvalues from the spectral theorem. -/
noncomputable def largestEigenvalue [Nonempty ι] {M : Matrix ι ι ℝ} (h : M.IsHermitian) : ℝ :=
  (univ.image h.eigenvalues).max' (Finset.univ_nonempty.image _)

theorem largestEigenvalue_attained [Nonempty ι] {M : Matrix ι ι ℝ} (h : M.IsHermitian) :
    ∃ w : ι → ℝ, w ⬝ᵥ w = 1 ∧ w ⬝ᵥ (M *ᵥ w) = largestEigenvalue h := by
  have hmem : largestEigenvalue h ∈ univ.image h.eigenvalues :=
    Finset.max'_mem _ _
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp hmem
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have hu : Uᵀ * U = 1 := by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hw : (h.eigenvectorBasis i).ofLp ⬝ᵥ (h.eigenvectorBasis i).ofLp = 1 := by
    rw [← h.eigenvectorUnitary_mulVec, rotate_dot hu, single_dotProduct]
    simp
  refine ⟨(h.eigenvectorBasis i).ofLp, hw, ?_⟩
  rw [h.mulVec_eigenvectorBasis, dotProduct_smul, hw, smul_eq_mul, mul_one, he]

variable [Nonempty ι]

/-- Lemma 2.5 when j = 1, as a matrix inequality. -/
theorem dTensor_first {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (p : Unit ⊕ ι → ℝ)
    (hs : Aᵀ = A) :
    (((dTensor A p 1).trace / ((Fintype.card (Unit ⊕ ι) : ℝ) - 1)) •
      (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) - dTensor A p 1).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, dTensor_polar, polar_symm]
  intro w
  have htr : (dTensor A p 1).trace / ((Fintype.card (Unit ⊕ ι) : ℝ) - 1) =
      newtonForm A p 0 := by
    rw [dTensor_trace_eq hs]
    simpa using normalize_trace hs p 0 Fintype.card_pos
  rw [star_trivial, sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg, dTensor_form hs, htr]
  obtain ⟨U,a,r,b,x,hU,_,hp,he⟩ := adapted A p hs
  rw [← rotate_lin hU, ← rotate_form hU A p, ← rotate_dot hU w, he, hp, linearized_arrow,
    newtonForm_arrow]
  simp only [Nat.zero_add, E_one, mul_one, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, sq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_self_nonneg _)) (mul_self_nonneg _)

/-- Equation (2.8) exactly in eigenvalue form, j = k+2, n = 1 + card ι.
The constant depends only on j. -/
theorem dTensor_cubic {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (p : Unit ⊕ ι → ℝ)
    (k : ℕ) (hk : k+1 < Fintype.card ι) (h : A ∈ closure {B | cone (k+3) B}) :
    (max (largestEigenvalue (dTensor_hermitian A p (k+2)) -
      (dTensor A p (k+2)).trace / ((Fintype.card (Unit ⊕ ι) : ℝ) - ((k : ℝ)+2))) 0) ^ 3 ≤
    cubicConstant k * (p ⬝ᵥ p) ^ 2 * sigma A k * sigma A (k+1) *
      (p ⬝ᵥ (tensor A (k+2) *ᵥ p)) := by
  have hs := closure_symmetric h
  obtain ⟨w,hw,he⟩ := largestEigenvalue_attained (dTensor_hermitian A p (k+2))
  have hdim : ((Fintype.card (Unit ⊕ ι) : ℝ) - ((k : ℝ)+2)) =
      ((Fintype.card ι : ℝ) - ((k+1 : ℕ) : ℝ)) := by
    rw [Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one, Nat.cast_add,
      Nat.cast_one]
    ring
  rw [← he, dTensor_form hs, dTensor_trace_eq hs, hdim, normalize_trace hs p _ hk,
    tensor_form hs]
  exact spectral_closed p w k h hw

end MatrixStatements
end Hessian.MatrixPart
