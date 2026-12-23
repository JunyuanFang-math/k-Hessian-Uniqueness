import Hessian.Sigma

/-! Superadditivity of the elementary symmetric quotients on their open cones.
The induction uses deletion of a coordinate and the convexity of x²/y for y > 0.
The indexing of E starts at σ_{-1}. -/

open Finset Hessian.MatrixPart
noncomputable section
namespace Hessian.ConeAddition
variable {ι : Type*} {x y : ι → ℝ} {s : Finset ι} {k : ℕ}

def Good (x : ι → ℝ) (s : Finset ι) (k : ℕ) := ∀ l ≤ k, 0 < E x s (l+1)
def Q (x : ι → ℝ) (s : Finset ι) (k : ℕ) := E x s (k+2) / E x s (k+1)

theorem Good.lower (h : Good x s (k+1)) : Good x s k :=
  fun l hl => h l (by omega)

theorem Good.pos (h : Good x s (k+1)) : 0 < Q x s k :=
  div_pos (h _ le_rfl) (h _ (by omega))

variable [DecidableEq ι]

theorem Good.erase (h : Good x s (k+1)) {i : ι} (hi : i ∈ s) : Good x (s.erase i) k :=
  fun l hl => deletion_pos x hi l (fun j hj => h j (by omega))

private theorem denom (h : Good x s (k+1)) {i : ι} (hi : i ∈ s) :
    x i + Q x (s.erase i) k = E x s (k+2) / E x (s.erase i) (k+1) := by
  have hp := h.erase hi k le_rfl
  rw [deletion x hi (k+1), Q]
  field_simp
  ring

private theorem denom_pos (h : Good x s (k+1)) {i : ι} (hi : i ∈ s) :
    0 < x i + Q x (s.erase i) k := by
  rw [denom h hi]
  exact div_pos (h _ le_rfl) (h.erase hi k le_rfl)

private theorem ratio_sum (h : Good x s (k+1)) :
    ((k+2 : ℕ) : ℝ) * Q x s (k+1) =
      ∑ i ∈ s, (x i - (x i)^2 / (x i + Q x (s.erase i) k)) := by
  rw [Q, ← mul_div_assoc, euler, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [denom h hi, div_div_eq_mul_div]
  have hp := h (k+1) le_rfl
  field_simp
  rw [deletion x hi (k+1)]
  ring

private theorem frac {a b c u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : a+b ≤ c) :
    (u+v)^2/c ≤ u^2/a + v^2/b := by
  have h : 0 < a+b := by positivity
  apply (div_le_div_of_nonneg_left (sq_nonneg _) h hc).trans
  field_simp
  nlinarith only [sq_nonneg (u*b-v*a)]

/-- Addition preserves the open cone, and the next quotient is superadditive. -/
theorem add (hx : Good x s k) (hy : Good y s k) :
    Good (x+y) s k ∧ Q x s k + Q y s k ≤ Q (x+y) s k := by
  induction k generalizing s with
  | zero =>
    have h (z : ι → ℝ) : Q z s 0 = ∑ i ∈ s, z i := by
      simpa [Q] using euler z s 1
    refine ⟨fun l hl => by simp [Nat.eq_zero_of_le_zero hl], ?_⟩
    simp [h, Finset.sum_add_distrib]
  | succ k ih =>
    obtain ⟨hu,hq⟩ := ih hx.lower hy.lower
    have hz : Good (x+y) s (k+1) := by
      intro l hl
      rcases Nat.eq_or_lt_of_le hl with rfl|h
      · have h1 := (add_pos hx.pos hy.pos).trans_le hq
        have h2 := mul_pos h1 (hu k le_rfl)
        unfold Q at h2
        rwa [div_mul_cancel₀ _ (hu k le_rfl).ne'] at h2
      exact hu _ (by omega)
    refine ⟨hz, ?_⟩
    apply le_of_mul_le_mul_left _ (show 0 < ((k+2 : ℕ) : ℝ) by positivity)
    rw [mul_add, ratio_sum hx, ratio_sum hy, ratio_sum hz, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have ht := (ih (hx.erase hi) (hy.erase hi)).2
    have hc : x i + Q x (s.erase i) k + (y i + Q y (s.erase i) k) ≤
        (x+y) i + Q (x+y) (s.erase i) k := by
      rw [Pi.add_apply]
      linarith only [ht]
    have hh := frac (u := x i) (v := y i) (denom_pos hx hi) (denom_pos hy hi) hc
    simp only [Pi.add_apply] at hh ⊢
    linarith only [hh]

end Hessian.ConeAddition
