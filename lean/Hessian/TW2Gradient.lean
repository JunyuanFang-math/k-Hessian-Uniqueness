import Hessian.TW2Mass
import Mathlib.Tactic.FieldSimp

/-! # Theorem 4.1. Iteration of (4.18) and the Sobolev inequality (4.23) -/
noncomputable section
open Set MeasureTheory
namespace TW2
variable {n k l : ℕ} {q : ℝ}

def gradMass (l : ℕ) (q : ℝ) (V : Set (Space n)) (u : FieldFn n) :=
  ∫ x in V, ‖fderiv ℝ u x‖ ^ q * F l u x

/-- Cross multiplication includes k=n and avoids division by zero. -/
def GradRange (n k l : ℕ) (q : ℝ) :=
  0 ≤ q ∧ q * ((n : ℝ) - k) < n * ((k : ℝ) - l)

def GradBound (n k l : ℕ) (q : ℝ) :=
  ∀ U V : Set (Space n), IsOpen U → Interior V U →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u, Input k U u →
    gradMass l q V u ≤ C * size U u ^ ((l : ℝ) + q)

def boost (n : ℕ) : ℝ := n / ((n : ℝ) - 1)

/-- The starting Lᵖ bound, the powered form of (4.23), and one application
of the weighted cutoff estimate (4.18). None is an iteration hypothesis. -/
structure GradientInputs (n k : ℕ) : Prop where
  seed : ∀ p : ℝ, 0 ≤ p → p * ((n : ℝ)-1) < n → GradBound n k 0 p
  sobolev : 1 < n → 1 < k → ∀ p : ℝ, 1 ≤ p → (p-1) * ((n : ℝ)-k) < n * ((k : ℝ)-1) →
    ∀ U V : Set (Space n), IsOpen U → Interior V U →
    ∃ W D, Interior W U ∧ 0 ≤ D ∧ ∀ u, Input k U u →
      gradMass 0 (p * boost n) V u ≤ D * gradMass 0 p W u ^ boost n
  cutoff : ∀ j : ℕ, j+1 < k → ∀ p : ℝ, GradRange n k (j+1) p →
    ∀ U V : Set (Space n), IsOpen U → Interior V U →
    ∃ W D, Interior W U ∧ 0 ≤ D ∧ ∀ u, Input k U u →
      gradMass (j+1) p V u ≤ D * gradMass j (p+1) W u

lemma grad_range_step (h : GradRange n k (l+1) q) :
    GradRange n k l (q+1) := by
  unfold GradRange at *
  push_cast at h
  constructor
  · linarith [h.1]
  · linarith [h.2, Nat.cast_nonneg (α := ℝ) k]

lemma grad_nonneg (p : ℝ) (W : Set (Space n)) (u : FieldFn n) :
    0 ≤ gradMass 0 p W u := by
  apply integral_nonneg
  intro x
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one

lemma boost_step (hn : 1 < n) (hk : 1 < k) (G : GradientInputs n k)
    {p : ℝ} (hp : 1 ≤ p) (hr : (p-1) * ((n : ℝ)-k) < n * ((k : ℝ)-1))
    (ih : GradBound n k 0 p) : GradBound n k 0 (p * boost n) := by
  intro U V hU hV
  obtain ⟨W,D,hW,hD,hs⟩ := G.sobolev hn hk p hp hr U V hU hV
  obtain ⟨C,hC,hc⟩ := ih U W hU hW
  have hnr : (1 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 ≤ boost n := div_nonneg (Nat.cast_nonneg _) (by linarith)
  refine ⟨D * C ^ boost n, mul_nonneg hD (Real.rpow_nonneg hC _), fun u hu => ?_⟩
  have hi := hc u hu
  simp only [Nat.cast_zero, zero_add] at hi ⊢
  have hsize := size_nonneg U u
  refine (hs u hu).trans ?_
  have hh := Real.rpow_le_rpow (grad_nonneg _ _ _) hi hb
  rw [Real.mul_rpow hC (Real.rpow_nonneg hsize p), ← Real.rpow_mul hsize] at hh
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh hD

lemma grad_base (hk : 1 ≤ k) (hkn : k ≤ n) (G : GradientInputs n k) (hr : GradRange n k 0 q) :
    GradBound n k 0 q := by
  obtain ⟨hq,hr⟩ := hr
  simp only [Nat.cast_zero, sub_zero] at hr
  by_cases hk1 : k = 1
  · subst k
    exact G.seed q hq (by simpa using hr)
  have hk2 : 1 < k := by omega
  have hn : 1 < n := hk2.trans_le hkn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hnk : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hd : 0 < (n : ℝ)-1 := by linarith
  have hb : 1 < boost n := (one_lt_div hd).mpr (by linarith)
  have hb0 : 0 < boost n := zero_lt_one.trans hb
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt q hb
  induction m generalizing q with
  | zero =>
    rw [pow_zero] at hm
    exact G.seed q hq (by nlinarith)
  | succ m ih =>
    by_cases hsmall : q < boost n
    · exact G.seed q hq ((lt_div_iff₀ hd).mp hsmall)
    let p := q / boost n
    have hp : 1 ≤ p := (one_le_div hb0).mpr (le_of_not_gt hsmall)
    have hpq : p * boost n = q := div_mul_cancel₀ _ hb0.ne'
    have hpq' : p ≤ q := by nlinarith
    have hp0 : 0 ≤ p := zero_le_one.trans hp
    have hpm : p < boost n ^ m := (div_lt_iff₀ hb0).mpr (by rwa [← pow_succ])
    have hpR := (mul_le_mul_of_nonneg_right hpq' (sub_nonneg.mpr hnk)).trans_lt hr
    have he : p * n = q * ((n : ℝ)-1) := by
      unfold boost at hpq
      rw [← mul_div_assoc] at hpq
      exact (div_eq_iff hd.ne').mp hpq
    have hr' : (p-1) * ((n : ℝ)-k) < n * ((k : ℝ)-1) := by
      have hmul := mul_lt_mul_of_pos_right hr hd
      have haux := congrArg (fun t : ℝ => t * ((n : ℝ)-k)) he
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n : ℝ) by positivity)
      linarith
    exact hpq ▸ boost_step hn hk2 G hp hr' (ih hp0 hpR hpm)

theorem theorem4_1 (hk : 1 ≤ k) (hkn : k ≤ n) (G : GradientInputs n k)
    (hl : l < k) (hr : GradRange n k l q) : GradBound n k l q := by
  induction l generalizing q with
  | zero => exact grad_base hk hkn G hr
  | succ j ih =>
    intro U V hU hV
    obtain ⟨W,D,hW,hD,hs⟩ := G.cutoff j hl q hr U V hU hV
    obtain ⟨C,hC,hc⟩ := ih (by omega) (grad_range_step hr) U W hU hW
    refine ⟨D*C, mul_nonneg hD hC, fun u hu => ?_⟩
    refine (hs u hu).trans ((mul_le_mul_of_nonneg_left (hc u hu) hD).trans_eq ?_)
    rw [mul_assoc, Nat.cast_succ, show (j : ℝ) + 1 + q = j + (q+1) by ring]

end TW2
