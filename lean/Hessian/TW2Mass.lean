import Hessian.TW2Approximation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Local mass in Theorem 3.1 from the cutoff estimate (3.10) -/
noncomputable section
open Set MeasureTheory
namespace TW2
variable {n : ℕ}

abbrev FieldFn (n : ℕ) := Space n → ℝ
def size (U : Set (Space n)) (u : FieldFn n) : ℝ := ∫ x in U, |u x|
def mass (j : ℕ) (V : Set (Space n)) (u : FieldFn n) : ℝ := ∫ x in V, F j u x

lemma size_nonneg (U : Set (Space n)) (u : FieldFn n) : 0 ≤ size U u :=
  integral_nonneg fun _ => abs_nonneg _

structure Input (k : ℕ) (U : Set (Space n)) (u : FieldFn n) : Prop where
  smooth : SmoothK k U u
  nonpos : ∀ x ∈ U, u x ≤ 0
  finite : IntegrableOn u U volume

/-- All constants precede the quantifier over u. -/
def MassBound (n j : ℕ) :=
  ∀ U V : Set (Space n), IsOpen U → Interior V U →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, Input j U u → mass j V u ≤ C * size U u ^ j

/-- A finite cover version of (3.10). Each summand may come from a different
Dirichlet replacement. The small additive error allows strict approximation. -/
def ReplacementStep (n j : ℕ) :=
  ∀ U V : Set (Space n), IsOpen U → Interior V U →
    ∃ (m : ℕ) (B W : Fin m → Set (Space n)) (D : ℝ), 0 ≤ D ∧
    (∀ i, IsOpen (B i) ∧ Interior (W i) (B i)) ∧
    ∀ u, Input (j+1) U u → ∀ ε : ℝ, 0 < ε → ∃ v : Fin m → FieldFn n,
      (∀ i, Input j (B i) (v i) ∧ size (B i) (v i) ≤ size U u) ∧
      mass (j+1) V u ≤ D * size U u * (∑ i, mass j (W i) (v i)) + ε

lemma mass_zero : MassBound n 0 := by
  intro U V _ _
  refine ⟨∫ _ in V, (1 : ℝ), integral_nonneg (fun _ => zero_le_one), fun u _ => ?_⟩
  simp only [mass, F, minors, pow_zero, mul_one, le_refl]

lemma mass_step {j : ℕ} (h : MassBound n j) (step : ReplacementStep n j) :
    MassBound n (j+1) := by
  intro U V hU hV
  obtain ⟨m,B,W,D,hD,hBW,hr⟩ := step U V hU hV
  choose C hc hh using fun i => h (B i) (W i) (hBW i).1 (hBW i).2
  refine ⟨D * ∑ i, C i, mul_nonneg hD (Finset.sum_nonneg fun i _ => hc i), ?_⟩
  intro u hu
  have hs := size_nonneg U u
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨v,hv,hm⟩ := hr u hu ε hε
  have he : (∑ i, mass j (W i) (v i)) ≤ (∑ i, C i) * size U u ^ j := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (hh i _ (hv i).1).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (size_nonneg _ _) (hv i).2 j) (hc i)
  exact hm.trans (add_le_add_left
    ((mul_le_mul_of_nonneg_left he (mul_nonneg hD hs)).trans_eq (by ring)) _)

theorem theorem3_1 {k : ℕ} (steps : ∀ j < k, ReplacementStep n j) : MassBound n k := by
  induction k with
  | zero => exact mass_zero
  | succ k ih => exact mass_step (ih fun j hj => steps j (Nat.lt_succ_of_lt hj)) (steps k (Nat.lt_succ_self k))

end TW2
