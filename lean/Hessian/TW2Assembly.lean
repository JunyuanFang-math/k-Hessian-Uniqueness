import Hessian.TW2Extension
import Hessian.TW2Ellipsoids

/-! # The remaining analytic inputs and the dependency chain to Theorem 1.1 -/
noncomputable section
namespace TW2
variable {n k : ℕ} {Ω : Domain n}

/-- The input for the energy argument at order k−2 includes a gradient
power strictly greater than two. This is precisely the range needed in (5.10). -/
theorem exists_gradient_exponent (hk : 2 ≤ k) (hn : k ≤ n) :
    ∃ q : ℝ, 2 < q ∧ GradRange n k (k-2) q := by
  have _hkn : 0 ≤ (n : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hn)
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨ε,hε,hsmall⟩ := exists_pos_mul_lt hkp ((n : ℝ)-k)
  refine ⟨2+ε, by linarith, by linarith, ?_⟩
  rw [Nat.cast_sub hk, Nat.cast_ofNat]
  linarith

/-- No Dirichlet replacement is required at order 1. -/
theorem mass_from_replacements (R : ∀ i, 1 ≤ i → i < k → ReplacementStep n i) :
    MassBound n k := by
  induction k with
  | zero => exact mass_zero
  | succ j ih =>
    by_cases hj : j = 0
    · subst j; exact theorem3_1_linear n
    exact mass_step (ih fun i hi hil => R i hi (Nat.lt_succ_of_lt hil))
      (R j (Nat.one_le_iff_ne_zero.mpr hj) (Nat.lt_succ_self _))

/-- Unproved parts of Section 5 are isolated here. The estimates in earlier
sections are supplied as arguments, with their constants uniform in the input. -/
def ComparisonArgument (Ω : Domain n) (hk : 1 ≤ k) :=
  (∀ l ≤ k, MassBound n l) →
  (∀ l q, l < k → GradRange n k l q → GradBound n k l q) →
  EnergyBound n k (k-1) 1 →
  ∀ (u : Potential Ω k) (p : ℕ → Patch Ω k), Approaches p u → LocalEstimates hk p

theorem smooth_limit_from_estimates (hk : 1 ≤ k) (hn : k ≤ n)
    (R : ∀ i, 1 ≤ i → i < k → ReplacementStep n i) (G : GradientInputs n k)
    (H : EnergyInputs n k) (B : ComparisonArgument Ω hk) : SmoothLimit Ω hk := by
  have mass : ∀ l ≤ k, MassBound n l :=
    fun _ hl => mass_from_replacements fun i hi hil => R i hi (hil.trans_le hl)
  have grad : ∀ l q, l < k → GradRange n k l q → GradBound n k l q :=
    fun _ _ hl hq => theorem4_1 hk hn G hl hq
  intro u p hp
  exact theorem5_1_local hk hp (B mass grad (theorem4_3_needed hk hn G H) u p hp)

/-- A single conditional statement exhibiting the whole route to Theorem 1.1’s
measure extension. No field asserts existence of the limiting measure. -/
theorem main_reduction (hk : 1 ≤ k) (hn : k ≤ n)
    (p : Kernel n) (L : LinearFacts n) (crit : SmoothCriterion n k)
    (D : ∀ u : Potential Ω k, ∀ V, Interior V Ω → ∀ δ, Margin Ω V δ →
      RadialInput V δ p u.val)
    (R : ∀ i, 1 ≤ i → i < k → ReplacementStep n i) (G : GradientInputs n k)
    (H : EnergyInputs n k) (B : ComparisonArgument Ω hk) (M : MeasureToL1 Ω k) :
    Conclusion Ω k := by
  have dense : DenseSmooth Ω k := local_density crit fun u =>
    (lemma2_4_kernel hk L (p := p) (u := u.val) (fun _ => D u)).mp u.adm
  exact theorem1_1 hk dense (smooth_limit_from_estimates hk hn R G H B) M

end TW2
