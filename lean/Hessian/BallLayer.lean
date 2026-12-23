import Hessian.Liouville

/-! A distribution estimate for the zero-boundary problem in Lemma 4.3.
The summability of the dyadic tails uses only k ≥ 2. -/
open MeasureTheory Set
noncomputable section
namespace Hessian.Reg

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {k : ℕ} {f : X → ℝ} {M : ℝ}

/-- Increment between two successive truncations. -/
private theorem layer_step (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    {t : ℝ} (ht : 0 < t) :
    (∫ x, min (f x) (2*t) ∂μ) ≤
      (∫ x, min (f x) t ∂μ) + μ.real {x | t < f x} * t := by
  have h (r : ℝ) (hr : 0 < r) : Integrable (fun x => min (f x) r) μ := by
    refine (integrable_const r).mono' (hf.min measurable_const).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hp x) hr.le)]
    exact min_le_right _ _
  let S := {x | t < f x}
  have hs : MeasurableSet S := measurableSet_lt measurable_const hf
  have hi : Integrable (S.indicator fun _ => t) μ := (integrable_const t).indicator hs
  rw [← smul_eq_mul (μ.real S) t, ← integral_indicator_const t hs, ← integral_add (h t ht) hi]
  refine integral_mono (h _ (by positivity)) ((h t ht).add hi) ?_
  intro x
  change min (f x) (2*t) ≤ min (f x) t + S.indicator (fun _ => t) x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, min_eq_right (show t < f x from hx).le, ← two_mul]
    exact min_le_right _ _
  · rw [indicator_of_notMem hx, add_zero, min_eq_left (le_of_not_gt (show ¬ t < f x from hx))]
    exact min_le_left _ _

private theorem layer_sum (hk : 2 ≤ k) (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hM : 0 ≤ M) (hd : ∀ t : ℝ, 0 < t → t^k * μ.real {x | t < f x} ≤ M)
    {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ x, min (f x) (2^n*a) ∂μ) + 2*M / (2^n*a)^(k-1) ≤
      μ.real univ * a + 2*M / a^(k-1) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    apply add_le_add_left
    rw [← smul_eq_mul, ← integral_const]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall
      fun x => le_min (hp x) ha.le) (integrable_const a)
      (Filter.Eventually.of_forall fun x => min_le_right _ _)
  | succ n ih =>
    let t := 2^n*a
    have ht : 0 < t := by unfold t; positivity
    have h₁ : μ.real {x | t < f x} * t ≤ M / t^(k-1) := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k), mul_comm]
      exact hd t ht
    have h₂ : 2*M / (2*t)^(k-1) ≤ M / t^(k-1) := by
      rw [mul_pow]
      have he : (2 : ℝ) ≤ 2^(k-1) := le_self_pow₀ (by norm_num) (by omega)
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right he (pow_pos ht (k-1)).le)).trans_eq ?_
      rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    rw [pow_succ', mul_assoc]
    apply le_trans _ ih
    have h₃ := layer_step μ hf hp ht
    change (∫ x, min (f x) (2*t) ∂μ) + 2*M/(2*t)^(k-1) ≤
      (∫ x, min (f x) t ∂μ) + 2*M/t^(k-1)
    rw [mul_div_assoc 2 M (t^(k-1))]
    linarith

/-- The constant is independent of the bound on f and of the tail mass M. -/
theorem layer_bound (hk : 2 ≤ k) :
    ∃ C : ℝ, ∀ f : X → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
      (∃ B : ℝ, ∀ x, f x ≤ B) → ∀ M : ℝ, 0 ≤ M →
      (∀ t : ℝ, 0 < t → t^k * μ.real {x | t < f x} ≤ M) →
      (∫ x, f x ∂μ)^k ≤ C*M := by
  let d := 2 * (μ.real univ + 1)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨4*d^(k-1), ?_⟩
  rintro f hf hp ⟨B,hB⟩ M hM htail
  let A := ∫ x, f x ∂μ
  have hA : 0 ≤ A := integral_nonneg hp
  rcases hA.eq_or_lt with h|h
  · change A^k ≤ _
    rw [← h, zero_pow (by omega : k ≠ 0)]
    positivity
  let a := A/d
  have ha : 0 < a := div_pos h hd
  have hda : d*a = A := mul_div_cancel₀ A hd.ne'
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B/a) (by norm_num : (1:ℝ) < 2)
  have he : (fun x => min (f x) (2^n*a)) = f :=
    funext fun x => min_eq_left ((hB x).trans ((div_lt_iff₀ ha).mp hn).le)
  have hs := layer_sum μ hk hf hp hM htail ha n
  rw [he] at hs
  have h₁ : A ≤ μ.real univ * a + 2*M / a^(k-1) :=
    (le_add_of_nonneg_right (by positivity)).trans hs
  have h₂ : μ.real univ * a ≤ A/2 := by unfold d at hda; nlinarith
  have h₃ : A/2 * a^(k-1) ≤ 2*M :=
    (le_div_iff₀ (pow_pos ha _)).mp (by linarith)
  change A^k ≤ _
  calc
    A^k = (A/2 * a^(k-1)) * (2*d^(k-1)) := by
      calc
        A^k = A * A^(k-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
        _ = A * (d*a)^(k-1) := by rw [hda]
        _ = _ := by rw [mul_pow]; ring
    _ ≤ 2*M * (2*d^(k-1)) := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = 4*d^(k-1)*M := by ring

end Hessian.Reg
