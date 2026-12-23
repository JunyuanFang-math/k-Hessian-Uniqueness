import Hessian.TW2Mass

/-! A scalar absorption inequality for the regularized difference test. -/

open Filter
noncomputable section
namespace TW2

variable {q δ N a b R r t X Y Z : ℝ}

/-- A common threshold above which a quadratic error is absorbed by the q-power. -/
private theorem gap_threshold (hq : 2 < q) (hδ : 0 < δ) (M : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r ≥ R, M*r^2 ≤ δ*r^q := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp ((tendsto_rpow_atTop (sub_pos.mpr hq)).eventually
    (eventually_ge_atTop (M/δ)))
  refine ⟨max S 1, le_max_right _ _, fun r hr => ?_⟩
  have hp : 0 < r := zero_lt_one.trans_le (le_trans (le_max_right S 1) hr)
  have h := (div_le_iff₀ hδ).mp (hS r (le_trans (le_max_left _ _) hr))
  have he : r^(q-2) * r^2 = r^q := by
    rw [← Real.rpow_two, ← Real.rpow_add hp, sub_add_cancel]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg r)).trans_eq (by rw [mul_comm _ δ, mul_assoc, he])

private theorem gap_small (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b) (he : a * δ = N)
    (ht : |t| ≤ b) (hX : 0 ≤ X) (hY : Y ≤ N*r^2) (hZ : Z^2 ≤ X*Y) :
    |Z| - (a / (1+(t/b)^2)) * X ≤ δ*r^2 := by
  have h₁ : |t/b| ≤ 1 := by
    rw [abs_div, abs_of_pos hb, div_le_one hb]
    exact ht
  have h₂ : (t/b)^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₃ : a/2 ≤ a/(1+(t/b)^2) :=
    div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
  have h₄ : |Z| ≤ a/2*X + δ*r^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    refine hZ.trans ((mul_le_mul_of_nonneg_left hY hX).trans ?_)
    rw [← he]
    linarith only [sq_nonneg (a*X), sq_nonneg (δ*r^2)]
  linarith only [h₄, mul_le_mul_of_nonneg_right h₃ hX]

private theorem gap_quadratic (hδ : 0 < δ) (hN : 0 < N)
    (ha : 0 < a) (hb : 0 < b) (he : a * δ = N) (hR : 1 ≤ R)
    (hth : ∀ r ≥ R, (N + N^2/δ)*r^2 ≤ δ*r^q)
    (hr : 0 ≤ r) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hX' : X ≤ N*r^2)
    (hY' : Y ≤ N*r^2) (hZ : Z^2 ≤ X*Y) :
    |Z| - (a / (1+(t/b)^2)) * X + N*|t| * r ≤
      δ*r^q + δ*t^2 + δ*r^2 + (N*R^2/b + N*R)*|t| := by
  have hR' := zero_lt_one.trans_le hR
  have hbasic : |Z| - (a / (1+(t/b)^2)) * X ≤ N*r^2 := by
    refine (sub_le_self _ (by positivity)).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, sq (N*r^2)]
    exact hZ.trans (mul_le_mul hX' hY' hY (by positivity))
  by_cases hlarge : R ≤ r
  · have hy : N * |t| * r ≤ δ*t^2 + N^2/δ*r^2 := by
      apply le_of_mul_le_mul_left _ hδ
      have hsq := sq_nonneg (δ*|t| - N*r)
      have hs : |t|^2 = t^2 := sq_abs t
      field_simp
      linarith only [hsq, sq_nonneg (N*r), sq_nonneg (δ*t),
        congrArg (fun z => δ^2 * z) hs]
    have hc : 0 ≤ δ*r^2 + (N*R^2/b + N*R)*|t| := by positivity
    linarith only [hbasic, hth r hlarge, hy, hc]
  have hsmall := (not_le.mp hlarge).le
  have hy : N * |t| * r ≤ N * R * |t| := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hN.le) (abs_nonneg _)
  have hp : 0 ≤ δ*r^q + δ*t^2 := by positivity
  by_cases ht : |t| ≤ b
  · have hz := gap_small hδ ha hb he ht hX hY' hZ
    have hc : 0 ≤ N*R^2/b * |t| := by positivity
    linarith only [hz,hy,hp,hc]
  have hc : N*r^2 ≤ N*R^2/b * |t| := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hsmall 2) hN.le).trans ?_
    exact (div_mul_cancel₀ (N*R^2) hb.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (not_le.mp ht).le (by positivity))
  linarith only [hbasic,hy,hc,hp,mul_nonneg hδ.le (sq_nonneg r)]

private theorem gap_remainder (hN : 1 ≤ N) (hb : 0 < b)
    (he : N * (b + 2*a*b) = δ) (hr : 0 ≤ r) (t : ℝ) :
    N * ((Real.sqrt (t^2+b^2) + 2*a*b)*r + 2*a*b) ≤
      N*|t| * r + δ*r + δ := by
  have hN' := zero_lt_one.trans_le hN
  have hs : Real.sqrt (t^2+b^2) ≤ |t| + b := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [sq_abs t,mul_nonneg (abs_nonneg t) hb.le]
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hr) hN'.le
  rw [← he]
  linarith only [h₁,mul_nonneg hN'.le hb.le]

private theorem gap_power (hq : 2 < q) (hδ : 0 < δ) (hr : 0 ≤ r) (t : ℝ) :
    δ*r^q + δ*t^2 + δ*r^2 + δ*r + δ ≤ 6*δ * (1+r^q+t^2) := by
  have hp : 0 ≤ r^q := Real.rpow_nonneg hr q
  have h₂ : r^2 ≤ 1 + r^q := by
    rcases le_total r 1 with h|h
    · exact (pow_le_one₀ hr h).trans (le_add_of_nonneg_right hp)
    rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow_of_exponent_le h hq.le).trans (le_add_of_nonneg_left zero_le_one)
  have h₁ : r ≤ 1 + r^2 := by nlinarith [sq_nonneg (r-1)]
  linarith only [hδ, mul_nonneg hδ.le hp, mul_nonneg hδ.le (sq_nonneg t),
    mul_le_mul_of_nonneg_left h₂ hδ.le,mul_le_mul_of_nonneg_left h₁ hδ.le]

/-- The parameters a and b depend only on q, N and the prescribed error. -/
theorem scalar_gap {q : ℝ} (hq : 2 < q) {N : ℝ} (hN : 1 ≤ N) (η : ℝ) (he : 0 < η) :
    ∃ a b C : ℝ, 0 < a ∧ 0 < b ∧ 2*a*b ≤ η ∧ 0 ≤ C ∧
      ∀ (r t X Y Z : ℝ), 0 ≤ r → 0 ≤ X → 0 ≤ Y → X ≤ N*r^2 → Y ≤ N*r^2 → Z^2 ≤ X*Y →
      |Z| - (a / (1+(t/b)^2)) * X + N*((Real.sqrt (t^2+b^2) + 2*a*b)*r + 2*a*b) ≤
        η * (1+r^q+t^2) + C * |t| := by
  let δ := η/6
  have hδ : 0 < δ := by unfold δ; positivity
  have hη : 6 * δ = η := by unfold δ; ring
  have hN' := zero_lt_one.trans_le hN
  let a := N/δ
  have ha : 0 < a := div_pos hN' hδ
  let b := δ / (N*(1+2*a))
  have hb : 0 < b := by unfold b; positivity
  have h₁ : a*δ = N := div_mul_cancel₀ _ hδ.ne'
  have h₂ : N * (b + 2*a*b) = δ := by
    rw [show N * (b + 2*a*b) = b * (N * (1+2*a)) by ring]
    exact div_mul_cancel₀ _ (by positivity)
  have hab : 2*a*b ≤ η := by
    have h := mul_le_mul_of_nonneg_right hN (show 0 ≤ b+2*a*b by positivity)
    linarith
  obtain ⟨R,hR,ht⟩ := gap_threshold hq hδ (N + N^2/δ)
  have hR' := zero_lt_one.trans_le hR
  refine ⟨a,b,N*R^2/b + N*R,ha,hb,hab,by positivity,?_⟩
  intro r t X Y Z hr hX hY hX' hY' hZ
  rw [← hη]
  linarith only [gap_quadratic (t := t) hδ hN' ha hb h₁ hR ht hr hX hY hX' hY' hZ,
    gap_remainder hN hb h₂ hr t, gap_power hq hδ hr t]

end TW2
