import Hessian.LipCost

/-! A scalar quadratic upper bound for the cut-off cost. After normalization
the radial concavity can be used by completing a square. Only the reciprocal
power of the cut-off contributes a dimensional second-order error. -/
noncomputable section
namespace Hessian.Reg.Perron.Major

private theorem reciprocal (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, δ ≤ 1/2 →
      1 ≤ (1 + b * δ + C * δ^2) * (1 - δ)^b := by
  induction b with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ b ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨2*(C+b+1),by positivity,fun δ hδ => ?_⟩
    rw [pow_succ' (1-δ) b,← mul_assoc,Nat.cast_succ]
    apply (h δ hδ).trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
    have hp : 0 ≤ (C+b+1)*δ^2*(1-2*δ) :=
      mul_nonneg (by positivity) (by linarith)
    linarith only [hp]

/-- D is the constant term, W is linear in the displacement, and δ-a
is the nonnegative quadratic part of the relative change of cut-off. -/
private theorem weighted (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D W s a δ : ℝ,
      0 ≤ D → D ≤ 1 → 0 ≤ D + W → |W| ≤ 3*s →
      s ≤ 1 → δ - a ≤ s^2 → |δ| ≤ 3*s → δ ≤ 1/2 →
      (D + W) / (1 - δ)^b ≤ D + W + b*D*a + C*s^2 := by
  obtain ⟨C,hC,h⟩ := reciprocal b
  refine ⟨10*b+36*C,by positivity,fun D W s a δ hd hd' hp hw hs hq hδ hδ' => ?_⟩
  have hpos : 0 < 1 - δ := by linarith
  have hsmall : D + W ≤ 4 := by linarith [le_trans (le_abs_self W) hw]
  have hcross : W * δ ≤ (3*s)*(3*s) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hw hδ (abs_nonneg _) ((abs_nonneg _).trans hw)
  have hsq : δ^2 ≤ (3*s)^2 := sq_le_sq' (abs_le.mp hδ).1 (abs_le.mp hδ).2
  have hq' : D * (δ - a) ≤ s^2 :=
    (mul_le_mul_of_nonneg_left hq hd).trans (mul_le_of_le_one_left (sq_nonneg _) hd')
  have h1 : (D + W) / (1 - δ)^b ≤ (D+W) * (1 + b * δ + C * δ^2) := by
    rw [div_le_iff₀ (pow_pos hpos _),mul_assoc]
    exact le_mul_of_one_le_right hp (h _ hδ')
  apply h1.trans
  have h2 := mul_le_mul_of_nonneg_left hcross (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  have h3 := mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul hsmall hsq (sq_nonneg δ) (by norm_num)) hC
  linarith only [h2,h3,h4]

/-- Completing the square produces an affine majorant of the numerator. -/
private theorem tangent {J τ η δ a : ℝ} (hJ : 0 < J) (hδ : δ ≤ 1/2) (ha : a ≤ δ)
    (ht : 0 ≤ τ - η) (hb : J * (τ - η) ≤ (1 - δ) / 2) :
    max ((τ-η)/2) ((τ-η) - J*(τ-η)^2/(1-δ)) ≤
      (τ - J*τ^2) + (-(1-2*J*τ)*η - J*τ^2*a) := by
  have hp : 0 < 1-δ := by linarith
  have hu : J*(τ-η)^2/(1-δ) ≤ (τ-η)/2 := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hb ht]
  rw [max_eq_right (by linarith)]
  have he : (τ - J*τ^2) + (-(1-2*J*τ)*η - J*τ^2*a) -
      ((τ-η) - J*(τ-η)^2/(1-δ)) = J * ((η-τ*δ)^2/(1-δ) + τ^2*(δ-a)) := by
    field_simp
    ring
  rw [← sub_nonneg,he]
  exact mul_nonneg hJ.le (add_nonneg (div_nonneg (sq_nonneg _) hp.le)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ha)))

theorem estimate (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J τ η s a δ : ℝ,
      0 < J → 0 ≤ τ → τ ≤ 1 → J*τ ≤ 1/2 →
      0 ≤ s → s ≤ 1 → |η| ≤ s → |a| ≤ 2*s →
      a ≤ δ → δ-a ≤ s^2 → δ ≤ 1/2 →
      0 ≤ τ-η → J*(τ-η) ≤ (1-δ)/2 →
      max ((τ-η)/2) ((τ-η) - J*(τ-η)^2/(1-δ)) / (1-δ)^b ≤
        (τ-J*τ^2) + (-(1-2*J*τ)*η - J*τ^2*a + b*(τ-J*τ^2)*a) + C*s^2 := by
  obtain ⟨C,hC,h⟩ := weighted b
  refine ⟨C,hC,fun J τ η s a δ hJ ht ht' hj hs hs' he ha hq hq' hδ hη hb => ?_⟩
  have hδ' : |δ| ≤ 3*s := by
    rw [abs_le]
    obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
    constructor <;> nlinarith
  have hW : |-(1-2*J*τ)*η - J*τ^2*a| ≤ 3*s := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1-2*J*τ),
      abs_mul (J*τ^2), abs_of_nonneg (by positivity : 0 ≤ J*τ^2)]
    have hmul : J * τ^2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hj ht]
    exact (add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith : 1-2*J*τ ≤ 1))
      (mul_le_of_le_one_left (abs_nonneg _) hmul)).trans (by linarith)
  have htan := tangent hJ hδ hq hη hb
  have hD : 0 ≤ τ - J*τ^2 := by nlinarith [mul_le_mul_of_nonneg_right hj ht]
  have hD' : τ - J*τ^2 ≤ 1 := (sub_le_self _ (by positivity)).trans ht'
  have hsum := ((by linarith : 0 ≤ (τ-η)/2).trans (le_max_left _ _)).trans htan
  have hbound := h _ _ _ _ _ hD hD' hsum hW hs' hq' hδ' hδ
  rw [← add_assoc (τ - J*τ^2)]
  exact (div_le_div_of_nonneg_right htan (pow_nonneg (by linarith) _)).trans hbound

end Hessian.Reg.Perron.Major
