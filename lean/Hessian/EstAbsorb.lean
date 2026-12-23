import Hessian.EstForm
import Hessian.EstScalar

/-! Absorption for the Newton pairings, including points where the density vanishes. -/

noncomputable section
namespace TW2

theorem absorb_gap {q : ℝ} (hq : 2 < q) {N : ℝ} (hN : 1 ≤ N) (η : ℝ) (he : 0 < η) :
    ∃ a b C : ℝ, 0 < a ∧ 0 < b ∧ 2*a*b*N ≤ η ∧ 0 ≤ C ∧
    ∀ (r t X Y Z H : ℝ), 0 ≤ r → 0 ≤ H → 0 ≤ X → 0 ≤ Y →
      X ≤ N*r^2*H → Y ≤ N*r^2*H → Z^2 ≤ X*Y →
      |Z| - (a / (1+(t/b)^2)) * X + N*((Real.sqrt (t^2+b^2) + 2*a*b)*r)*H ≤
        (η * (1+r^q+t^2) + C * |t|)*H := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  obtain ⟨a,b,C,ha,hb,hab,hC,h⟩ := scalar_gap hq hN (η/N) (div_pos he hn)
  refine ⟨a,b,C,ha,hb,(le_div_iff₀ hn).mp hab,hC,?_⟩
  intro r t X Y Z H hr hH hX hY hx hy hz
  rcases hH.eq_or_lt with hzero|hp
  · subst H
    simp only [mul_zero] at hx hy
    have hx' := le_antisymm hx hX
    have hz' : Z = 0 := by rw [hx',zero_mul] at hz; nlinarith
    simp [hx',hz']
  have hz' : (Z/H)^2 ≤ X/H * (Y/H) := by
    rw [div_pow, div_mul_div_comm, sq H]
    exact div_le_div_of_nonneg_right hz (mul_nonneg hH hH)
  have h' := h r t (X/H) (Y/H) (Z/H) hr (div_nonneg hX hH) (div_nonneg hY hH)
    ((div_le_iff₀ hp).mpr hx) ((div_le_iff₀ hp).mpr hy) hz'
  have hδ : η/N ≤ η := div_le_self he.le hN
  have hle := mul_le_mul_of_nonneg_right hδ
    (show 0 ≤ 1+r^q+t^2 by positivity)
  rw [abs_div, abs_of_pos hp] at h'
  have hm := mul_le_mul_of_nonneg_right h' hH
  rw [add_mul, sub_mul, div_mul_cancel₀ _ hp.ne', mul_assoc _ (X/H),
    div_mul_cancel₀ _ hp.ne'] at hm
  linarith only [hm, mul_le_mul_of_nonneg_right hle hH,
    show 0 ≤ N * (2*a*b) * H by positivity]

variable {n k j : ℕ} {U : Set (Space n)} {u v : FieldFn n}

theorem pairing_bounds (hkn : k ≤ n) (hj : j < k) (hU : IsOpen U)
    (hu : SmoothK k U u) (hv : SmoothK k U v) {x} (hx : x ∈ U)
    {N : ℝ} (hN : (n:ℝ)^3 ≤ N) :
    let r := speed u v x
    let H := F j (u+v) x
    let X := pairing j (hess (u+v) x) (u-v) (u-v) x
    let Y := pairing j (hess (u+v) x) (u+v) (u+v) x
    let Z := pairing j (hess (u+v) x) (u-v) (u+v) x
    0 ≤ r ∧ 0 ≤ H ∧ 0 ≤ X ∧ 0 ≤ Y ∧ X ≤ N*r^2*H ∧ Y ≤ N*r^2*H ∧ Z^2 ≤ X*Y := by
  have ha := hu.add hv hU hkn
  have hc := ha.2 x hx
  have hr := speed_nonneg u v x
  have hf := F_nonneg_smooth ha hx hj.le
  have hle := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hN (sq_nonneg (speed u v x))) hf
  exact ⟨hr,hf,pairing_nonneg hkn hj hc _ _, pairing_nonneg hkn hj hc _ _,
    (pairing_bound hkn hj hc hr (le_add_of_nonneg_left (norm_nonneg _))).trans hle,
    (pairing_bound hkn hj hc hr (le_add_of_nonneg_right (norm_nonneg _))).trans hle,
    pairing_cs hkn hj hc _ _ _⟩

end TW2
