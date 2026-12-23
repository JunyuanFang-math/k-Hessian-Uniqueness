import Hessian.ApproxBarrier
import Hessian.ApproxDecay

/-! A uniform estimate for the heat averages of all continuous minorants
on an inner patch, including patches containing poles. -/

open MeasureTheory Filter Topology Set Metric Matrix ContinuousLinearMap
open scoped ENNReal Convolution
noncomputable section
namespace Hessian.Approx
variable {n k : ℕ} {B : Mat n}
local notation "X" => Point n
variable {Ω K U : Set (Point n)} {u : FieldOn Ω}

theorem minorant_bound (hΩ : IsOpen Ω) (hu : Phi k u) (hb : B.PosDef)
    (hp : ∀ A : Mat n, A.IsSymm → closedCone k A → 0 ≤ (B * A).trace)
    (hc : IsCompact K) (hi : K ⊆ Ω) {C : ℝ} (hub : ∀ y : Ω, y.val ∈ K → u y ≤ ↑C)
    {L : Set (Point n)} (hl : IsCompact L) (hlk : L ⊆ interior K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ → ∀ {U : Set (Point n)} (hU : U ⊆ Ω),
    U ⊆ L → ∀ f : Point n → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
    (∀ x, ENNReal.ofReal (f x) ≤ gap u C hU x) →
    ∀ x : Ω, x.val ∈ K → u x ≠ ⊥ →
    heat B f s x.val ≤ mass B * (C - (u x).toReal) + (∫ y, f y) * s^3 := by
  obtain ⟨d,hd,hsep⟩ := hl.exists_thickening_subset_open isOpen_interior hlk
  obtain ⟨δ,hδ,htail⟩ := ker_tail hb hd
  refine ⟨δ,hδ,?_⟩
  intro s hs hsδ U hU hul f hf hn hle x hx hxf
  have hsupp := support_minorant hU hn hle
  have hcf := HasCompactSupport.of_support_subset_isCompact hl (hsupp.trans hul)
  have hm := mass_pos hb
  let D := (∫ y, f y) * s^3
  have hD : 0 ≤ D := mul_nonneg (integral_nonneg hn) (pow_nonneg hs.le _)
  have h0 (y : Ω) (hy : y.val ∈ K) :
      u y ≤ ↑(C + D / mass B - heat B f 0 y.val / mass B) := by
    rw [heat_zero, mul_div_cancel_left₀ _ hm.ne']
    by_cases hyf : u y = ⊥
    · simp [hyf]
    have hye := EReal.coe_toReal (hu.noTop y) hyf
    have hcy := hub y hy
    rw [← hye, EReal.coe_le_coe_iff] at hcy ⊢
    have hfy : f y.val ≤ C - (u y).toReal := by
      by_cases hf0 : f y.val = 0
      · exact hf0.le.trans (sub_nonneg.mpr hcy)
      have h := hle y.val
      rwa [real_gap hu hU y (hsupp hf0) hyf,
        ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hcy)] at h
    linarith [div_nonneg hD hm.le]
  have hbd (t : ℝ) (ht : t ∈ Icc 0 s) (y : Ω) (hy : y.val ∈ K)
      (hyb : y.val ∉ interior K) :
      u y ≤ ↑(C + D / mass B - heat B f t y.val / mass B) := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]
      exact h0 y hy
    have ht' : heat B f t y.val ≤ D := by
      rw [show D = s^3 * (∫ y, f y) from mul_comm _ _]
      apply heat_le hf hcf hn h
      intro z hz
      apply le_trans _ (pow_le_pow_left₀ h.le ht.2 3)
      apply htail t h (ht.2.trans hsδ)
      by_contra! hz'
      rw [← dist_eq_norm] at hz'
      exact hyb (hsep (mem_thickening_iff.mpr ⟨z,hul (hsupp hz),hz'⟩))
    exact (hub y hy).trans (EReal.coe_le_coe_iff.mpr
      (by linarith [div_le_div_of_nonneg_right ht' hm.le]))
  have h := compare_heat hΩ hu hp hc hi hs (heat_continuous hb hf hcf).continuousOn
    (heat_pde hb hf hcf) hm h0 hbd x hx
  rw [← EReal.coe_toReal (hu.noTop x) hxf, EReal.coe_le_coe_iff] at h
  field_simp at h
  change heat B f s x.val ≤ mass B * (C - (u x).toReal) + D
  linarith

end Hessian.Approx
