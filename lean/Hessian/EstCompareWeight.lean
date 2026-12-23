import Hessian.EstCompare
import Hessian.EstGap
import Hessian.EstConvex

/-! Ordered comparison against a bounded admissible weight with a convex correction. -/
open MeasureTheory Set
noncomputable section

namespace TW2
variable {n k : ℕ}

/-- The same constant works for every ordered pair and every weight in the given range. -/
theorem weighted_comparison (hk : 1 ≤ k) (hkn : k ≤ n) {U W : Set (Space n)}
    (hU : IsOpen U) (hW : Interior W U) {χ : FieldFn n} (hc : ContDiff ℝ 2 χ)
    (hs : tsupport χ ⊆ W) {δ : ℝ} (hd : 0 < δ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v w z : FieldFn n, SmoothK k U v → SmoothK k U w →
      SmoothK k U z → ContDiff ℝ 2 z → (∀ x ∈ W, w x ≤ v x) →
      (∀ x ∈ W, 0 ≤ z x ∧ z x ≤ L) →
      (∫ x in W, weightedTest χ z δ x * F k w x) ≤
      (∫ x in W, weightedTest χ z δ x * F k v x) + C * ∫ x in W, mixGap (k-1) v w x := by
  obtain ⟨C,hC,hp⟩ := weighted_lower_pair hkn (show k-1 < k by omega) hU hW hc hd L
  refine ⟨C,hC, fun v w z hv hw hz hzc hle hb => ?_⟩
  have htc : ContDiff ℝ 2 (weightedTest χ z δ) :=
    (hc.pow 2).mul (hzc.add (contDiff_const.mul (hzc.pow 2)))
  have hts : tsupport (weightedTest χ z δ) ⊆ W := by
    have he : weightedTest χ z δ = χ * χ * (z + δ • (z*z)) := by
      funext x
      simp only [weightedTest, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sq]
    rw [he]
    exact tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans hs)
  exact smooth_ordered_comparison hk hkn hU hW htc hts hv hw hle hC
    (fun x hx => hp z hz x hx (hb x hx).1 (hb x hx).2)

end TW2
