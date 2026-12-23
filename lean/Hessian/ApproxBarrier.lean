import Hessian.ApproxComparison
import Hessian.ApproxGap
import Hessian.ApproxHeat

/-! Local heat comparison. The boundary error depends on the integral
of the minorant, so the same estimate can be used before local L¹ is known. -/

open MeasureTheory Filter Topology Set Metric Matrix ContinuousLinearMap
open scoped ENNReal Convolution
noncomputable section
namespace Hessian.Approx
variable {n k : ℕ} {B : Mat n}
local notation "X" => Point n
variable {Ω K U : Set (Point n)} {u : FieldOn Ω}

theorem compact_upper (hu : Phi k u) (hc : IsCompact K) (hi : K ⊆ Ω) :
    ∃ C : ℝ, ∀ y : Ω, y.val ∈ K → u y ≤ ↑C := by
  let L : Set Ω := Subtype.val ⁻¹' K
  have hl : IsCompact L := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rwa [show Subtype.val '' L = K from image_preimage_eq_of_subset (by rwa [Subtype.range_val])]
  by_cases h : L.Nonempty
  · obtain ⟨z, _, hz⟩ := (hu.upper.upperSemicontinuousOn L).exists_isMaxOn h hl
    refine ⟨(u z).toReal, fun y hy => (hz (show y ∈ L from hy)).trans ?_⟩
    by_cases hbot : u z = ⊥
    · simp [hbot]
    · exact (EReal.coe_toReal (hu.noTop z) hbot).symm.le
  · exact ⟨0, fun y hy => (h ⟨y,hy⟩).elim⟩

variable {C : ℝ} {f : Point n → ℝ}

theorem support_minorant (hU : U ⊆ Ω) (hn : ∀ x, 0 ≤ f x)
    (hle : ∀ x, ENNReal.ofReal (f x) ≤ gap u C hU x) : Function.support f ⊆ U := by
  intro y hy
  by_contra hh
  have hh' := hle y
  simp [gap, hh] at hh'
  exact hy (le_antisymm hh' (hn y))

theorem real_gap (hu : Phi k u) (hU : U ⊆ Ω) (x : Ω) (hx : x.val ∈ U)
    (hfin : u x ≠ ⊥) :
    gap u C hU x.val = ENNReal.ofReal (C - (u x).toReal) := by
  simp only [gap, dite_eq_left hx, Subtype.coe_eta]
  rw [← EReal.real_coe_toENNReal, EReal.coe_sub, EReal.coe_toReal (hu.noTop x) hfin]

theorem heat_swap (B : Mat n) (f : X → ℝ) {s : ℝ} (hs : 0 < s) (x : X) :
    heat B f s x = ∫ y, ker B s (x-y) * f y := by
  rw [heat_eq B f hs, convolution_eq_swap]
  simp only [lsmul_apply, smul_eq_mul]

theorem heat_le (hf : Continuous f) (hc : HasCompactSupport f)
    (hn : ∀ y, 0 ≤ f y) {s : ℝ} (hs : 0 < s) (x : X)
    (hh : ∀ y ∈ Function.support f, ker B s (x-y) ≤ C) :
    heat B f s x ≤ C * ∫ y, f y := by
  rw [heat_swap B f hs, ← integral_const_mul]
  apply integral_mono _ ((hf.integrable_of_hasCompactSupport hc).const_mul C)
  · intro y
    by_cases hy : f y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_right (hh y hy) (hn y)
  · exact (((ker_smooth B s).continuous.comp (continuous_const.sub continuous_id')).mul hf
      ).integrable_of_hasCompactSupport (hc.mul_left (f := fun y => ker B s (x-y)))

end Hessian.Approx
