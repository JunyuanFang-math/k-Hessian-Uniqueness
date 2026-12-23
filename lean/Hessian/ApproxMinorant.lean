import Hessian.Model

/-!
Continuous approximations of nonnegative lower semicontinuous functions from below.
The result allows the value ∞, as needed when subtracting a subharmonic function
from a local upper bound.
-/

open Filter Set Topology Metric
open scoped ENNReal NNReal

namespace Hessian.Approx

/-- Truncated infimal convolutions increase to the original function. -/
theorem minorants {n : ℕ} {g : Point n → ℝ≥0∞} (hg : LowerSemicontinuous g) :
    ∃ f : ℕ → Point n → ℝ,
      (∀ i, Continuous (f i) ∧ (∀ x, 0 ≤ f i x) ∧ (∀ x, ENNReal.ofReal (f i x) ≤ g x)) ∧
      (∀ x, Tendsto (fun i => ENNReal.ofReal (f i x)) atTop (𝓝 (g x))) ∧ Monotone f := by
  let w := fun (i : ℕ) (x y : Point n) =>
    (min (g y) (i : ℝ≥0∞)).toReal + (i : ℝ) * dist x y
  let f := fun (i : ℕ) (x : Point n) => ⨅ y, w i x y
  have h₀ (i : ℕ) (x y : Point n) : 0 ≤ w i x y :=
    add_nonneg ENNReal.toReal_nonneg (mul_nonneg (Nat.cast_nonneg _) dist_nonneg)
  have hb (i : ℕ) (x : Point n) : BddBelow (range (w i x)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact h₀ i x y
  have hfin (i : ℕ) (y : Point n) : min (g y) (i : ℝ≥0∞) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (min_le_right _ _)
  have hle (i : ℕ) (x : Point n) : ENNReal.ofReal (f i x) ≤ g x := by
    refine (ENNReal.ofReal_le_ofReal (ciInf_le (hb i x) x)).trans ?_
    simp only [w, dist_self, mul_zero, add_zero]
    exact ENNReal.ofReal_toReal_le.trans (min_le_left _ _)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, fun x => le_ciInf (h₀ i x), hle i⟩
    have hdist (x y : Point n) : f i x - f i y ≤ (i : ℝ) * dist x y := by
      rw [sub_le_iff_le_add', show f i y = ⨅ z, w i y z from rfl]
      apply le_ciInf_add
      intro z
      refine (ciInf_le (hb i x) z).trans ?_
      dsimp [w]
      linarith [mul_le_mul_of_nonneg_left (dist_triangle x y z) (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    apply LipschitzWith.continuous (K := (i : ℝ≥0))
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, NNReal.coe_natCast, abs_sub_le_iff]
    exact ⟨hdist x y, by rw [dist_comm]; exact hdist y x⟩
  · intro x
    refine tendsto_order.2 ⟨?_, fun a ha => Eventually.of_forall fun i => (hle i x).trans_lt ha⟩
    intro a ha
    obtain ⟨b, hab, hbg⟩ := exists_between ha
    have hbt : b ≠ ∞ := ne_top_of_lt hbg
    obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhds_iff.mp (hg x b hbg)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b.toReal),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b.toReal / δ))] with i hi hiδ
    refine hab.trans_le ?_
    rw [← ENNReal.ofReal_toReal hbt]
    apply ENNReal.ofReal_le_ofReal
    apply le_ciInf
    intro y
    by_cases hd : dist x y < δ
    · have hgy : b < g y := hnear (mem_ball.mpr (by rwa [dist_comm]))
      have hbi : b ≤ (i : ℝ≥0∞) := by
        simpa only [ENNReal.ofReal_toReal hbt, ENNReal.ofReal_natCast] using
          ENNReal.ofReal_le_ofReal hi
      exact (ENNReal.toReal_mono (hfin i y) (le_min hgy.le hbi)).trans
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) dist_nonneg))
    · exact ((div_le_iff₀ hδ).mp hiδ).trans
        ((mul_le_mul_of_nonneg_left (not_lt.mp hd) (Nat.cast_nonneg i)).trans
          (le_add_of_nonneg_left ENNReal.toReal_nonneg))
  · intro i j hij x
    apply ciInf_mono (hb i x)
    intro y
    exact add_le_add (ENNReal.toReal_mono (hfin j y)
      (min_le_min_left _ (Nat.cast_le.mpr hij)))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) dist_nonneg)

/-- Extend the nonnegative gap by zero outside the open set. -/
theorem lower_extension {n : ℕ} {Ω B : Set (Point n)} [DecidablePred (· ∈ B)]
    {u : FieldOn Ω} (hu : UpperSemicontinuous u) (hB : IsOpen B) (hBΩ : B ⊆ Ω) (C : ℝ) :
    LowerSemicontinuous fun x =>
      if hx : x ∈ B then ((↑C : EReal) - u ⟨x, hBΩ hx⟩).toENNReal else 0 := by
  intro x a ha
  by_cases hx : x ∈ B
  · simp only [dite_eq_left hx] at ha
    have hat : a ≠ ∞ := ne_top_of_lt ha
    have hiff (z : EReal) : a < ((↑C : EReal) - z).toENNReal ↔ z < ↑(C - a.toReal) := by
      cases z with
      | bot => simp only [EReal.coe_sub_bot, EReal.toENNReal_top, hat.lt_top, EReal.bot_lt_coe]
      | top => simp
      | coe z =>
        rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.lt_ofReal_iff_toReal_lt hat,
          EReal.coe_lt_coe_iff, lt_sub_comm]
    obtain ⟨V, hV, eq⟩ := isOpen_induced_iff.mp (hu.isOpen_preimage (↑(C - a.toReal)))
    have hVx : x ∈ V := by
      change (⟨x,hBΩ hx⟩ : Ω) ∈ Subtype.val ⁻¹' V
      rw [eq]
      exact (hiff _).mp ha
    filter_upwards [hB.mem_nhds hx, hV.mem_nhds hVx] with y hy hyV
    simp only [dite_eq_left hy]
    apply (hiff _).mpr
    change (⟨y,hBΩ hy⟩ : Ω) ∈ u ⁻¹' Iio (↑(C - a.toReal))
    rw [← eq]
    exact hyV
  · simp only [dite_eq_right hx] at ha
    exact (not_lt_of_ge (bot_le : 0 ≤ a) ha).elim

variable {n : ℕ} {Ω U : Set (Point n)} {u : FieldOn Ω}

/-- Nonnegative gap below a constant, extended by zero outside the open set. -/
noncomputable def gap (u : FieldOn Ω) (C : ℝ) {U : Set (Point n)} (hU : U ⊆ Ω)
    (x : Point n) : ℝ≥0∞ := by
  classical
  exact if hx : x ∈ U then ((↑C : EReal) - u ⟨x, hU hx⟩).toENNReal else 0

theorem gap_lsc (hu : UpperSemicontinuous u) (ho : IsOpen U) (hU : U ⊆ Ω) (C : ℝ) :
    LowerSemicontinuous (gap u C hU) := by
  classical
  exact lower_extension hu ho hU C

end Hessian.Approx
