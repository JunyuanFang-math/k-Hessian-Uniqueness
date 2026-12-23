import Hessian.EstUniform

/-! The quadratic correction as a continuous compactly supported test. -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Hessian.Locality
variable {n k : ℕ} {D : Set (Point n)} {a : FieldOn D}

def corr (χ : Point n → ℝ) (δ : ℝ) (a : FieldOn D) (x : D) :=
  (χ x.val)^2 * ((a x).toReal + δ * (a x).toReal ^ 2)

private lemma compact_cutoff {χ : Point n → ℝ} (hs : HasCompactSupport χ)
    (hi : tsupport χ ⊆ D) : IsCompact ((Subtype.val : D → Point n) ⁻¹' tsupport χ) := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact hi)]
  exact hs.isCompact

lemma corr_compact {χ : Point n → ℝ} (hs : HasCompactSupport χ)
    (hi : tsupport χ ⊆ D) (δ : ℝ) (a : FieldOn D) : HasCompactSupport (corr χ δ a) := by
  apply HasCompactSupport.intro (compact_cutoff hs hi)
  intro x hx
  simp [corr, image_eq_zero_of_notMem_tsupport (show x.val ∉ tsupport χ from hx)]

lemma corr_props (ha : Phi k a) (hc : Continuous a) (hf : ∀ x, a x ≠ ⊥)
    (hn : ∀ x, 0 ≤ a x) {χ : Point n → ℝ} (hχ : Continuous χ)
    (hs : HasCompactSupport χ) (hi : tsupport χ ⊆ D) {δ : ℝ} (hd : 0 < δ) :
    Continuous (corr χ δ a) ∧ HasCompactSupport (corr χ δ a) ∧ ∀ x, 0 ≤ corr χ δ a x := by
  have hr := finite_cont ha hc hf
  refine ⟨((hχ.comp continuous_subtype_val).pow 2).mul
    (hr.add (continuous_const.mul (hr.pow 2))), corr_compact hs hi δ a, ?_⟩
  exact fun x => mul_nonneg (sq_nonneg _) (add_nonneg (EReal.toReal_nonneg (hn x))
    (mul_nonneg hd.le (sq_nonneg _)))

theorem corr_limit {μ : Measure D} [IsFiniteMeasureOnCompacts μ]
    (ha : Phi k a) (hc : Continuous a) (hf : ∀ x, a x ≠ ⊥)
    {χ : Point n → ℝ} (hχ : Continuous χ) (hs : HasCompactSupport χ)
    (hi : tsupport χ ⊆ D) (δ : ℝ) {w : ℕ → Point n → ℝ}
    (hw : ∀ i, ContDiff ℝ 2 (w i))
    (he : ∀ i, ∀ x : D, x.val ∈ tsupport χ →
      (a x).toReal ≤ w i x.val ∧ w i x.val ≤ (a x).toReal + tol i) :
    Tendsto (fun i => ∫ x, corr χ δ (fun y : D => ↑(w i y.val)) x ∂μ)
      atTop (𝓝 (∫ x, corr χ δ a x ∂μ)) := by
  let r (x : D) := |(a x).toReal| + 1
  let B (x : D) := χ x.val ^ 2 * (r x + |δ| * r x ^ 2)
  have hr : Continuous r := (finite_cont ha hc hf).abs.add continuous_const
  have hB : Continuous B := ((hχ.comp continuous_subtype_val).pow 2).mul
    (hr.add (continuous_const.mul (hr.pow 2)))
  have hbs : HasCompactSupport B := by
    apply HasCompactSupport.intro (compact_cutoff hs hi)
    intro x hx
    simp [B, image_eq_zero_of_notMem_tsupport (show x.val ∉ tsupport χ from hx)]
  simp only [corr, EReal.toReal_coe]
  apply tendsto_integral_of_dominated_convergence B _ (hB.integrable_of_hasCompactSupport hbs)
  · intro i
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x.val ∈ tsupport χ
    · have ht : tol i ≤ 1 := (tol_anti.antitone (Nat.zero_le i)).trans
        (by norm_num [tol])
      obtain ⟨h₁,h₂⟩ := he i x hx
      have hle : |w i x.val| ≤ r x := by
        unfold r
        rw [abs_le]
        constructor <;> linarith [neg_le_abs (a x).toReal, le_abs_self (a x).toReal]
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine (abs_add_le _ _).trans (add_le_add hle ?_)
      rw [abs_mul,abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hle 2) (abs_nonneg _)
    · simp [B, image_eq_zero_of_notMem_tsupport hx]
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x.val ∈ tsupport χ
    · have ht : Tendsto (fun i => w i x.val) atTop (𝓝 (a x).toReal) := by
        have h := tol_zero.const_add (a x).toReal
        rw [add_zero] at h
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
          (fun i => (he i x hx).1) (fun i => (he i x hx).2)
      exact (ht.add ((ht.pow 2).const_mul δ)).const_mul _
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · intro i
    have hw' := (hw i).continuous.comp (continuous_subtype_val (p := fun x => x ∈ D))
    exact (((hχ.comp continuous_subtype_val).pow 2).mul
      (hw'.add (continuous_const.mul (hw'.pow 2)))).aestronglyMeasurable

end Hessian.Locality
