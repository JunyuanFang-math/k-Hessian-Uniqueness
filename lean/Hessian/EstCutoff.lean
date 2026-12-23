import Hessian.TW2Green

/-! Smooth cutoffs between relatively compact interior domains. -/
open Set MeasureTheory
noncomputable section
namespace TW2

theorem cutoff_exists {n : ℕ} {U V : Set (Space n)} (hU : IsOpen U) (hV : Interior V U) :
    ∃ (W : Set (Space n)) (φ : FieldFn n) (D : ℝ),
      Interior W U ∧ ContDiff ℝ 2 φ ∧ tsupport φ ⊆ W ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x ∈ V, φ x = 1) ∧ 0 ≤ D ∧
      ∀ x, ‖fderiv ℝ φ x‖ ≤ D := by
  obtain ⟨S,hS,hVS⟩ := inside_window hU hV.compact hV.inside
  obtain ⟨W,hW,hSW⟩ := inside_window hU hS.compact hS.inside
  obtain ⟨φ,hφ,hpos,hs,he⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 2) hS.isOpen isClosed_closure hVS
  have ht : tsupport φ ⊆ closure S := closure_mono hs.subset
  have hc : HasCompactSupport (fderiv ℝ φ) :=
    hS.compact.of_isClosed_subset (isClosed_tsupport _) ((tsupport_fderiv_subset ℝ).trans ht)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous (hφ.continuous_fderiv (by norm_num))
  exact ⟨W, φ, |B|, hW, hφ, ht.trans hSW, fun x => hpos (mem_range_self x),
    fun x hx => (he x).mp (subset_closure hx), abs_nonneg _,
    fun x => (hB x).trans (le_abs_self _)⟩

end TW2
