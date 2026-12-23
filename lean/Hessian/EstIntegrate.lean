import Hessian.EstForm
import Hessian.EstTest

/-! Integrating the comparison inequality with an interior cutoff. -/

open MeasureTheory Set Filter
noncomputable section
namespace TW2
variable {n k j : ℕ} {U V W : Set (Space n)} {u φ : FieldFn n}

theorem integrate_gap {D : ℝ} {d e g : FieldFn n} (hkn : k ≤ n) (hj : j < k)
    (hU : IsOpen U) (hV : Interior V U) (hW : Interior W U) (hu : SmoothK k U u)
    (hc : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ W)
    (hf : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hv : ∀ x ∈ V, φ x = 1)
    (hd : ∀ x, ‖fderiv ℝ φ x‖ ≤ D) (A : Fin n → FieldFn n)
    (ha : ∀ i, ContDiffOn ℝ 1 (A i) U)
    (hdc : ContinuousOn d U) (hec : ContinuousOn e U) (hgc : ContinuousOn g U)
    (hpos : ∀ x ∈ U, 0 ≤ d x ∧ 0 ≤ e x)
    (hl : ∀ x ∈ U, d x - e x ≤ pairD j u A x)
    (hb : ∀ x ∈ U, ∀ i, |A i x| ≤ g x)
    (herr : ∀ x ∈ U, (n:ℝ)^3 * D * (g x * F j u x) ≤ e x) :
    (∫ x in V, d x) ≤ 2 * ∫ x in W, e x := by
  have hvw : V ⊆ W := by
    intro x hx
    exact hs (subset_tsupport _ (show φ x ≠ 0 by rw [hv x hx]; exact one_ne_zero))
  have hi : IntegrableOn (fun x => φ x * d x) W volume :=
    hW.int (hc.continuous.continuousOn.mul hdc)
  have hsub : IntegrableOn (fun x => φ x * (d x - e x)) W volume :=
    hW.int (hc.continuous.continuousOn.mul (hdc.sub hec))
  have hg : IntegrableOn (fun x => g x * F j u x) W volume :=
    hW.int (hgc.mul (continuous_F hU hu.1 j))
  have ht : (∫ x in W, φ x * (d x - e x)) ≤ ∫ x in W, e x := by
    refine (newton_test hkn hj hU hW hu hc hs (fun x => (hf x).1) hd A ha
      (hdc.sub hec) hgc hl hb).trans ?_
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hg.const_mul _) (hW.int hec) hW.isOpen.measurableSet
      (fun x hx => herr x (hW.sub hx))
  calc
    _ = ∫ x in V, φ x * d x := by
      exact setIntegral_congr_fun hV.isOpen.measurableSet fun x hx => by rw [hv x hx, one_mul]
    _ ≤ ∫ x in W, φ x * d x := by
      refine setIntegral_mono_set hi ?_ (Eventually.of_forall fun _ hx => hvw hx)
      filter_upwards [ae_restrict_mem hW.isOpen.measurableSet] with x hx
      exact mul_nonneg (hf x).1 (hpos x (hW.sub hx)).1
    _ ≤ ∫ x in W, φ x * (d x - e x) + e x := by
      apply setIntegral_mono_on hi (hsub.add (hW.int hec)) hW.isOpen.measurableSet
      intro x hx
      simp only [Pi.add_apply, mul_sub]
      linarith only [mul_le_of_le_one_left (hpos x (hW.sub hx)).2 (hf x).2]
    _ ≤ _ := by
      rw [integral_add hsub (hW.int hec), two_mul]
      exact add_le_add_left ht _

end TW2
