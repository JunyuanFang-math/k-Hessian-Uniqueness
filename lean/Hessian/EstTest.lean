import Hessian.EstPair
import Hessian.EstWeakDiv

/-! Cutoff testing for the divergence-free Newton tensor. The product
rule is applied to the test field, so two continuous derivatives of u
suffice. -/
open MeasureTheory Set Hessian.MatrixPart
noncomputable section
namespace TW2
variable {n k j : ℕ} {U W : Set (Space n)} {u φ d g : FieldFn n} {D : ℝ}

private lemma pair_cutoff (hkn : k ≤ n) (hj : j < k) (hU : IsOpen U)
    (hu : SmoothK k U u) (hc : ContDiff ℝ 2 φ)
    (A : Fin n → FieldFn n) (ha : ∀ i, ContDiffOn ℝ 1 (A i) U)
    {x : Space n} (hx : x ∈ U) (hd : ‖fderiv ℝ φ x‖ ≤ D) (hb : ∀ i, |A i x| ≤ g x) :
    φ x * pairD j u A x ≤ pairD j u (fun l y => φ y * A l y) x +
      ((n:ℝ)^3 * D) * (g x * F j u x) := by
  have hD := (norm_nonneg _).trans hd
  have hF := F_nonneg_smooth hu hx hj.le
  rw [← sub_le_iff_le_add']
  unfold pairD
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i : Fin n, ∑ _l : Fin n, (n * F j u x) * (D * g x) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro l _
      rw [dir_prod hU (hc.contDiffOn.of_le one_le_two) (ha l) hx]
      let T := tensor (hess u x) j i l
      have h : -(T * (dir (basisVec i) φ x * A l x)) ≤ (n * F j u x) * (D * g x) := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul (tensor_entry_le hkn hj (hu.2 x hx) i l)
          (mul_le_mul ((dir_bound φ x i).trans hd) (hb l) (abs_nonneg _) hD)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      refine le_trans (le_of_eq ?_) h
      unfold T
      ring
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem newton_test (hkn : k ≤ n) (hj : j < k) (hU : IsOpen U) (hW : Interior W U)
    (hu : SmoothK k U u) (hc : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ W)
    (hf : ∀ x, 0 ≤ φ x) (hd : ∀ x, ‖fderiv ℝ φ x‖ ≤ D)
    (A : Fin n → FieldFn n) (ha : ∀ i, ContDiffOn ℝ 1 (A i) U)
    (hdc : ContinuousOn d U) (hgc : ContinuousOn g U)
    (hl : ∀ x ∈ U, d x ≤ pairD j u A x) (hb : ∀ x ∈ U, ∀ i, |A i x| ≤ g x) :
    (∫ x in W, φ x * d x) ≤ ((n:ℝ)^3 * D) * ∫ x in W, g x * F j u x := by
  let B := fun i x => φ x * A i x
  have hB (i : Fin n) : ContDiffOn ℝ 1 (B i) U := (hc.contDiffOn.of_le one_le_two).mul (ha i)
  have hz : (∫ x in W, pairD j u B x) = 0 :=
    pair_zero hU hW hu.1 j B hB (fun _ => tsupport_mul_subset_left.trans hs)
  have hi : IntegrableOn (pairD j u B) W volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ =>
      hW.int ((tensor_cont hU hu.1 j i l).mul (dir_co hU (hB l) (basisVec i)))
  have hg : IntegrableOn (fun x => ((n:ℝ)^3 * D) * (g x * F j u x)) W volume :=
    (hW.int (hgc.mul (continuous_F hU hu.1 j))).const_mul _
  calc
    _ ≤ ∫ x in W, pairD j u B x + ((n:ℝ)^3 * D) * (g x * F j u x) := by
      refine setIntegral_mono_on (hW.int (hc.continuous.continuousOn.mul hdc))
        (hi.add hg) hW.isOpen.measurableSet (fun x hx => ?_)
      exact (mul_le_mul_of_nonneg_left (hl x (hW.sub hx)) (hf x)).trans
        (pair_cutoff hkn hj hU hu hc A ha (hW.sub hx) (hd x) (hb x (hW.sub hx)))
    _ = _ := by rw [integral_add hi hg, hz, zero_add, integral_const_mul]

end TW2
