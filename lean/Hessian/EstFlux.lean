import Hessian.EstPower

/-! A cutoff test for a divergence inequality. Each coefficient of the
flux is bounded by the same function, uniformly in the choice of cutoff. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W K : Set (Space n)} {u φ : FieldFn n} {p ε : ℝ}

lemma dir_co (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (v : Space n) :
    ContinuousOn (dir v u) U :=
  (hu.fderiv_of_isOpen (m := 0) hU (by simp)).continuousOn.clm_apply continuousOn_const

lemma dir_prod (hU : IsOpen U) {f g : FieldFn n} (hf : ContDiffOn ℝ 1 f U)
    (hg : ContDiffOn ℝ 1 g U) {x : Space n} (hx : x ∈ U) (i : Fin n) :
    dir (basisVec i) (fun y => f y * g y) x =
    dir (basisVec i) f x * g x + f x * dir (basisVec i) g x := by
  have hd {a : FieldFn n} (ha : ContDiffOn ℝ 1 a U) :=
    (ha.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  simp only [dir, fderiv_fun_mul (hd hf) (hd hg), add_apply, smul_apply, smul_eq_mul]
  ring

lemma cutoff_ibp (hU : IsOpen U) (hW : Interior W U) (hc : ContDiff ℝ 2 φ)
    (hs : tsupport φ ⊆ W) (hu : ContDiffOn ℝ 1 u U) (i : Fin n) :
    (∫ x in W, φ x * dir (basisVec i) u x) =
      ∫ x in W, -(dir (basisVec i) φ x * u x) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),zero_mul]),
    ibp hU hW.compact hW.inside (hc.of_le (by norm_num)) (hs.trans subset_closure) hu,
    integral_neg]
  congr 1
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport
    (f := dir (basisVec i) φ) (fun h => hx (hs (dir_support _ _ h))),zero_mul]

theorem flux_test (hU : IsOpen U) (hW : Interior W U) (hc : ContDiff ℝ 2 φ)
    (hs : tsupport φ ⊆ W) (hp : ∀ x, 0 ≤ φ x) {D : ℝ} (hd : ∀ x, ‖fderiv ℝ φ x‖ ≤ D)
    (A : Fin n → FieldFn n) (ha : ∀ i, ContDiffOn ℝ 1 (A i) U)
    {d g : FieldFn n} (hdc : ContinuousOn d U) (hgc : ContinuousOn g U)
    (hl : ∀ x ∈ U, d x ≤ ∑ i, dir (basisVec i) (A i) x)
    (hu : ∀ x ∈ U, ∀ i, |A i x| ≤ g x) :
    (∫ x in W, φ x * d x) ≤ n * D * ∫ x in W, g x := by
  have hia (i : Fin n) : IntegrableOn (fun x => φ x * dir (basisVec i) (A i) x) W volume := hW.int (hc.continuous.continuousOn.mul (dir_co hU (ha i) (basisVec i)))
  calc
    _ ≤ ∫ x in W, ∑ i, φ x * dir (basisVec i) (A i) x := by
      apply setIntegral_mono_on (hW.int (hc.continuous.continuousOn.mul hdc))
        (integrable_finsetSum _ (fun i _ => hia i)) hW.isOpen.measurableSet
      intro x hx
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hl x (hW.sub hx)) (hp x)
    _ ≤ ∑ _i : Fin n, D * ∫ x in W, g x := by
      rw [integral_finsetSum _ (fun i _ => hia i)]
      apply Finset.sum_le_sum
      intro i _
      rw [cutoff_ibp hU hW hc hs (ha i) i, ← integral_const_mul]
      apply setIntegral_mono_on (hW.int (((dir_co hU
        (hc.contDiffOn.of_le (by norm_num)) (basisVec i)).mul (ha i).continuousOn).neg))
        ((hW.int hgc).const_mul _) hW.isOpen.measurableSet
      intro x hx
      simp only [Pi.neg_apply, Pi.mul_apply]
      apply le_trans (neg_le_abs _)
      rw [abs_mul]
      exact mul_le_mul ((dir_bound _ _ _).trans (hd x)) (hu _ (hW.sub hx) i)
        (abs_nonneg _) ((norm_nonneg _).trans (hd x))
    _ = _ := by simp [mul_assoc]

end TW2
