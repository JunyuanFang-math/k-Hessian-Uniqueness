import Hessian.TW2Green
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-! The Sobolev inequality with exponent n / (n - 1), in integral form. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace TW2

variable {n : ℕ}

private theorem boost_conjugate (hn : 1 < n) :
    Real.HolderConjugate (Module.finrank ℝ (Space n)) (boost n) := by
  rw [show Module.finrank ℝ (Space n) = n by simp [Space]]
  exact Real.HolderConjugate.conjExponent (by exact_mod_cast hn)

theorem sobolev_one (hn : 1 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : FieldFn n, ContDiff ℝ 1 f → HasCompactSupport f →
      (∫ x, |f x| ^ boost n) ≤ C * (∫ x, ‖fderiv ℝ f x‖) ^ boost n := by
  have hp := boost_conjugate hn
  have hp0 : 0 ≤ boost n := hp.symm.nonneg
  let C := lintegralPowLePowLIntegralFDerivConst (volume : Measure (Space n)) (boost n)
  refine ⟨C, C.coe_nonneg, ?_⟩
  intro f hf hc
  have hd : Integrable (fderiv ℝ f) :=
    (hf.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv ℝ)
  have h := lintegral_pow_le_pow_lintegral_fderiv volume hf hc hp
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0 hd.hasFiniteIntegral.ne)) h
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← ENNReal.toReal_rpow] at ht
  have hcont : Continuous (fun x => |f x| ^ boost n) :=
    hf.continuous.abs.rpow_const (fun _ => Or.inr hp0)
  rw [integral_norm_eq_lintegral_eNorm hd.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) (boost n)) hcont.aestronglyMeasurable]
  simp only [← Real.norm_eq_abs, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0,
    ofReal_norm]
  exact ht

/-- Pointwise comparison with the sum of the absolute coordinate derivatives. -/
theorem norm_fderiv_le_sum_dir (f : FieldFn n) (x : Space n) :
    ‖fderiv ℝ f x‖ ≤ ∑ i : Fin n, |dir (basisVec i) f x| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  intro y
  have he : ∑ i : Fin n, y i • basisVec i = y := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basisVec]
      using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y
  calc
    _ = ‖∑ i : Fin n, y i • dir (basisVec i) f x‖ := by
      simp only [dir, ← map_smul, ← map_sum, he]
    _ ≤ ∑ i : Fin n, ‖y i • dir (basisVec i) f x‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, mul_comm, Real.norm_eq_abs (dir _ _ _)]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y i) (abs_nonneg _)

theorem sobolev_one_dir (hn : 1 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : FieldFn n, ContDiff ℝ 1 f → HasCompactSupport f →
      (∫ x, |f x| ^ boost n) ≤ C * (∑ i : Fin n, ∫ x, |dir (basisVec i) f x|) ^ boost n := by
  obtain ⟨C, hC, h⟩ := sobolev_one hn
  refine ⟨C, hC, ?_⟩
  intro f hf hc
  have hd := hf.continuous_fderiv one_ne_zero
  have hint : Integrable (fderiv ℝ f) := hd.integrable_of_hasCompactSupport (hc.fderiv ℝ)
  have hdir (i : Fin n) : Integrable (fun x => |dir (basisVec i) f x|) := by
    have hci : Continuous (dir (basisVec i) f) := hd.clm_apply continuous_const
    have hcs : HasCompactSupport (dir (basisVec i) f) :=
      hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (dir_support _ _)
    exact (hci.integrable_of_hasCompactSupport hcs).abs
  refine (h f hf hc).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (integral_nonneg fun _ => norm_nonneg _) ?_ (boost_conjugate hn).symm.nonneg) hC)
  rw [← integral_finsetSum Finset.univ (fun i _ => hdir i)]
  exact integral_mono hint.norm (integrable_finsetSum _ (fun i _ => hdir i))
    (norm_fderiv_le_sum_dir f)

end TW2
