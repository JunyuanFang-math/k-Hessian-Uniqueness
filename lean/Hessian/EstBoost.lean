import Hessian.EstLinearFlux
import Hessian.EstSobolev
import Hessian.EstLimit

/-! A localized Sobolev step with constants uniform in the regularization parameter. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TW2
variable {n k : ℕ} {U V W K : Set (Space n)} {u φ : FieldFn n} {p ε : ℝ}

lemma cutoff_regular (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hc : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ U) :
    ContDiff ℝ 1 (fun x => φ x * u x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact ((hc.of_le one_le_two).contDiffAt).mul (hu.contDiffAt (hU.mem_nhds hx))
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (show x ∈ (tsupport φ)ᶜ
      from fun h => hx (hs h))] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

lemma power_cutoff_dir (hk : 2 ≤ k) (hkn : k ≤ n) (hU : IsOpen U) (hu : SmoothK k U u)
    (he : 0 < ε) (hp : 0 ≤ p) (hr : p * ((n:ℝ) - k) < n * ((k:ℝ)-1)) (hW : Interior W U)
    (hc : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ W) (hf : ∀ x, 0 ≤ φ x)
    {D : ℝ} (hd : ∀ x, ‖fderiv ℝ φ x‖ ≤ D) (i : Fin n) :
    (∫ x, |dir (basisVec i) (fun y => φ y * gp ε (p+1) u y) x|) ≤
      (D + (p+1)*n * (n*D / (1-p*loss n k))) * ∫ x in W, gp ε (p+1) u x := by
  have hC := loss_strict hk hkn hr
  have hD (x) : |dir (basisVec i) φ x| ≤ D := (dir_bound φ x i).trans (hd x)
  let f := fun y => φ y * gp ε (p+1) u y
  have hf' : ContDiffOn ℝ 1 f U :=
    (hc.contDiffOn.of_le one_le_two).mul (gp_cd hU hu.1 he _)
  have ht : tsupport f ⊆ W := tsupport_mul_subset_left.trans hs
  have hI : IntegrableOn (fun y => φ y * (gp ε p u y * F 1 u y)) W volume :=
    hW.int (hc.continuous.continuousOn.mul ((gp_cd hU hu.1 he p).continuousOn.mul
      (continuous_F hU hu.1 1)))
  have hJ := hW.int (gp_cd hU hu.1 he (p+1)).continuousOn
  have hh := flux_weighted hk hkn hU hu he hp hW hc hs hf hd
  have hb : (∫ y in W, φ y * (gp ε p u y * F 1 u y)) ≤
      n*D / (1-p*loss n k) * ∫ y in W, gp ε (p+1) u y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hC,mul_comm]
    exact hh
  calc
    _ = ∫ x in W, |dir (basisVec i) f x| := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (f := dir (basisVec i) f)
        (fun h => hy (ht (dir_support _ _ h))), abs_zero]
    _ ≤ ∫ x in W, D * gp ε (p+1) u x + ((p+1)*n) * (φ x * (gp ε p u x * F 1 u x)) := by
      apply setIntegral_mono_on (hW.int (dir_co hU hf' (basisVec i)).abs)
        ((hJ.const_mul D).add (hI.const_mul _)) hW.isOpen.measurableSet
      intro x hx
      change |dir (basisVec i) (fun y => φ y * gp ε (p+1) u y) x| ≤ _
      rw [dir_prod hU (hc.contDiffOn.of_le one_le_two) (gp_cd hU hu.1 he _) (hW.sub hx)]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_pos (gp_pos he (p+1) u x), abs_of_nonneg (hf x)]
      refine add_le_add (mul_le_mul_of_nonneg_right (hD x) (gp_pos he _ _ _).le) ?_
      exact (mul_le_mul_of_nonneg_left (power_derivative hk hkn hU hu he hp (hW.sub hx) i)
        (hf x)).trans_eq (mul_left_comm _ _ _)
    _ ≤ _ := by
      rw [integral_add (hJ.const_mul D) (hI.const_mul _), integral_const_mul, integral_const_mul,
        add_mul D, mul_assoc ((p+1)*n)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity))

end TW2
