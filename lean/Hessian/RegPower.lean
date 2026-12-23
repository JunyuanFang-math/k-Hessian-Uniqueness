import Hessian.TW2Bridge
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The radial power away from its center. -/
open Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Hessian.Reg

variable {n : ℕ} {x y : TW2.Space n}

private theorem radial_deriv (β : ℝ) (hxy : x ≠ y) :
    HasFDerivAt (fun z => ‖z-y‖ ^ β)
      ((β * ‖x-y‖ ^ (β-2)) • innerSL ℝ (x-y)) x := by
  have hr : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq.rpow_const
    (p := β/2) (.inl (pow_ne_zero 2 hr.ne'))
  have hp (z : TW2.Space n) (a : ℝ) :
      (‖z-y‖ ^ 2) ^ a = ‖z-y‖ ^ (2 * a) := by
    rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two]
  simp only [id, hp, show 2 * (β/2) = β by ring, show 2 * (β/2-1) = β-2 by ring] at hd
  convert hd using 1
  ext v
  simp
  ring

theorem radial_power (β : ℝ) (hxy : x ≠ y) :
    ContDiffAt ℝ 2 (fun z => ‖z-y‖ ^ β) x ∧
    TW2.hess (fun z => ‖z-y‖ ^ β) x = (β * ‖x-y‖ ^ (β-2)) •
      (1 + (β-2) • Matrix.vecMulVec (‖x-y‖⁻¹ • (x-y)) (‖x-y‖⁻¹ • (x-y))) := by
  have hr : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  constructor
  · exact ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hxy)).rpow_const_of_ne
      hr.ne'
  let L : TW2.Space n →L[ℝ] TW2.Space n →L[ℝ] ℝ := innerSL ℝ
  let A := fun z : TW2.Space n => β * ‖z-y‖ ^ (β-2)
  have he : fderiv ℝ (fun z => ‖z-y‖ ^ β) =ᶠ[𝓝 x] A • (fun z => L (z-y)) := by
    filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hxy] with z hz
    exact (radial_deriv β hz).fderiv
  have hd := ((radial_deriv (β-2) hxy).const_mul β).smul
    (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y))
  ext i j
  unfold TW2.hess
  rw [Matrix.of_apply,he.fderiv_eq (𝕜 := ℝ)]
  rw [show fderiv ℝ (A • (fun z => L (z-y))) x = _ from hd.fderiv]
  have hL (v : TW2.Space n) (a : Fin n) : L v (TW2.basisVec a) = v a := by
    change ⟪v, EuclideanSpace.single a 1⟫ = _
    simp [EuclideanSpace.inner_single_right]
  have hb : (TW2.basisVec i) j = if i = j then 1 else 0 := by
    simp [TW2.basisVec, PiLp.single_apply, eq_comm]
  have hI (v : TW2.Space n) : ⟪v, TW2.basisVec i⟫ = v i := hL v i
  simp [hL, hb, hI, innerSL_apply_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply]
  rw [Real.rpow_sub hr (β-2) 2, Real.rpow_two]
  split <;> ring

end Hessian.Reg
