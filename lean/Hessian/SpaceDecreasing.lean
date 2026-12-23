import Hessian.RegRadial
import Hessian.ApproxSmoothPhi

/-! Decreasing smooth approximation on the entire space for locally bounded
above fields. The local upper bound varies with the translated support of
the kernel. Thus no global sign condition is used. -/
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped Convolution ContDiff
noncomputable section
namespace Hessian.Reg
open TW2Bridge Approx
variable {n k : ℕ} {r t c : ℝ}
local notation "Y" => TW2.Space n
local notation "X" => Point n
local notation "D" => (univ : Set (Point n))

/-- On a neighborhood of a point, the convolution is a constant minus
the convolution of a nonnegative gap with the same kernel. -/
private theorem signed_convolution {u : FieldOn D} {f ψ : X → ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Phi k u)
    (hf : ∀ᵐ x ∂volume, u ⟨x,mem_univ _⟩ = (f x : EReal))
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hp : ∀ y, 0 ≤ ψ y) :
    ContDiff ℝ ∞ (ψ ⋆[lsmul ℝ ℝ,volume] f) ∧
      ∀ x, closedCone k (hessian (ψ ⋆[lsmul ℝ ℝ,volume] f) x) := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0 : X)).mp hc.isCompact.isBounded
  obtain ⟨hfin,hint⟩ := local_integrability hk isOpen_univ hu
  rw [contDiff_iff_contDiffAt, ← forall_and]
  intro x
  let U := ball x (R + 1)
  have ho : IsOpen U := isOpen_ball
  have hl : IsCompact (closure U) :=
    (isCompact_closedBall x (R + 1)).closure_of_subset ball_subset_closedBall
  obtain ⟨K,hK,hUK,hKu⟩ := exists_compact_between hl isOpen_univ (subset_univ _)
  obtain ⟨C,hC⟩ := compact_upper hu hK hKu
  have hU := subset_univ U
  have hsupport (z : X) (hz : z ∈ ball x 1) (y : X) (hy : ψ (z-y) ≠ 0) : y ∈ U := by
    have h := hR (subset_tsupport ψ hy)
    rw [mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at h
    exact mem_ball.mpr ((dist_triangle y z x).trans_lt (add_lt_add h (mem_ball.mp hz)))
  let g := fun y => (gap u C hU y).toReal
  have hg : Integrable g :=
    (gap_integrable isOpen_univ hu hfin hint ho hl (subset_univ _) hU C).1
  have he : (ψ ⋆[lsmul ℝ ℝ,volume] f) =ᶠ[𝓝 x]
      (fun z => (∫ y, ψ y * C) - (ψ ⋆[lsmul ℝ ℝ,volume] g) z) := by
    filter_upwards [ball_mem_nhds x zero_lt_one] with z hz
    have hprod : Integrable (fun y => ψ y * g (z-y)) :=
      hc.convolutionExists_left (lsmul ℝ ℝ) hs.continuous hg.locallyIntegrable z
    have hψ : Integrable (fun y => ψ y * C) :=
      (hs.continuous.integrable_of_hasCompactSupport hc).mul_const C
    rw [convolution_def, convolution_def]
    change (∫ y, ψ y * f (z-y)) = (∫ y, ψ y * C) - ∫ y, ψ y * g (z-y)
    rw [← integral_sub hψ hprod]
    apply integral_congr_ae
    filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume z).ae hf]
      with y hy
    change ψ y * f (z-y) = ψ y * C - ψ y * g (z-y)
    by_cases h : ψ y = 0
    · simp [h]
    let w : D := ⟨z-y, mem_univ _⟩
    have hw : u w = ↑(f (z-y)) := hy
    have hwu := hsupport z hz (z-y) (by rwa [sub_sub_cancel])
    have hle := hC w (interior_subset (hUK (subset_closure hwu)))
    rw [hw,EReal.coe_le_coe_iff] at hle
    have hbot : u w ≠ ⊥ := by rw [hw]; exact EReal.coe_ne_bot _
    change ψ y * f (z-y) = ψ y * C - ψ y * (gap u C hU w.val).toReal
    rw [real_gap hu hU w hwu hbot, hw, EReal.toReal_coe,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
    ring
  constructor
  · have hsm : ContDiff ℝ ∞ (ψ ⋆[lsmul ℝ ℝ,volume] g) :=
      hc.contDiff_convolution_left _ hs hg.locallyIntegrable
    exact (contDiff_const.sub hsm).contDiffAt.congr_of_eventuallyEq he
  · rw [hessian_const_sub he]
    exact gap_cone hk hkn isOpen_univ hu hfin hint U hU ho hl (subset_univ _)
      hK hUK hKu hC ψ (hs.of_le (by simp)) hc hp x (hsupport x (mem_ball_self zero_lt_one))

private def signedKernel (r t c : ℝ) (y : X) :=
  c * (t ^ n)⁻¹ * TW2.transition.q r ((-t⁻¹) • (coord n).symm y)

private theorem signedKernel_smooth : ContDiff ℝ ∞ (signedKernel r t c : X → ℝ) := by
  have hd : ContDiff ℝ ∞ (deriv TW2.transition.ψ) :=
    (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2
  exact contDiff_const.mul (contDiff_const.mul (hd.comp
    (contDiff_const.sub (ContDiff.norm_sq ℝ ((coord n).symm.contDiff.const_smul (-t⁻¹))))))

private theorem signedKernel_compact (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t) :
    HasCompactSupport (signedKernel r t c : X → ℝ) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Y) t).image (coord n).continuous)
  intro y hy
  refine ⟨(coord n).symm y, ?_, (coord n).apply_symm_apply y⟩
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  have hq : r ≤ ‖(-t⁻¹) • (coord n).symm y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos ht]
    exact hr1.trans ((le_inv_mul_iff₀ ht).mpr (by simpa using h.le))
  exact hy (by rw [signedKernel, (TW2.transition.outside hr _ hq).2, mul_zero])

private theorem signedKernel_convolution (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t)
    (c : ℝ) (f : Y → ℝ) :
    ((signedKernel r t c ⋆[lsmul ℝ ℝ,volume] (f ∘ (coord n).symm)) ∘ coord n) =
      (fun x => c * TW2.meanAt r f x t) := by
  funext x
  let g := fun z : Y => TW2.transition.q r z * f (x + t • z)
  have hmean : TW2.meanAt r f x t = ∫ z, g z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    exact mul_eq_zero_of_left (TW2.transition.outside hr _ (hr1.trans hz.le)).2 _
  calc
    _ = ∫ z : Y, signedKernel r t c (coord n z) * f (x-z) := by
      rw [Function.comp_apply, convolution_def, ← (coord_volume n).integral_comp
        (coord n).toHomeomorph.measurableEmbedding]
      simp only [lsmul_apply, smul_eq_mul, Function.comp_apply, map_sub,
        ContinuousLinearEquiv.symm_apply_apply]
    _ = c * (t ^ n)⁻¹ * ∫ z, g ((-t⁻¹) • z) := by
      rw [← integral_const_mul]
      simp only [signedKernel, ContinuousLinearEquiv.symm_apply_apply, g, neg_smul,
        smul_neg, smul_inv_smul₀ ht.ne', sub_eq_add_neg, mul_assoc]
    _ = _ := by
      rw [Measure.integral_comp_smul, show Module.finrank ℝ Y = n by simp [TW2.Space],
        abs_inv, abs_pow, abs_neg, abs_inv, abs_of_pos ht, inv_pow, inv_inv, smul_eq_mul,
        hmean]
      field_simp

/-- Smooth decreasing approximation, including at poles, for functions
of either sign on all of Euclidean space. -/
theorem whole_decreasing (hk : 1 ≤ k) (hkn : k ≤ n) {u : FieldOn D} (hu : Phi k u) :
    ∃ v : ℕ → X → ℝ, (∀ i, ContDiff ℝ ∞ (v i)) ∧
      Locality.Decreases k (fun i x => ↑(v i x.val)) u := by
  obtain ⟨r,hr,hr1,hm⟩ := TW2.positive_weight n
  have hmass : 0 < mass n r := hm
  let c := (mass n r)⁻¹
  have hc : 0 < c := inv_pos.mpr hmass
  let f := realPart u
  have hf := realPart_ae hk hu
  let g := f ∘ (coord n).symm
  have hg : ∀ᵐ y ∂volume, u ⟨y,mem_univ _⟩ = (g y : EReal) := by
    filter_upwards [(coord_symm_volume n).quasiMeasurePreserving.ae hf] with y hy
    simpa only [g, f, Function.comp_apply, whole_apply, ContinuousLinearEquiv.apply_symm_apply] using hy
  let v := fun i => signedKernel r (stepSize i) c ⋆[lsmul ℝ ℝ,volume] g
  have ha (i) : ContDiff ℝ ∞ (v i) ∧ ∀ x, closedCone k (hessian (v i) x) := by
    refine signed_convolution hk hkn hu hg signedKernel_smooth
      (signedKernel_compact hr hr1 (stepSize_pos i)) ?_
    intro y
    have ht := stepSize_pos i
    exact mul_nonneg (by positivity) (TW2.weight_nonneg _ _)
  have hv (i) (x : Y) : v i (whole n x).val = radial r f i x :=
    congrFun (signedKernel_convolution hr hr1 (stepSize_pos i) c f) x
  refine ⟨v,fun i => (ha i).1,fun i => smooth_phi hk hkn isOpen_univ
    ((ha i).1.of_le (by simp)) (fun x _ => (ha i).2 x),
    fun i => continuous_coe_real_ereal.comp ((ha i).1.continuous.comp continuous_subtype_val),
    fun i x => EReal.coe_ne_bot _, ?_, ?_⟩
  · intro i j hij y
    obtain ⟨x,rfl⟩ := (whole n).surjective y
    apply EReal.coe_le_coe_iff.mpr
    rw [hv,hv]
    exact mul_le_mul_of_nonneg_left
      (mean_mono hk hkn hu hf (integrable hk hu hf) hr hr1 x (stepSize_pos j) (stepSize_anti hij))
      hc.le
  · intro y
    obtain ⟨x,rfl⟩ := (whole n).surjective y
    exact (radial_limit hk hkn hu hf hr hr1 hmass x).congr
      (fun i => congrArg (fun t : ℝ => (t : EReal)) (hv i x).symm)

end Hessian.Reg
