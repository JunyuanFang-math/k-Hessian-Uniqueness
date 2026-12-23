import Hessian.ApproxHeat
import Hessian.ApproxDecay

/-! Extract the dual Hessian inequality from a short-time heat estimate. -/
open MeasureTheory Filter Topology Set ContinuousLinearMap
open scoped Convolution
noncomputable section
namespace Hessian.Approx
variable {n : ℕ} {B : Mat n} {f : Point n → ℝ}

private theorem hessian_limit (hb : B.PosDef) (hf : ContDiff ℝ 3 f) (hc : HasCompactSupport f)
    (x : Point n) : Tendsto (fun s => hessian (heat B f s) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (mass B • hessian f x)) := by
  let H := fun s => Matrix.of fun i j => heat B (fun z => hessian f z i j) s x
  have hH : Continuous H := by
    apply continuous_matrix
    intro i j
    have hd := (hf.fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num)
    have hd' : Continuous (fun z => hessian f z i j) :=
      (hd.clm_apply continuous_const).clm_apply continuous_const
    have hc' : HasCompactSupport (fun z => hessian f z i j) := by
      apply hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ (isClosed_tsupport _)
      exact Function.support_subset_iff'.mpr fun _ h => KernelIBP.hess_off h i j
    change Continuous (fun s => heat B (fun z => hessian f z i j) s x)
    have hh : Continuous (fun s : ℝ => (s,x)) := continuous_id.prodMk continuous_const
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (heat_continuous hb hd' hc').comp hh
  have hz : H 0 = mass B • hessian f x := by
    ext i j
    exact heat_zero B (fun z => hessian f z i j) x
  rw [← hz]
  refine (hH.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he : heat B f s = f ⋆[lsmul ℝ ℝ, volume] ker B s := by
    funext z
    rw [heat_eq B f hs z, convolution_def, convolution_eq_swap]
    simp only [lsmul_apply, smul_eq_mul, mul_comm]
  ext i j
  rw [he, KernelIBP.hess_kernel hf hc (ker_integrable_s hb hs)]
  change heat B (fun z => hessian f z i j) s x = _
  rw [heat_eq _ _ hs, convolution_def]
  simp only [lsmul_apply, smul_eq_mul, mul_comm]

/-- An upper bound at order three for the unnormalized heat average implies
that the dual Hessian trace is nonpositive. -/
theorem trace_nonpos (hb : B.PosDef) (hf : ContDiff ℝ 3 f) (hc : HasCompactSupport f)
    (x : Point n) (C : ℝ) (he : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      heat B f s x ≤ mass B * f x + C*s^3) : (B * hessian f x).trace ≤ 0 := by
  by_contra! hpos
  let T := fun s => (B * hessian (heat B f s) x).trace
  have ht : Tendsto T (𝓝[>] (0 : ℝ)) (𝓝 (mass B * (B * hessian f x).trace)) := by
    have h : Continuous (fun A : Mat n => (B * A).trace) :=
      (continuous_const.matrix_mul continuous_id).matrix_trace
    simpa only [T, Function.comp_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] using
      h.continuousAt.tendsto.comp (hessian_limit hb hf hc x)
  have hp : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < T s - 6*C*s := by
    have h := ht.sub ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (α := ℝ) (x := 𝓝 0))).const_mul (6*C))
    exact h.eventually_const_lt (by simpa using mul_pos (mass_pos hb) hpos)
  obtain ⟨a,ha,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (he.and hp)
  change 0 < a at ha
  let g := fun s => heat B f s x - C*s^3
  have hg : Continuous g := by
    have h : Continuous (fun s : ℝ => (s,x)) := continuous_id.prodMk continuous_const
    have h' : Continuous (fun s => heat B f s x) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        (heat_continuous hb hf.continuous hc).comp h
    exact h'.sub (continuous_const.mul (continuous_id.pow 3))
  have hmono : StrictMonoOn g (Icc 0 a) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hg.continuousOn
    rw [interior_Icc]
    intro s hs'
    have hd : HasDerivAt g (s / 2 * (T s - 6*C*s)) s := by
      convert (heat_pde hb hf.continuous hc s hs'.1 x).2.sub
        ((hasDerivAt_pow 3 s).const_mul C) using 1
      dsimp only [T]
      ring
    rw [hd.deriv]
    exact mul_pos (half_pos hs'.1) (hs (show s ∈ Ioc 0 a from ⟨hs'.1,hs'.2.le⟩)).2
  have hlt := hmono (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha
  have hle := (hs (right_mem_Ioc.mpr ha)).1
  simp only [g, heat_zero, zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero] at hlt
  linarith

end Hessian.Approx
