import Hessian.ApproxGaussian
import Hessian.KernelIBP

/-! For a continuous compactly supported input, the anisotropic Gaussian
convolution solves the heat equation at every positive scale. -/
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped Convolution
noncomputable section
namespace Hessian.Approx
variable {n : ℕ} {B : Mat n} {f g : Point n → ℝ}

/-- Localize the kernel near all translated points used by the convolution.
This allows differentiation in space without any decay assumption on g. -/
private theorem conv_spatial (hg : ContDiff ℝ 3 g) (hf : Continuous f)
    (hc : HasCompactSupport f) (x : Point n) :
    ContDiffAt ℝ 2 (g ⋆[lsmul ℝ ℝ, volume] f) x ∧
    ∀ i j, hessian (g ⋆[lsmul ℝ ℝ, volume] f) x i j =
      ∫ y, hessian g (x-y) i j * f y := by
  have hk := ((isCompact_closedBall x 1).prod hc.isCompact).image
    (continuous_fst.sub continuous_snd)
  obtain ⟨r,hr⟩ := hk.isBounded.subset_ball 0
  let φ : ContDiffBump (0 : Point n) :=
    ⟨|r|+1, |r|+2, by positivity, by linarith⟩
  let w : Point n → ℝ := (φ : Point n → ℝ) * g
  have hw : ContDiff ℝ 3 w := (φ.contDiff (n := 3)).mul hg
  have hwc : HasCompactSupport w := φ.hasCompactSupport.mul_right
  have he {z y : Point n} (hz : z ∈ closedBall x 1) (hy : y ∈ tsupport f) :
      w =ᶠ[𝓝 (z-y)] g := by
    have hm : z-y ∈ ball 0 φ.rIn :=
      ball_subset_ball (show r ≤ |r|+1 by linarith [le_abs_self r]) (hr ⟨(z,y),⟨hz,hy⟩,rfl⟩)
    filter_upwards [isOpen_ball.mem_nhds hm] with u hu
    exact show φ u * g u = g u by rw [φ.one_of_mem_closedBall (ball_subset_closedBall hu),one_mul]
  have heq : (g ⋆[lsmul ℝ ℝ, volume] f) =ᶠ[𝓝 x] (w ⋆[lsmul ℝ ℝ, volume] f) := by
    filter_upwards [closedBall_mem_nhds x zero_lt_one] with z hz
    rw [convolution_eq_swap, convolution_eq_swap]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ tsupport f
    · rw [(he hz hy).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hc
  have hd : ContDiff ℝ 3 (w ⋆[lsmul ℝ ℝ, volume] f) :=
    hwc.contDiff_convolution_left _ hw hi.locallyIntegrable
  refine ⟨(hd.of_le (by norm_num : 2 ≤ (3 : WithTop ℕ∞))).contDiffAt.congr_of_eventuallyEq heq, ?_⟩
  intro i j
  have hess {u v : Point n → ℝ} {z : Point n} (h : u =ᶠ[𝓝 z] v) :
      hessian u z = hessian v z := by
    simp [hessian, h.fderiv.fderiv_eq]
  rw [hess heq, KernelIBP.hess_kernel hw hwc hi]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ tsupport f
  · rw [hess (he (mem_closedBall_self zero_le_one) hy)]
  · simp [image_eq_zero_of_notMem_tsupport hy]

private theorem conv_trace (hg : ContDiff ℝ 3 g) (hf : Continuous f)
    (hc : HasCompactSupport f) (B : Mat n) (x : Point n) :
    (B * hessian (g ⋆[lsmul ℝ ℝ, volume] f) x).trace =
      ∫ y, (B * hessian g (x-y)).trace * f y := by
  have hi (i j : Fin n) : Integrable
      (fun y => B i j * (hessian g (x-y) j i * f y)) := by
    have hd := (hg.fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num)
    have h : Continuous (fun y => hessian g (x-y) j i) :=
      ((hd.comp (continuous_const.sub continuous_id)).clm_apply continuous_const).clm_apply
        continuous_const
    exact ((h.mul hf).integrable_of_hasCompactSupport hc.mul_left).const_mul _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, (conv_spatial hg hf hc x).2,
    Finset.sum_mul, mul_assoc]
  symm
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [integral_const_mul]

private theorem conv_temporal (hb : B.PosDef) (hf : Continuous f)
    (hc : HasCompactSupport f) (s : ℝ) (hs : 0 < s) (x : Point n) :
    HasDerivAt (fun r => (ker B r ⋆[lsmul ℝ ℝ, volume] f) x)
      (s / 2 * (B * hessian (ker B s ⋆[lsmul ℝ ℝ, volume] f) x).trace) s := by
  let I := Icc (s/2) (s+1)
  have hn : I ∈ 𝓝 s := Icc_mem_nhds (half_lt_self hs) (by linarith)
  have hpos (r) (hr : r ∈ I) : 0 < r := (half_pos hs).trans_le hr.1
  let G := fun (r : ℝ) (y : Point n) => r / 2 * (B * hessian (ker B r) (x-y)).trace
  let S := I ×ˢ tsupport f
  have ht : ContinuousOn (fun p : ℝ × Point n => p.1 / 2) S :=
    (continuous_fst.div_const 2).continuousOn
  have hxy : ContinuousOn (fun p : ℝ × Point n => (p.1, x-p.2)) S :=
    (continuous_fst.prodMk (continuous_const.sub continuous_snd)).continuousOn
  have hg : ContinuousOn (Function.uncurry G) S := by
    have hh := (ker_trace_cont B).comp hxy (fun p hp => hpos _ hp.1)
    simpa only [Function.comp_def, Function.uncurry_def, Pi.mul_def, G] using ht.mul hh
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hc.isCompact).bddAbove_image hg.norm
  let F := fun r y => ker B r (x-y) * f y
  let D := fun r y => G r y * f y
  have hF (r : ℝ) : Continuous (F r) :=
    ((ker_smooth B r).continuous.comp (continuous_const.sub continuous_id)).mul hf
  have hsx : Continuous (fun y : Point n => (s, x-y)) :=
    continuous_const.prodMk (continuous_const.sub continuous_id)
  have hD : Continuous (D s) := by
    have hh := (ker_trace_cont B).comp_continuous hsx (fun _ => hs)
    simpa only [D, G, Function.comp_def, Pi.mul_def] using
      ((continuous_const (y := s/2)).mul hh).mul hf
  have hbnd (y : Point n) (r : ℝ) (hr : r ∈ I) : ‖D r y‖ ≤ C * ‖f y‖ := by
    rw [show D r y = G r y * f y from rfl, norm_mul]
    by_cases hy : y ∈ tsupport f
    · exact mul_le_mul_of_nonneg_right (hC ⟨(r,y),⟨hr,hy⟩,rfl⟩) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := D) (bound := fun y => C * ‖f y‖) hn
    (Eventually.of_forall fun r => (hF r).aestronglyMeasurable)
    ((hF s).integrable_of_hasCompactSupport hc.mul_left) hD.aestronglyMeasurable
    (Eventually.of_forall hbnd) ((hf.integrable_of_hasCompactSupport hc).norm.const_mul C)
    (Eventually.of_forall fun y r hr => (ker_pde hb (hpos r hr) (x-y)).mul_const (f y))
  rw [conv_trace (ker_smooth B s) hf hc, ← integral_const_mul]
  simp only [convolution_eq_swap, lsmul_apply, smul_eq_mul, ← mul_assoc]
  exact h.2

theorem heat_eq (B : Mat n) (f : Point n → ℝ) {s : ℝ} (hs : 0 < s) (x : Point n) :
    heat B f s x = (ker B s ⋆[lsmul ℝ ℝ, volume] f) x := by
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun y => ker B s y * f (x-y)) s (hR := hs.le)
  simp only [Point, Module.finrank_pi, Fintype.card_fin, smul_eq_mul] at h
  simp only [convolution_def, lsmul_apply, smul_eq_mul]
  have qscale (y : Point n) : q B (s • y) = s^2 * q B y := by
    rw [q, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, q]
  have kscale (y : Point n) : ker B s (s • y) = (s^n)⁻¹ * ker B 1 y := by
    rw [ker, qscale, ker, one_pow, div_one, one_pow, div_one, ← mul_neg,
        mul_div_cancel_left₀ _ (pow_ne_zero _ hs.ne'), div_eq_mul_inv, mul_comm]
  simp_rw [kscale,mul_assoc,integral_const_mul] at h
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hs.ne')) h

theorem heat_pde (hb : B.PosDef) (hf : Continuous f) (hc : HasCompactSupport f)
    (s : ℝ) (hs : 0 < s) (x : Point n) :
    ContDiff ℝ 2 (heat B f s) ∧
    HasDerivAt (fun r => heat B f r x) (s/2 * (B * hessian (heat B f s) x).trace) s := by
  have he : heat B f s = ker B s ⋆[lsmul ℝ ℝ, volume] f := funext (heat_eq B f hs)
  rw [he]
  refine ⟨contDiff_iff_contDiffAt.mpr (fun z => (conv_spatial (ker_smooth B s) hf hc z).1), ?_⟩
  apply (conv_temporal hb hf hc s hs x).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with r hr
  exact heat_eq B f hr x

end Hessian.Approx
