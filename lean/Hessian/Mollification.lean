import Hessian.IntegrationLimit
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Construction of the common smoothing in Lemma 2.2. Restrict first to
an exhaustion of the domain, then convolve the zero extension with a
normalized bump. In particular, agreement outside a compact set and the
uniform estimate on a continuous test need no Hessian assumptions. -/
open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped ENNReal Convolution
noncomputable section
namespace Hessian.Mollification
variable {n k : ℕ}
local notation "X" => Point n

def bump (n i : ℕ) : ContDiffBump (0 : Point n) :=
  ⟨(1/((i:ℝ)+1))/2, 1/((i:ℝ)+1), by positivity, half_lt_self (by positivity)⟩

theorem shrink : Tendsto (fun i => (bump n i).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def conv (i : ℕ) (f : X → ℝ) : X → ℝ :=
  ((bump n i).normed volume ⋆[lsmul ℝ ℝ, volume] f)

variable {f g : Point n → ℝ}

theorem smooth (hf : Integrable f) (i : ℕ) : ContDiff ℝ 3 (conv i f) :=
  (bump n i).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (n := 3) (bump n i).contDiff_normed hf.locallyIntegrable

theorem existsAt (hf : Integrable f) (i : ℕ) :
    ConvolutionExists ((bump n i).normed volume) f (lsmul ℝ ℝ) volume :=
  (bump n i).hasCompactSupport_normed.convolutionExists_left _
    ((bump n i).contDiff_normed (n := 3)).continuous hf.locallyIntegrable

theorem conv_integrable (hf : Integrable f) (i : ℕ) : Integrable (conv i f) :=
  (bump n i).integrable_normed.integrable_convolution _ hf

theorem contraction (hf : Integrable f) (i : ℕ) :
    (∫ x, |conv i f x|) ≤ ∫ x, |f x| := by
  have h (x : X) : |conv i f x| ≤ conv i (fun y => |f y|) x := by
    unfold conv
    rw [convolution_def, convolution_def]
    refine abs_integral_le_integral_abs.trans_eq ?_
    simp [lsmul_apply, smul_eq_mul, abs_mul, abs_of_nonneg
      (ContDiffBump.nonneg_normed (f := bump n i) (μ := volume) _)]
  refine (integral_mono (conv_integrable hf i).abs (conv_integrable hf.abs i) h).trans_eq ?_
  unfold conv
  rw [integral_convolution _ (bump n i).integrable_normed hf.abs]
  simp [lsmul_apply, ContDiffBump.integral_normed]


/-- An approximate identity converges in L¹. The integrable envelope for
the triangle deficit avoids a global majorant on the convolutions. -/
theorem conv_L1 (hf : Integrable f) :
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |conv i f x - f x|) atTop (𝓝 0) := by
  have hlim : ∀ᵐ x, Tendsto (fun i => conv i f x) atTop (𝓝 (f x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := bump n) (K := 2) shrink (Eventually.of_forall fun i => by
        simp [bump]; linarith) hf.locallyIntegrable
  let d := fun (i : ℕ) x => |conv i f x| + |f x| - |conv i f x - f x|
  have hi (i : ℕ) : Integrable (d i) :=
    ((conv_integrable hf i).abs.add hf.abs).sub ((conv_integrable hf i).sub hf).abs
  have ht : Tendsto (fun i => ∫ x, d i x) atTop (𝓝 (∫ x, |f x| + |f x|)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |f x| + |f x|)
      (fun i => (hi i).aestronglyMeasurable) (hf.abs.add hf.abs) _
    · filter_upwards [hlim] with x hx
      simpa using (hx.abs.add_const |f x|).sub (hx.sub_const (f x)).abs
    · intro i
      filter_upwards with x
      rw [Real.norm_eq_abs]
      dsimp [d]
      rw [abs_of_nonneg (sub_nonneg.mpr (abs_sub _ _))]
      linarith [abs_sub_abs_le_abs_sub (conv i f x) (f x)]
  have ht' := ht.const_sub (∫ x, |f x| + |f x|)
  rw [sub_self] at ht'
  have hreal : Tendsto (fun i => ∫ x, |conv i f x - f x|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    intro i
    dsimp only [d]
    rw [integral_add hf.abs hf.abs, integral_sub (f := fun x => |conv i f x| + |f x|) (g := fun x => |conv i f x - f x|) ((conv_integrable hf i).abs.add hf.abs)
      ((conv_integrable hf i).sub hf).abs, integral_add (conv_integrable hf i).abs hf.abs]
    linarith [contraction hf i]
  have h := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at h
  exact h.congr fun i => ofReal_integral_eq_lintegral_ofReal ((conv_integrable hf i).sub hf).abs
    (Eventually.of_forall fun _ => abs_nonneg _)



variable {Ω : Set (Point n)} {K L : Set Ω} {u v : FieldOn Ω} {μ : Measure Ω}

def reg (E : CompactExhaustion Ω) (u : FieldOn Ω) (i : ℕ) : X → ℝ :=
  conv i (Extension.real Subtype.val (E i) u)

theorem extended_integrable (hΩ : IsOpen Ω) (hu : HasHessian k u μ) (hl : IsCompact L) :
    Integrable (Extension.real Subtype.val L u) :=
  Extension.integrable hΩ.isOpenEmbedding_subtypeVal
    (hΩ.isOpenEmbedding_subtypeVal.measurableEmbedding.map_comap volume)
    hl (hu.integrable _ hl)

theorem patch (hΩ : IsOpen Ω) (E : CompactExhaustion Ω) (hk : IsCompact K) :
    ∃ L : Set Ω, IsCompact L ∧ K ⊆ L ∧ ∀ᶠ i in atTop, L ⊆ E i ∧
      ∀ x ∈ K, closedBall x.val (bump n i).rOut ⊆ Subtype.val '' L := by
  obtain ⟨j,hj⟩ := E.exists_superset_of_isCompact hk
  have h := hj.trans (E.subset_interior_succ j)
  obtain ⟨δ,hδ,hd⟩ := (hk.image continuous_subtype_val).exists_thickening_subset_open
    (hΩ.isOpenMap_subtype_val _ isOpen_interior) (image_mono h)
  refine ⟨E (j+1), E.isCompact _, h.trans interior_subset, ?_⟩
  filter_upwards [eventually_ge_atTop (j+1), (shrink (n := n)).eventually_lt_const hδ]
    with i hi hε
  refine ⟨E.subset hi, fun x hx y hy => image_mono interior_subset (hd ?_)⟩
  exact mem_thickening_iff.mpr ⟨x.val, ⟨x,hx,rfl⟩, (mem_closedBall.mp hy).trans_lt hε⟩

theorem conv_eq (i : ℕ) (x : X) (he : EqOn f g (ball x (bump n i).rOut)) :
    conv i f x = conv i g x := by
  unfold conv
  rw [convolution_eq_swap, convolution_eq_swap]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : (bump n i).normed volume (x - y) = 0
  · simp [hy]
  have ht : x - y ∈ Function.support ((bump n i).normed volume) := hy
  rw [ContDiffBump.support_normed_eq,mem_ball,dist_zero_right] at ht
  rw [he (show y ∈ ball x (bump n i).rOut from by rwa [mem_ball,dist_eq_norm_sub'])]

theorem local_reg (hΩ : IsOpen Ω) (E : CompactExhaustion Ω) (i : ℕ) (hL : L ⊆ E i)
    {x : Ω} (hx : closedBall x.val (bump n i).rOut ⊆ Subtype.val '' L) :
    reg E u i x.val = conv i (Extension.real Subtype.val L u) x.val := by
  apply conv_eq
  intro y hy
  obtain ⟨z,hz,rfl⟩ := hx (ball_subset_closedBall hy)
  rw [Extension.real_image hΩ.isOpenEmbedding_subtypeVal hz,
    Extension.real_image hΩ.isOpenEmbedding_subtypeVal (hL hz)]


theorem local_L1 (hΩ : IsOpen Ω) (E : CompactExhaustion Ω) (hu : HasHessian k u μ) :
    LocalL1 (dx Ω) (fun i x => ↑(reg E u i x.val)) u := by
  intro K hk
  obtain ⟨L,hl,hkl,hev⟩ := patch hΩ E hk
  let g := Extension.real Subtype.val L u
  have hg : Integrable g := extended_integrable hΩ hu hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (conv_L1 hg)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with i hi
  refine le_trans ?_ (setLIntegral_le_lintegral (Subtype.val '' K) _)
  rw [SmoothIBP.volume_patch hΩ hk]
  exact le_of_eq (setLIntegral_congr_fun hk.measurableSet fun x hx => by
    dsimp [g]
    rw [local_reg hΩ E i hi.1 (hi.2 x hx), Extension.real_image hΩ.isOpenEmbedding_subtypeVal (hkl hx)])

theorem uniform {w : Ω → ℝ} (hΩ : IsOpen Ω) (E : CompactExhaustion Ω)
    (hc : Continuous w) (hk : IsCompact K) :
    TendstoUniformlyOn (fun i x => reg E (liftField w) i x.val) w atTop K := by
  obtain ⟨L,hl,hkl,hev⟩ := patch hΩ E hk
  let g := Extension.real Subtype.val L (liftField w)
  have hg : Measurable g := Extension.measurable hΩ.isOpenEmbedding_subtypeVal hl
    (continuous_coe_real_ereal.comp hc).measurable
  have he (x : Ω) (hx : x ∈ L) : g x.val = w x := by
    unfold g
    rw [Extension.real_image hΩ.isOpenEmbedding_subtypeVal hx, liftField, EReal.toReal_coe]
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hc'⟩ := Metric.uniformContinuousOn_iff.mp
    (hl.uniformContinuousOn_of_continuous hc.continuousOn) (ε/2) (half_pos hε)
  filter_upwards [hev, (shrink (n := n)).eventually_lt_const hδ] with i hi hb
  intro x hx
  rw [local_reg hΩ E i hi.1 (hi.2 x hx), ← he x (hkl hx),dist_comm]
  refine lt_of_le_of_lt (ContDiffBump.dist_normed_convolution_le (φ := bump n i)
    hg.aestronglyMeasurable ?_) (half_lt_self hε)
  intro y hy
  obtain ⟨z,hz,rfl⟩ := hi.2 x hx (ball_subset_closedBall hy)
  change dist (g z.val) (g x.val) ≤ ε/2
  rw [he _ hz,he x (hkl hx)]
  exact (hc' _ hz _ (hkl hx) ((mem_ball.mp hy).trans hb)).le

theorem support (hΩ : IsOpen Ω) (E : CompactExhaustion Ω) (hk : IsCompact K)
    (he : ∀ x ∉ K, u x = v x) (hin : K ⊆ interior L) :
    ∀ᶠ i in atTop, ∀ x ∉ Subtype.val '' L, reg E v i x = reg E u i x := by
  obtain ⟨δ,hδ,hd⟩ := (hk.image continuous_subtype_val).exists_thickening_subset_open
    (hΩ.isOpenMap_subtype_val _ isOpen_interior) (image_mono hin)
  filter_upwards [(shrink (n := n)).eventually_lt_const hδ] with i hi
  intro x hx
  apply conv_eq
  intro y hy
  by_cases hm : y ∈ Subtype.val '' E i
  · obtain ⟨z,hz,rfl⟩ := hm
    have hz' : z ∉ K := fun h => hx (image_mono interior_subset
      (hd (mem_thickening_iff.mpr ⟨z.val,⟨z,h,rfl⟩, by
        rw [dist_comm]
        exact (mem_ball.mp hy).trans hi⟩)))
    rw [Extension.real_image hΩ.isOpenEmbedding_subtypeVal hz,
      Extension.real_image hΩ.isOpenEmbedding_subtypeVal hz, he _ hz']
  · simp only [Extension.real, Extension.outside hm]


theorem ordered (hΩ : IsOpen Ω) (E : CompactExhaustion Ω) (hu : HasHessian k u μ)
    {ν : Measure Ω} (hv : HasHessian k v ν) (h : u ≤ v) (i : ℕ) (x : X) :
    reg E u i x ≤ reg E v i x := by
  have e := hΩ.isOpenEmbedding_subtypeVal
  have hm := e.measurableEmbedding.map_comap (volume : Measure X)
  have hue := Extension.ae_eq (R := E i) e hm hu.finiteAE hu.admissible.noTop
  have hve := Extension.ae_eq (R := E i) e hm hv.finiteAE hv.admissible.noTop
  have hle : Extension.real Subtype.val (E i) u ≤ᵐ[volume] Extension.real Subtype.val (E i) v := by
    filter_upwards [hue,hve] with y h₁ h₂
    rw [← EReal.coe_le_coe_iff, h₁,h₂]
    by_cases hy : y ∈ Subtype.val '' E i
    · obtain ⟨z,hz,rfl⟩ := hy
      rw [Extension.extended_image e hz,Extension.extended_image e hz]
      exact h z
    · rw [Extension.outside hy, Extension.outside hy]
  unfold reg conv
  rw [convolution_def,convolution_def]
  refine integral_mono_ae (existsAt (extended_integrable hΩ hu (E.isCompact i)) i x)
    (existsAt (extended_integrable hΩ hv (E.isCompact i)) i x) ?_
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae hle]
    with y hy
  exact mul_le_mul_of_nonneg_left hy (ContDiffBump.nonneg_normed (f := bump n i) _)

/-- The admissibility argument is supplied by cone_reg in ConvolvedCone. Every joint approximation property required in Lemma 2.2
now follows from the explicit convolution. -/
def smoothing (hΩ : IsOpen Ω) (E : CompactExhaustion Ω)
    (hc : ∀ {u μ}, HasHessian k u μ → ∀ K : Set Ω, IsCompact K →
      ∀ᶠ i in atTop, ∀ x ∈ K, closedCone k (hessian (reg E u i) x.val)) :
    IntegrationLimit.Smoothing k Ω where
  reg := reg E
  smooth hu i := smooth (extended_integrable hΩ hu (E.isCompact i)) i
  approx hu := by
    refine ⟨local_L1 hΩ E hu,?_⟩
    intro K hk
    filter_upwards [hc hu K hk] with i hi
    intro x hx
    have hs := smooth (extended_integrable hΩ hu (E.isCompact i)) i
    exact ⟨hs.contDiffAt.of_le (by norm_num), hi x hx⟩
  uniform hc _ _ hk := uniform hΩ E hc hk
  ordered ha hb hab _ _ := Eventually.of_forall fun i x _ => ordered hΩ E ha hb hab i x
  support _ _ _ hk he _ _ h := support hΩ E hk he h

end Hessian.Mollification
