import Hessian.LinearKernel
import Hessian.LinearSmooth
import Hessian.EstGraph

/-! Theorem 1.2 for the Laplacian. Mollify both branches with the same
kernel. The smooth maximum retains the convolution of any common measure
lower bound, including its part on the common pole set. -/
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
noncomputable section
namespace Hessian
namespace LinearMax
open Mollification
variable {n : ℕ} {Ω : Set (Point n)} {u v : FieldOn Ω} {μ τ ν : Measure Ω}
    {K L : Set Ω}

def regularized (E : CompactExhaustion Ω) (u v : FieldOn Ω) (i : ℕ) (x : Point n) : ℝ :=
  join (stepSize i) (reg E u i x) (reg E v i x)

private theorem reg_smooth (hΩ : IsOpen Ω) (hu : HasHessian 1 u μ)
    (E : CompactExhaustion Ω) (i : ℕ) : ContDiff ℝ 2 (reg E u i) :=
  (smooth (extended_integrable hΩ hu (E.isCompact i)) i).of_le (by norm_num)

private theorem regularized_L1 (hΩ : IsOpen Ω) (hu : HasHessian 1 u μ)
    (hv : HasHessian 1 v τ) (E : CompactExhaustion Ω) :
    LocalL1 (dx Ω) (fun i x => ↑(regularized E u v i x.val)) (u ⊔ v) := by
  let _ := Locality.finite_dx hΩ
  intro K hK
  have hst : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs := ENNReal.Tendsto.mul_const (b := dx Ω K) (ENNReal.tendsto_ofReal hst)
    (.inr hK.measure_lt_top.ne)
  have ht := ((local_L1 hΩ E hu K hK).add (local_L1 hΩ E hv K hK)).add hs
  rw [ENNReal.ofReal_zero,zero_mul,add_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun i => ?_)
  have hm : Measurable (fun x : Ω => ENNReal.ofReal |reg E u i x.val - (u x).toReal|) :=
    (continuous_abs.measurable.comp (((reg_smooth hΩ hu E i).continuous.comp
      continuous_subtype_val).measurable.sub hu.admissible.upper.measurable.ereal_toReal)).ennreal_ofReal
  simp only [EReal.toReal_coe]
  rw [← setLIntegral_const,← lintegral_add_left hm,← lintegral_add_right _ measurable_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hu.finiteAE,ae_restrict_of_ae hv.finiteAE] with x hx hy
  have he : ((u ⊔ v) x).toReal = max (u x).toReal (v x).toReal := by
    rw [Pi.sup_apply,← EReal.coe_toReal (hv.admissible.noTop x) hy]
    exact real_sup_lift (hu.admissible.noTop x) hx _
  rw [he,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (stepSize_pos i).le]
  exact ENNReal.ofReal_le_ofReal (join_error (stepSize_pos i) _ _ _ _)

/-- The graph admits the sequence of regularized maxima. -/
theorem approximation (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hu : HasHessian 1 u μ)
    (hv : HasHessian 1 v τ) (E : CompactExhaustion Ω) :
    Approximates 1 (u ⊔ v) (regularized E u v) := by
  refine ⟨regularized_L1 hΩ hu hv E,?_⟩
  intro K hK
  filter_upwards [cone_reg hn hΩ E hu K hK,cone_reg hn hΩ E hv K hK] with i hi hj x hx
  have hf := reg_smooth hΩ hu E i
  have hg := reg_smooth hΩ hv E i
  refine ⟨(join_smooth (stepSize_pos i) hf hg).contDiffAt,?_⟩
  intro j hj1 hj2
  obtain rfl := le_antisymm hj1 hj2
  exact join_laplace (stepSize_pos i) hf hg x.val
    (hi x hx 1 le_rfl le_rfl) (hj x hx 1 le_rfl le_rfl)

private theorem density (hΩ : IsOpen Ω) (hu : HasHessian 1 u μ) (hv : HasHessian 1 v τ)
    (a : ν ≤ μ) (b : ν ≤ τ) (E : CompactExhaustion Ω) (hL : IsCompact L) :
    ∀ᶠ i in atTop, ∀ x ∈ L,
      (∫⁻ y, weight i x y ∂ν) ≤ ENNReal.ofReal (F 1 (regularized E u v i) x.val) := by
  filter_upwards [reg_kernel hΩ hu E hL,reg_kernel hΩ hv E hL] with i hi hj x hx
  rcases le_total (F 1 (reg E u i) x.val) (F 1 (reg E v i) x.val) with h|h
  · apply le_trans (lintegral_mono' a le_rfl)
    rw [← hi x hx]
    exact ENNReal.ofReal_le_ofReal (join_laplace (stepSize_pos i)
      (reg_smooth hΩ hu E i) (reg_smooth hΩ hv E i) x.val le_rfl h)
  · apply le_trans (lintegral_mono' b le_rfl)
    rw [← hj x hx]
    exact ENNReal.ofReal_le_ofReal (join_laplace (stepSize_pos i)
      (reg_smooth hΩ hu E i) (reg_smooth hΩ hv E i) x.val h le_rfl)

private theorem weight_mass (hΩ : IsOpen Ω) (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) :
    ∀ᶠ i in atTop, ∀ y ∈ K, (∫⁻ x in L, weight i x y ∂dx Ω) = 1 := by
  obtain ⟨δ,hδ,hd⟩ := (hK.image continuous_subtype_val).exists_thickening_subset_open
    (hΩ.isOpenMap_subtype_val _ isOpen_interior) (image_mono hKL)
  filter_upwards [(shrink (n := n)).eventually_lt_const hδ] with i hi y hy
  let g := fun z => ENNReal.ofReal ((bump n i).normed volume z)
  have he : (Subtype.val '' L).indicator (fun z => g (z-y.val)) =
      fun z => g (z-y.val) := by
    ext z
    by_cases hz : z ∈ Subtype.val '' L
    · rw [indicator_of_mem hz]
    rw [indicator_of_notMem hz]
    have h0 : z - y.val ∉ tsupport ((bump n i).normed volume) := by
      intro h
      rw [ContDiffBump.tsupport_normed_eq,mem_closedBall,dist_zero_right] at h
      exact hz (image_mono interior_subset (hd (mem_thickening_iff.mpr
        ⟨y.val,⟨y,hy,rfl⟩,by rw [dist_eq_norm]; exact h.trans_lt hi⟩)))
    simp only [g,image_eq_zero_of_notMem_tsupport h0,ENNReal.ofReal_zero]
  change (∫⁻ x in L, g (x.val-y.val) ∂dx Ω) = 1
  rw [← SmoothIBP.volume_patch hΩ hL (fun z => g (z-y.val)),
    ← lintegral_indicator (hL.image continuous_subtype_val).measurableSet,he,
    lintegral_sub_right_eq_self g y.val]
  unfold g
  rw [← ofReal_integral_eq_lintegral_ofReal (bump n i).integrable_normed
    (Eventually.of_forall (bump n i).nonneg_normed),
    ContDiffBump.integral_normed,ENNReal.ofReal_one]

/-- For each compact neighborhood L of K the smoothed measure on L
eventually dominates the entire common mass on K. -/
theorem mass (hΩ : IsOpen Ω) (hu : HasHessian 1 u μ) (hv : HasHessian 1 v τ)
    (a : ν ≤ μ) (b : ν ≤ τ) (E : CompactExhaustion Ω)
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L) :
    ∀ᶠ i in atTop, ν K ≤ smoothMeasure 1 Ω (regularized E u v i) L := by
  let _ := hΩ.locallyCompactSpace
  let _ := hu.radon.1
  let _ : IsFiniteMeasureOnCompacts ν :=
    ⟨fun _ hs => (Measure.le_iff'.mp a _).trans_lt hs.measure_lt_top⟩
  let _ := Locality.finite_dx hΩ
  filter_upwards [density hΩ hu hv a b E hL,weight_mass hΩ hK hL hKL] with i hi hm
  have hc : Continuous (Function.uncurry (weight (Ω := Ω) i)) :=
    ENNReal.continuous_ofReal.comp (((bump n i).contDiff_normed (n := 3)).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)))
  rw [smoothMeasure,withDensity_apply _ hL.measurableSet]
  calc
    ν K = ∫⁻ y in K, ∫⁻ x in L, weight i x y ∂dx Ω ∂ν := by
      rw [← setLIntegral_one]
      exact setLIntegral_congr_fun hK.measurableSet fun y hy => (hm y hy).symm
    _ ≤ ∫⁻ y, ∫⁻ x in L, weight i x y ∂dx Ω ∂ν := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x in L, ∫⁻ y, weight i x y ∂ν ∂dx Ω :=
      (lintegral_lintegral_swap hc.measurable.aemeasurable).symm
    _ ≤ _ := lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem hL.measurableSet] with x hx
      exact hi x hx)

end LinearMax

/-- The linear endpoint of Theorem 1.2, for arbitrary measure data. -/
theorem Verified.maximum_one {n : ℕ} {Ω : Set (Point n)} (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {u v : FieldOn Ω} (hu : Phi 1 u) (hv : Phi 1 v) {ν : Measure Ω}
    (a : ν ≤ hessianMeasure 1 u) (b : ν ≤ hessianMeasure 1 v) :
    ν ≤ hessianMeasure 1 (u ⊔ v) := by
  let _ := hΩ.locallyCompactSpace
  let E := CompactExhaustion.choice Ω
  have gu := hessian_graph le_rfl hn hΩ hu
  have gv := hessian_graph le_rfl hn hΩ hv
  have gw := hessian_graph le_rfl hn hΩ (hu.maximum hv)
  let _ := gu.radon.1
  let _ : IsFiniteMeasureOnCompacts ν :=
    ⟨fun _ hs => (Measure.le_iff'.mp a _).trans_lt hs.measure_lt_top⟩
  let _ := gw.radon.2.2
  have hw := gw.weak _ (LinearMax.approximation hn hΩ gu gv E)
  apply Measure.le_iff.mpr
  intro s hs
  rw [hs.measure_eq_iSup_isCompact ν,s.measure_eq_iInf_isOpen (hessianMeasure 1 (u ⊔ v))]
  refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK =>
    le_iInf fun U => le_iInf fun hsU => le_iInf fun hU => ?_
  obtain ⟨L,hL,hin,hout⟩ := exists_compact_between hK hU (hKs.trans hsU)
  calc
    ν K = limsup (fun _ : ℕ => ν K) atTop := by rw [limsup_const]
    _ ≤ limsup (fun i => smoothMeasure 1 Ω (LinearMax.regularized E u v i) L) atTop :=
      limsup_le_limsup (LinearMax.mass hΩ gu gv a b E hK hL hin)
    _ ≤ hessianMeasure 1 (u ⊔ v) L := hw.1 L hL
    _ ≤ _ := measure_mono hout

end Hessian
