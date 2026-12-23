import Hessian.EstRadon
import Hessian.TW2Green
import Hessian.ApproxLocal
import Hessian.TW2Bridge
import Hessian.TW2Interleave
open MeasureTheory Set Filter Topology
open scoped CompactlySupported ENNReal
noncomputable section
namespace Hessian
open TW2Bridge

/-- Cauchy convergence on an interior window in Euclidean coordinates. -/
def EuclideanTests (n k : ℕ) : Prop :=
  ∀ {U V : Set (TW2.Space n)}, IsOpen U → TW2.Interior V U →
    ∀ (w : ℕ → TW2.FieldFn n),
    (∀ᶠ i in atTop, TW2.SmoothK k U (w i) ∧ IntegrableOn (w i) U volume) →
    (∃ M : ℝ, ∀ᶠ i in atTop, TW2.size U (w i) ≤ M) →
    Tendsto (fun z : ℕ × ℕ => ∫ x in U, |w z.1 x - w z.2 x|) atTop (𝓝 0) →
    ∀ φ : TW2.FieldFn n, Continuous φ → tsupport φ ⊆ V →
      CauchySeq (fun i => ∫ x in V, φ x * TW2.F k (w i) x)

variable {n k : ℕ} {Ω : Set (Point n)} {u : FieldOn Ω} {w : ℕ → Point n → ℝ}

def chart (Ω : Set (Point n)) (x : Ω) : TW2.Space n := (coord n).symm x.val

theorem chartEmbed (hΩ : IsOpen Ω) : IsOpenEmbedding (chart Ω) :=
  (coord n).symm.toHomeomorph.isOpenEmbedding.comp hΩ.isOpenEmbedding_subtypeVal

theorem chart_integral {D : Set (TW2.Space n)} (hΩ : IsOpen Ω)
    (hd : D ⊆ coord n ⁻¹' Ω) (f : TW2.FieldFn n) :
    (∫ x in chart Ω ⁻¹' D, f (chart Ω x) ∂dx Ω) = ∫ y in D, f y := by
  have hp : MeasurePreserving (chart Ω) (dx Ω) (volume.restrict (coord n ⁻¹' Ω)) := by
    have h := (coord_symm_volume n).restrict_preimage
      (hΩ.measurableSet.preimage (coord n).continuous.measurable)
    rw [show (coord n).symm ⁻¹' (coord n ⁻¹' Ω) = Ω by ext; simp] at h
    exact h.comp (measurePreserving_subtype_coe hΩ.measurableSet)
  rw [← (chartEmbed hΩ).measurableEmbedding.setIntegral_map f D, hp.map_eq,
    Measure.restrict_restrict_of_subset hd]

theorem chart_compact {D : Set (TW2.Space n)} (hΩ : IsOpen Ω)
    (hc : IsCompact D) (hd : D ⊆ coord n ⁻¹' Ω) :
    IsCompact (chart Ω ⁻¹' D) := by
  apply (chartEmbed hΩ).isEmbedding.isCompact_iff.mpr
  rw [Set.image_preimage_eq_of_subset]
  · exact hc
  · exact fun y hy => ⟨⟨coord n y, hd hy⟩, (coord n).symm_apply_apply y⟩

theorem chart_test (hΩ : IsOpen Ω) (φ : C_c(Ω, ℝ)) :
    ∃ ψ : TW2.FieldFn n, Continuous ψ ∧ IsCompact (tsupport ψ) ∧
      tsupport ψ ⊆ coord n ⁻¹' Ω ∧ ∀ x : Ω, ψ (chart Ω x) = φ x := by
  let ψ := Function.extend Subtype.val φ 0 ∘ coord n
  have hs : tsupport ψ = (coord n).toHomeomorph ⁻¹' (Subtype.val '' tsupport φ) := by
    rw [← φ.hasCompactSupport.tsupport_extend_zero continuous_subtype_val Subtype.val_injective]
    exact tsupport_comp_eq_preimage _ (coord n).toHomeomorph
  refine ⟨ψ, (φ.hasCompactSupport.continuous_extend_zero hΩ φ.continuous).comp
    (coord n).continuous, ?_, ?_, ?_⟩
  · rw [hs]
    exact (coord n).toHomeomorph.isCompact_preimage.mpr
      (φ.hasCompactSupport.isCompact.image continuous_subtype_val)
  · rw [hs]
    exact Set.preimage_mono (f := (coord n).toHomeomorph) (by rintro _ ⟨x,_,rfl⟩; exact x.2)
  · intro x
    simp only [ψ, chart, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact Subtype.val_injective.extend_apply _ _ _

theorem chart_smooth (hΩ : IsOpen Ω) (hw : Approximates k u w)
    {U : Set (TW2.Space n)} (hU : TW2.Interior U (coord n ⁻¹' Ω)) :
    ∀ᶠ i in atTop, TW2.SmoothK k U (w i ∘ coord n) ∧
      IntegrableOn (w i ∘ coord n) U volume := by
  filter_upwards [hw.2 _ (chart_compact hΩ hU.compact hU.inside)] with i hi
  have h : ∀ z ∈ closure U, ContDiffAt ℝ 2 (w i) (coord n z) ∧
      closedCone k (hessian (w i) (coord n z)) := by
    intro z hz
    exact hi ⟨coord n z,hU.inside hz⟩ (by simpa [chart] using hz)
  have hc : ContDiffOn ℝ 2 (w i ∘ coord n) (closure U) :=
    fun z hz => ((h z hz).1.comp z (coord n).contDiff.contDiffAt).contDiffWithinAt
  refine ⟨⟨hc.mono subset_closure, ?_⟩,
    (hc.continuousOn.integrableOn_compact hU.compact).mono_set subset_closure⟩
  intro z hz
  have hz' := h z (subset_closure hz)
  rw [hess_comp, cone_iff]
  refine ⟨?_, hz'.2⟩
  ext i j
  exact hz'.1.isSymmSndFDerivAt (by simp) _ _

theorem chart_L1 (hk : 1 ≤ k) (hΩ : IsOpen Ω) (hu : Phi k u)
    (hw : Approximates k u w) {U : Set (TW2.Space n)}
    (hU : TW2.Interior U (coord n ⁻¹' Ω)) :
    (∃ M : ℝ, ∀ᶠ i in atTop, TW2.size U (w i ∘ coord n) ≤ M) ∧
    Tendsto (fun z : ℕ × ℕ => ∫ x in U, |(w z.1 ∘ coord n) x - (w z.2 ∘ coord n) x|)
      atTop (𝓝 0) := by
  let _ : IsFiniteMeasureOnCompacts (dx Ω) := IsFiniteMeasureOnCompacts.comap'
    volume continuous_subtype_val (MeasurableEmbedding.subtype_coe hΩ.measurableSet)
  let K := chart Ω ⁻¹' closure U
  have hK : IsCompact K := chart_compact hΩ hU.compact hU.inside
  have hsub : chart Ω ⁻¹' U ≤ᵐ[dx Ω] K := Eventually.of_forall fun _ hx => subset_closure hx
  let a (i : ℕ) (x : Ω) := w i x.val
  let b (x : Ω) := (u x).toReal
  have hb : IntegrableOn b K (dx Ω) := (Approx.local_integrability hk hΩ hu).2 K hK
  have hi : ∀ᶠ i in atTop, IntegrableOn (a i) K (dx Ω) := by
    filter_upwards [hw.2 K hK] with i hi
    have hc : ContinuousOn (a i) K := fun x hx =>
      ((hi x hx).1.continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
    exact hc.integrableOn_compact hK
  let d (i : ℕ) := ∫ x in K, |a i x - b x| ∂dx Ω
  have hd : Tendsto d atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hw.1 K hK)
    rw [ENNReal.toReal_zero] at h
    apply h.congr'
    filter_upwards [hi] with i hi
    simp only [Function.comp_apply, EReal.toReal_coe]
    exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
      (hi.sub hb).abs.aestronglyMeasurable).symm
  constructor
  · refine ⟨1 + ∫ x in K, |b x| ∂dx Ω, ?_⟩
    filter_upwards [hi,hd.eventually (gt_mem_nhds zero_lt_one)] with i hi hdi
    rw [TW2.size, ← chart_integral hΩ hU.sub]
    simp only [chart, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    refine le_trans (setIntegral_mono_set hi.abs (Eventually.of_forall fun _ => abs_nonneg _)
      hsub) ?_
    refine le_trans ?_ (add_le_add_left (show d i ≤ 1 from hdi.le) _)
    unfold d
    refine le_trans ?_ (integral_add (hi.sub hb).abs hb.abs).le
    apply integral_mono hi.abs ((hi.sub hb).abs.add hb.abs)
    intro x
    simpa using abs_sub_le (a i x) (b x) 0
  · have h1 : Tendsto Prod.fst (atTop : Filter (ℕ × ℕ)) atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_fst
    have h2 : Tendsto Prod.snd (atTop : Filter (ℕ × ℕ)) atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_snd
    have hsum := (hd.comp h1).add (hd.comp h2)
    rw [zero_add] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun z => integral_nonneg fun _ => abs_nonneg _) ?_
    filter_upwards [h1.eventually hi, h2.eventually hi] with z hz hz'
    rw [← chart_integral hΩ hU.sub]
    simp only [chart, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    refine le_trans (setIntegral_mono_set (hz.sub hz').abs
      (Eventually.of_forall fun _ => abs_nonneg _) hsub) ?_
    unfold d
    refine le_trans ?_ (integral_add (hz.sub hb).abs (hz'.sub hb).abs).le
    apply integral_mono (hz.sub hz').abs ((hz.sub hb).abs.add (hz'.sub hb).abs)
    intro x
    change |a z.1 x - a z.2 x| ≤ |a z.1 x - b x| + |a z.2 x - b x|
    rw [abs_sub_comm (a z.2 x)]
    exact abs_sub_le _ _ _

/-- Restrict to the support window before using the density. The extensions of
the approximants need not be smooth on the rest of the domain. -/
theorem chart_measure (hk : 1 ≤ k) (hΩ : IsOpen Ω)
    {U V : Set (TW2.Space n)} (hU : TW2.Interior U (coord n ⁻¹' Ω))
    (hV : TW2.Interior V U) {f : Point n → ℝ} (hf : TW2.SmoothK k U (f ∘ coord n))
    (φ : C_c(Ω, ℝ)) (ψ : TW2.FieldFn n) (hs : tsupport ψ ⊆ V)
    (he : ∀ x : Ω, ψ (chart Ω x) = φ x) :
    Integrable φ (smoothMeasure k Ω f) ∧
    (∫ x, φ x ∂smoothMeasure k Ω f) = ∫ y in V, ψ y * TW2.F k (f ∘ coord n) y := by
  let _ : IsFiniteMeasureOnCompacts (dx Ω) := IsFiniteMeasureOnCompacts.comap'
    volume continuous_subtype_val (MeasurableEmbedding.subtype_coe hΩ.measurableSet)
  let S := chart Ω ⁻¹' V
  let K := chart Ω ⁻¹' closure V
  have hK : IsCompact K := chart_compact hΩ hV.compact (hV.inside.trans hU.sub)
  have hSK : S ⊆ K := preimage_mono subset_closure
  have hS : MeasurableSet S := hV.isOpen.measurableSet.preimage
    (chartEmbed hΩ).continuous.measurable
  have hφ : Function.support φ ⊆ S := by
    intro x hx
    apply hs
    apply subset_closure
    exact Function.mem_support.mpr (by rw [he]; exact hx)
  let g (x : Ω) := F k f x.val
  have hg : ContinuousOn g K := by
    have h := (TW2.continuous_F hU.isOpen hf.1 k).comp
      (chartEmbed hΩ).continuous.continuousOn (show MapsTo (chart Ω) K U from fun _ hx =>
        hV.inside hx)
    apply h.congr
    intro x _
    rw [Function.comp_apply, F_comp, chart, ContinuousLinearEquiv.apply_symm_apply]
  have hm := ((hg.mono hSK).aemeasurable (μ := dx Ω) hS).ennreal_ofReal
  have ht : ∀ᵐ x ∂(dx Ω).restrict S, ENNReal.ofReal (g x) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have heq : ∀ᵐ x ∂(dx Ω).restrict S, (ENNReal.ofReal (g x)).toReal • φ x = φ x * g x := by
    filter_upwards [ae_restrict_mem hS] with x hx
    have hn : 0 ≤ TW2.F k (f ∘ coord n) (chart Ω x) :=
      (hf.2 _ (hV.sub hx)).2 k hk le_rfl
    rw [F_comp, chart, ContinuousLinearEquiv.apply_symm_apply] at hn
    rw [ENNReal.toReal_ofReal (show 0 ≤ g x from hn), smul_eq_mul, mul_comm]
  constructor
  · rw [← integrableOn_iff_integrable_of_support_subset hφ, IntegrableOn, smoothMeasure,
      restrict_withDensity hS, integrable_withDensity_iff_integrable_smul₀' hm ht,
      integrable_congr heq]
    exact ((φ.continuous.continuousOn.mul hg).integrableOn_compact hK).mono_set hSK
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
        (fun x hx => by_contra fun hn => hx (hφ hn)),
      smoothMeasure, restrict_withDensity hS, integral_withDensity_eq_integral_toReal_smul₀ hm ht,
      integral_congr_ae heq, ← chart_integral hΩ (hV.sub.trans hU.sub)]
    simp only [he]
    simp only [F_comp, g, chart, ContinuousLinearEquiv.apply_symm_apply, S]

private theorem tests_transfer (hk : 1 ≤ k) (hΩ : IsOpen Ω) (ht : EuclideanTests n k)
    (hu : Phi k u) (hw : Approximates k u w) (φ : C_c(Ω, ℝ)) :
    (∀ᶠ i in atTop, Integrable φ (smoothMeasure k Ω (w i))) ∧
    CauchySeq (fun i => ∫ x, φ x ∂smoothMeasure k Ω (w i)) := by
  obtain ⟨ψ,hψ,hc,hs,he⟩ := chart_test hΩ φ
  have hO := hΩ.preimage (coord n).continuous
  obtain ⟨V,hV,hsV⟩ := TW2.inside_window hO hc hs
  obtain ⟨U,hU,hVU⟩ := TW2.inside_window hO hV.compact hV.inside
  have hV' : TW2.Interior V U := ⟨hV.isOpen,hV.compact,hVU⟩
  have hi := chart_smooth hΩ hw hU
  have h := hi.mono fun _ hi => chart_measure hk hΩ hU hV' hi.1 φ ψ hsV he
  obtain ⟨hb,hd⟩ := chart_L1 hk hΩ hu hw hU
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete
    (ht hU.isOpen hV' _ hi hb hd ψ hψ hsV)
  exact ⟨h.mono fun _ hi => hi.1, (ha.congr' (h.mono fun _ hi => hi.2.symm)).cauchySeq⟩

theorem smoothLimit_of_tests (hk : 1 ≤ k) (hΩ : IsOpen Ω) (ht : EuclideanTests n k) :
    TW2.SmoothLimit k Ω := by
  intro u hu w hw
  exact weak_of_tests hΩ (fun φ => (tests_transfer hk hΩ ht hu hw φ).1)
    (fun φ => (tests_transfer hk hΩ ht hu hw φ).2)

end Hessian
