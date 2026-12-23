import StabilityCompact
import StabilityClosure
import StabilityLimit

/-! Local compactness for the class Φᵏ on any open subset of ℝⁿ. Only
local L¹ bounds are assumed. The diagonal approximation uses the smooth
sequences supplied by the constructed Hessian measure. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
variable {n k : ℕ} {Ω : Set (Point n)}

theorem smooth_local_compactness (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen Ω)
    {p : ℕ → Point n → ℝ}
    (hp : ∀ K : Set (Point n), IsCompact K → K ⊆ Ω → ∀ᶠ i in atTop, ∀ x ∈ K,
      ContDiffAt ℝ 2 (p i) x ∧ closedCone k (hessian (p i) x))
    (hb : ∀ K : Set (Point n), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ᶠ i in atTop, (∫ x in K, |p i x|) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : FieldOn Ω, Phi k v ∧
      LocalL1 (dx Ω) (fun i x => ↑(p (φ i) x.val)) v := by
  obtain ⟨φ,hφ,hc⟩ := smooth_compact hk hkn ho hp hb
  have hp' (K) (hK : IsCompact K) (hs : K ⊆ Ω) :=
    hφ.tendsto_atTop.eventually (hp K hK hs)
  have hi (K) (hK : IsCompact K) (hs : K ⊆ Ω) :
      ∀ᶠ i in atTop, IntegrableOn (p (φ i)) K volume := by
    filter_upwards [hp' K hK hs] with i hi
    have hcon : ContinuousOn (p (φ i)) K :=
      fun x hx => (hi x hx).1.continuousAt.continuousWithinAt
    exact hcon.integrableOn_compact hK
  obtain ⟨f,_,hf,ht⟩ := InteriorLimit.local_limit ho hi hc
  obtain ⟨v,hv,he⟩ := smooth_closure hk hkn ho hp' hf ht
  refine ⟨φ,hφ,v,hv,?_⟩
  intro K hK
  have hL := hK.image continuous_subtype_val
  have hs : Subtype.val '' K ⊆ Ω := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hl := ENNReal.tendsto_ofReal (ht _ hL hs)
  rw [ENNReal.ofReal_zero] at hl
  apply hl.congr'
  filter_upwards [hi _ hL hs] with i hi'
  have hd : IntegrableOn (fun x => |p (φ i) x - f x|) (Subtype.val '' K) volume :=
    (hi'.sub (hf _ hL hs)).integrable.abs
  rw [ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall fun _ => abs_nonneg _)]
  rw [SmoothIBP.volume_patch ho hK]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with x hx
  simp only [hx,EReal.toReal_coe]

private theorem select_smooth (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen Ω)
    {s : ℕ → FieldOn Ω} (hs : ∀ i, Phi k (s i)) :
    ∃ p : ℕ → Point n → ℝ,
      (∀ K : Set (Point n), IsCompact K → K ⊆ Ω → ∀ᶠ i in atTop, ∀ x ∈ K,
        ContDiffAt ℝ 2 (p i) x ∧ closedCone k (hessian (p i) x)) ∧
      ∀ K : Set Ω, IsCompact K → Tendsto (fun i =>
        ∫⁻ x in K, ENNReal.ofReal |p i x.val - (s i x).toReal| ∂dx Ω) atTop (𝓝 0) := by
  let _ := ho.locallyCompactSpace
  let E := CompactExhaustion.choice Ω
  choose u ha using fun i => (hessian_graph hk hkn ho (hs i)).approx
  have hex (i : ℕ) : ∃ j, (∀ x ∈ E i, ContDiffAt ℝ 2 (u i j) x.val ∧
      closedCone k (hessian (u i j) x.val)) ∧
      (∫⁻ x in E i, ENNReal.ofReal |u i j x.val - (s i x).toReal| ∂dx Ω) ≤
        ENNReal.ofReal (stepSize i) := by
    have ht := ENNReal.tendsto_nhds_zero.mp ((ha i).1 _ (E.isCompact i)) _
      (ENNReal.ofReal_pos.mpr (stepSize_pos i))
    simpa only [EReal.toReal_coe] using (((ha i).2 _ (E.isCompact i)).and ht).exists
  choose j hj he using hex
  refine ⟨fun i => u i (j i),?_,?_⟩
  · intro K hK hS
    obtain ⟨m,hm⟩ := E.exists_superset_of_isCompact (InteriorLimit.compact_preimage hK hS)
    filter_upwards [eventually_ge_atTop m] with i hi x hx
    exact hj i ⟨x,hS hx⟩ (E.subset hi (hm hx))
  · intro K hK
    obtain ⟨m,hm⟩ := E.exists_superset_of_isCompact hK
    have ht := ENNReal.tendsto_ofReal
      (show Tendsto stepSize atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop m] with i hi
    exact (lintegral_mono_set (hm.trans (E.subset hi))).trans (he i)

/-- Compactness in local L¹, independent of the boundary condition,
the mass of the Hessian measures, or the shape of the open set. -/
theorem local_compactness (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen Ω)
    {s : ℕ → FieldOn Ω} (hs : ∀ i, Phi k (s i))
    (hb : ∀ K : Set Ω, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i,
      (∫⁻ x in K, ENNReal.ofReal |(s i x).toReal| ∂dx Ω) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v, Phi k v ∧ LocalL1 (dx Ω) (s ∘ φ) v := by
  obtain ⟨p,hp,he⟩ := select_smooth hk hkn ho hs
  have bound (K : Set (Point n)) (hK : IsCompact K) (hsK : K ⊆ Ω) :
      ∃ C : ℝ, ∀ᶠ i in atTop, (∫ x in K, |p i x|) ≤ C := by
    let L := (Subtype.val : Ω → Point n) ⁻¹' K
    have hL : IsCompact L := InteriorLimit.compact_preimage hK hsK
    have hKL : Subtype.val '' L = K := image_preimage_eq_of_subset (by rwa [Subtype.range_val])
    obtain ⟨C,hC,hb'⟩ := hb L hL
    refine ⟨(1+C).toReal,?_⟩
    filter_upwards [ENNReal.tendsto_nhds_zero.mp (he L hL) 1 one_pos,hp K hK hsK]
      with i hi hpi
    have hcont : ContinuousOn (p i) K := fun x hx =>
      (hpi x hx).1.continuousAt.continuousWithinAt
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
      (hcont.abs.aestronglyMeasurable hK.measurableSet)]
    apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hC⟩)
    rw [← hKL,SmoothIBP.volume_patch ho hL]
    refine le_trans ?_ (add_le_add hi (hb' i))
    have hm : Measurable (fun x => ENNReal.ofReal |(s i x).toReal|) :=
      (hs i).upper.measurable.ereal_toReal.norm.ennreal_ofReal
    rw [← lintegral_add_right _ hm]
    apply lintegral_mono
    intro x
    dsimp only
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [sub_zero] using abs_sub_le (p i x.val) (s i x).toReal 0
  obtain ⟨φ,hφ,v,hv,hvl⟩ := smooth_local_compactness hk hkn ho hp bound
  refine ⟨φ,hφ,v,hv,?_⟩
  intro K hK
  have ht := ((he K hK).comp hφ.tendsto_atTop).add (hvl K hK)
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) ?_
  have hsK : Subtype.val '' K ⊆ Ω := by rintro _ ⟨x,_,rfl⟩; exact x.property
  filter_upwards [hφ.tendsto_atTop.eventually (hp _ (hK.image continuous_subtype_val) hsK)]
    with i hi
  have hc : ContinuousOn (fun x : Ω => p (φ i) x.val) K := fun x hx =>
    ((hi _ (mem_image_of_mem _ hx)).1.continuousAt.comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  have hm : AEMeasurable (fun x => ENNReal.ofReal |p (φ i) x.val - (v x).toReal|)
      ((dx Ω).restrict K) :=
    ((hc.aemeasurable hK.measurableSet).sub
      hv.upper.measurable.ereal_toReal.aemeasurable).norm.ennreal_ofReal
  simp only [Function.comp_apply,EReal.toReal_coe]
  rw [← lintegral_add_right' _ hm]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),abs_sub_comm (p (φ i) x.val)]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)

end Hessian.Verified
