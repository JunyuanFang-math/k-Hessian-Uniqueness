import SectionFive

/-! For k = 1, simultaneous regularization of two ordered fields which
agree near the boundary produces smooth compactly supported differences.
Linearity of the Laplacian and local weak convergence bound the total
variation of their Laplacians. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
namespace LinearPair
variable {n : ℕ} {Ω : Set (Point n)} {S : IntegrationLimit.Smoothing 1 Ω}
    {u : FieldOn Ω} {μ : Measure Ω} {L : Set Ω} {d : ℝ≥0∞}

private theorem laplace_bound (S : IntegrationLimit.Smoothing 1 Ω) (ho : IsOpen Ω)
    (hu : HasHessian 1 u μ) (hL : IsCompact L) (hd : d ≠ ∞) (hm : μ univ ≤ d) :
    ∀ᶠ i in atTop, (∀ x ∈ Subtype.val '' L, 0 ≤ F 1 (S.reg u i) x) ∧
      (∫ x in Subtype.val '' L, F 1 (S.reg u i) x) ≤ d.toReal + 1 := by
  have h := hu.weak _ (S.approx hu)
  have hlt : μ L < d + 1 := lt_of_le_of_lt ((measure_mono (subset_univ L)).trans hm)
    (ENNReal.lt_add_right hd one_ne_zero)
  filter_upwards [S.cone hu hL, ((limsup_le_iff).mp (h.1 L hL)) _ hlt] with i hcone hi
  have hpos (x) (hx : x ∈ Subtype.val '' L) : 0 ≤ F 1 (S.reg u i) x := hcone x hx 1 le_rfl le_rfl
  have he : smoothMeasure 1 Ω (S.reg u i) L =
      ENNReal.ofReal (∫ x in Subtype.val '' L, F 1 (S.reg u i) x) := by
    simpa using SmoothIBP.smooth_patch ho hL ((S.smooth hu i).of_le (by norm_num)) hpos
      (f := fun _ => 1) continuous_const (fun _ _ => zero_le_one)
  have hfin := ENNReal.add_ne_top.mpr ⟨hd,ENNReal.one_ne_top⟩
  have hle := (ENNReal.ofReal_le_iff_le_toReal hfin).mp (he.ge.trans hi.le)
  rw [ENNReal.toReal_add hd ENNReal.one_ne_top,ENNReal.toReal_one] at hle
  exact ⟨hpos,hle⟩

private theorem variation {f g : Point n → ℝ} {K : Set (Point n)}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hp : ∀ x ∈ K, 0 ≤ F 1 f x) (hq : ∀ x ∈ K, 0 ≤ F 1 g x)
    (he : ∀ x ∉ K, g x = f x) :
    (∫ x, |F 1 (g - f) x|) ≤ (∫ x in K, F 1 g x) + (∫ x in K, F 1 f x) := by
  have hdiff (x) : F 1 (g - f) x = F 1 g x - F 1 f x := by
    simp only [F,SmoothIBP.hess_diff hf hg,Sigma.sigma_one,Matrix.trace_sub]
  have hout (x) (hx : x ∉ K) : |F 1 (g - f) x| = 0 := by
    have e : g =ᶠ[𝓝 x] f := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact he y hy
    rw [hdiff]
    unfold F hessian
    rw [(e.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ),sub_self,abs_zero]
  have fg := (SmoothIBP.continuous_F 1 (hg.sub hf)).abs.continuousOn.integrableOn_compact
    (μ := volume) hK
  have fi := (SmoothIBP.continuous_F 1 hf).continuousOn.integrableOn_compact (μ := volume) hK
  have gi := (SmoothIBP.continuous_F 1 hg).continuousOn.integrableOn_compact (μ := volume) hK
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,← integral_add gi fi]
  refine setIntegral_mono_on fg (gi.add fi) hK.measurableSet ?_
  intro x hx
  change |F 1 (g - f) x| ≤ F 1 g x + F 1 f x
  rw [hdiff]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hp x hx),abs_of_nonneg (hq x hx)])

private theorem integral_patch (ho : IsOpen Ω) (hL : IsCompact L) (f : Point n → ℝ) :
    (∫ x in Subtype.val '' L, f x) = ∫ x in L, f x.val ∂dx Ω := by
  have emb := ho.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hs : Subtype.val '' L ⊆ Set.range (Subtype.val : Ω → Point n) := image_subset_range _ _
  rw [← emb.integral_map (μ := (dx Ω).restrict L) f]
  have e : (dx Ω).restrict L =
      (dx Ω).restrict ((Subtype.val : Ω → Point n) ⁻¹' (Subtype.val '' L)) := by
    rw [Set.preimage_image_eq _ Subtype.val_injective]
  rw [e, ← Measure.restrict_map emb.measurable (emb.measurableSet_image' hL.measurableSet),
    dx, emb.map_comap, Measure.restrict_restrict_of_subset hs]

private theorem averages (S : IntegrationLimit.Smoothing 1 Ω) (ho : IsOpen Ω)
    (hu : HasHessian 1 u μ) (hL : IsCompact L) :
    Tendsto (fun i => ∫ x in L, S.reg u i x.val ∂dx Ω) atTop
      (𝓝 (∫ x in L, (u x).toReal ∂dx Ω)) := by
  let _ := Locality.finite_dx ho
  refine tendsto_integral_of_L1 _ (hu.integrable L hL).aestronglyMeasurable ?_ ?_
  · exact Eventually.of_forall fun i =>
      ((S.smooth hu i).continuous.comp continuous_subtype_val).continuousOn.integrableOn_compact hL
  · simpa only [EReal.toReal_coe,ofReal_norm,← Real.norm_eq_abs] using
      (S.approx hu).1 L hL

end LinearPair
open LinearPair

/-- Ordered fields with compactly supported difference admit nonnegative
smooth differences whose Laplacians are uniformly bounded in L¹. -/
theorem linear_pair {n : ℕ} {Ω : Set (Point n)} (hn : 1 ≤ n) (ho : IsOpen Ω)
    {a b : FieldOn Ω} (ha : Phi 1 a) (hb : Phi 1 b) (hle : a ≤ b)
    (hs : ∃ K, IsCompact K ∧ ∀ x ∉ K, a x = b x) {d : ℝ≥0∞} (hd : d ≠ ∞)
    (hma : hessianMeasure 1 a univ ≤ d) (hmb : hessianMeasure 1 b univ ≤ d) :
    ∃ g : ℕ → Point n → ℝ, (∀ᶠ i in atTop, ContDiff ℝ 2 (g i) ∧ (∀ x, 0 ≤ g i x) ∧
      (∃ K : Set (Point n), IsCompact K ∧ K ⊆ Ω ∧ ∀ x ∉ K, g i x = 0) ∧
      (∫ x, |F 1 (g i) x|) ≤ 2 * (d.toReal + 1)) ∧
    ∀ E : Set Ω, IsCompact E →
      Tendsto (fun i => ∫ x in Subtype.val '' E, g i x) atTop
        (𝓝 (∫ x in E, ((b x).toReal - (a x).toReal) ∂dx Ω)) := by
  let _ := ho.locallyCompactSpace
  let _ := Locality.finite_dx ho
  let E := CompactExhaustion.choice Ω
  let S := Mollification.smoothing ho E (Mollification.cone_reg hn ho E)
  have C := (local_laws le_rfl hn ho).1.calculus ho
  have A := C.graph ha
  have B := C.graph hb
  obtain ⟨K,hK,he⟩ := hs
  obtain ⟨L,hL,hin,_⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  refine ⟨fun i => S.reg b i - S.reg a i,?_,?_⟩
  · filter_upwards [S.support A B K hK he L hL hin, S.ordered A B hle L hL,
      laplace_bound S ho A hL hd hma,laplace_bound S ho B hL hd hmb] with i hi hj hu hv
    have af : ContDiff ℝ 2 (S.reg a i) := (S.smooth A i).of_le (by norm_num)
    have bf : ContDiff ℝ 2 (S.reg b i) := (S.smooth B i).of_le (by norm_num)
    have hc := hL.image continuous_subtype_val
    refine ⟨bf.sub af,?_,⟨_,hc,?_,fun x hx => sub_eq_zero.mpr (hi x hx)⟩,?_⟩
    · intro x
      by_cases hx : x ∈ Subtype.val '' L
      · exact sub_nonneg.mpr (hj x hx)
      · exact le_of_eq (sub_eq_zero.mpr (hi x hx)).symm
    · rintro _ ⟨x,_,rfl⟩
      exact x.property
    · exact (variation hc af bf hu.1 hv.1 hi).trans ((add_le_add hv.2 hu.2).trans_eq
        (two_mul _).symm)
  · intro T hT
    rw [integral_sub (B.integrable T hT) (A.integrable T hT)]
    apply ((averages S ho B hT).sub (averages S ho A hT)).congr'
    filter_upwards with i
    rw [integral_patch ho hT]
    exact (integral_sub
      (((S.smooth B i).continuous.comp continuous_subtype_val).continuousOn.integrableOn_compact
        (μ := dx Ω) hT)
      (((S.smooth A i).continuous.comp continuous_subtype_val).continuousOn.integrableOn_compact
        (μ := dx Ω) hT)).symm

end Hessian.Verified
