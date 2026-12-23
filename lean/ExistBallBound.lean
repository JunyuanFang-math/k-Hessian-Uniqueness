import ExistArbitrary

/-! A local upper bound on the mass of every interior ball implies domination
by the prescribed continuous density. The covering argument is made in the
Euclidean metric. Both measures are localized before the change of coordinates. -/
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Verified
open TW2Bridge
variable {n : ℕ} {Ω : Set (Point n)}

namespace BallBound

/-- Inequalities on small open balls imply the corresponding inequality
on an arbitrary set of centers. No absolute continuity of μ is assumed. -/
theorem measure_le (μ ν : Measure (TW2.Space n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S : Set (TW2.Space n))
    (h : ∀ a ∈ S, ∃ R : ℝ, 0 < R ∧ ∀ r, 0 < r → r < R → μ (ball a r) ≤ ν (ball a r)) :
    μ S ≤ ν S := by
  apply (Besicovitch.vitaliFamily μ).measure_le_of_frequently_le ν
    Measure.AbsolutelyContinuous.rfl
  intro a ha
  obtain ⟨R,hR,hb⟩ := h a ha
  apply (Besicovitch.tendsto_filterAt μ a).frequently
  apply Eventually.frequently
  refine (nhdsGT_basis 0).eventually_iff.mpr ⟨R,hR,?_⟩
  intro r hr
  have hi : (⋂ t > r, ball a t) = closedBall a r := by
    ext y
    simp only [mem_iInter,mem_ball,mem_closedBall]
    constructor
    · intro hy
      by_contra! hgt
      exact (hy _ hgt).false
    · exact fun hy _ hgt => hy.trans_lt hgt
  have ht := tendsto_measure_biInter_gt (μ := ν) (s := ball a) (a := r)
    (fun _ _ => measurableSet_ball.nullMeasurableSet)
    (fun _ _ _ hij => ball_subset_ball hij)
    ⟨R,hr.2,measure_ne_top _ _⟩
  rw [hi] at ht
  apply ge_of_tendsto ht
  refine (nhdsGT_basis r).eventually_iff.mpr ⟨R,hr.2,?_⟩
  intro t ht'
  exact (measure_mono (closedBall_subset_ball ht'.1)).trans
    (hb t (hr.1.trans ht'.1) ht'.2)

/-- Transport the comparison of measures on a compact set to Euclidean
coordinates. The larger compact set keeps the target measure finite. -/
theorem compact_le (ho : IsOpen Ω) (μ ν : Measure Ω)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (K : Set Ω) (hK : IsCompact K)
    (h : ∀ a : TW2.Space n, coord n a ∈ Ω →
      ∃ R : ℝ, 0 < R ∧ ∀ r, 0 < r → r < R →
      μ ((Subtype.val : Ω → Point n) ⁻¹' (coord n '' ball a r)) ≤
      ν ((Subtype.val : Ω → Point n) ⁻¹' (coord n '' ball a r))) :
    μ K ≤ ν K := by
  let _ := ho.locallyCompactSpace
  obtain ⟨L,hL,hKL,_⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  let _ : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let _ : IsFiniteMeasure (ν.restrict L) := isFiniteMeasure_restrict.mpr hL.measure_lt_top.ne
  let e := (coord n).symm ∘ (Subtype.val : Ω → Point n)
  have he : IsOpenEmbedding e :=
    (coord n).symm.toHomeomorph.isOpenEmbedding.comp ho.isOpenEmbedding_subtypeVal
  have hs := (hK.image he.continuous).measurableSet
  suffices ((μ.restrict K).map e) (e '' K) ≤ ((ν.restrict L).map e) (e '' K) by
    rwa [Measure.map_apply he.continuous.measurable hs,
      Measure.map_apply he.continuous.measurable hs, preimage_image_eq _ he.injective,
      Measure.restrict_eq_self μ (Subset.refl K),
      Measure.restrict_eq_self ν (hKL.trans interior_subset)] at this
  apply measure_le
  rintro a ⟨x,hx,rfl⟩
  have hxa : coord n (e x) ∈ Ω := by simp [e]
  obtain ⟨R,hR,hb⟩ := h _ hxa
  obtain ⟨d,hd,hU⟩ := Metric.mem_nhds_iff.mp
    ((he.isOpenMap _ isOpen_interior).mem_nhds (mem_image_of_mem e (hKL hx)))
  refine ⟨min R d,lt_min hR hd,fun r hr hr' => ?_⟩
  have hin : e ⁻¹' ball (e x) r ⊆ L := by
    have hsub := (ball_subset_ball (hr'.trans_le (min_le_right _ _)).le).trans hU
    exact (preimage_mono hsub).trans (by rw [preimage_image_eq _ he.injective]; exact interior_subset)
  rw [Measure.map_apply he.continuous.measurable measurableSet_ball,
      Measure.map_apply he.continuous.measurable measurableSet_ball,
      Measure.restrict_eq_self ν hin]
  apply (Measure.restrict_le_self (μ := μ) (s := K) _).trans
  have h' := hb r hr (hr'.trans_le (min_le_left _ _))
  rw [ContinuousLinearEquiv.image_eq_preimage_symm] at h'
  exact h'

end BallBound

/-- If the mass on each interior Euclidean ball is bounded by its volume
times every positive upper bound for f there, then μ ≤ f dx. -/
theorem density_of_ball_bound (ho : IsOpen Ω) (μ : Measure Ω) (hμ : Radon μ)
    (f : Point n → ℝ) (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (h : ∀ (a : TW2.Space n) (r c : ℝ), 0 < r → 0 < c →
      coord n '' closedBall a r ⊆ Ω → (∀ x ∈ coord n '' ball a r, f x ≤ c) →
      μ ((Subtype.val : Ω → Point n) ⁻¹' (coord n '' ball a r)) ≤
        ENNReal.ofReal c * dx Ω ((Subtype.val : Ω → Point n) ⁻¹' (coord n '' ball a r))) :
    μ ≤ dataMeasure Ω f := by
  let _ := ho.locallyCompactSpace
  let _ := Locality.finite_dx ho
  let _ := hμ.1
  let _ := hμ.2.1
  let _ : IsLocallyFiniteMeasure (dataMeasure Ω f) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (hf.comp continuous_subtype_val)
  apply Measure.le_iff.mpr
  intro S hS
  rw [hS.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hKS => iSup_le fun hK => ?_
  apply le_trans _ (measure_mono hKS)
  have ht := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_id.mono_left
    (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))))
      (b := dx Ω K) (Or.inr hK.measure_lt_top.ne)
  have ht' := ht.const_add (dataMeasure Ω f K)
  rw [ENNReal.ofReal_zero,zero_mul,add_zero] at ht'
  apply ge_of_tendsto ht'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let ν := dataMeasure Ω f + ENNReal.ofReal ε • dx Ω
  let _ : IsFiniteMeasureOnCompacts ν := by
    constructor
    intro E hE
    unfold ν
    rw [add_apply, smul_apply, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr ⟨hE.measure_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE.measure_lt_top⟩
  change μ K ≤ ν K
  apply BallBound.compact_le ho μ ν K hK
  intro a ha
  let c := f (coord n a) + ε/2
  have hc : 0 < c := add_pos_of_nonneg_of_pos (hp _) (half_pos hε)
  have ha' : ∀ᶠ y in 𝓝 a, coord n y ∈ Ω ∧ f (coord n y) < c ∧ c < f (coord n y) + ε := by
    have ht := (hf.comp (coord n).continuous).continuousAt (x := a)
    have hΩ : ∀ᶠ y in 𝓝 a, coord n y ∈ Ω :=
      (coord n).continuous.continuousAt (ho.mem_nhds ha)
    exact hΩ.and
      ((ht.eventually_lt_const (show f (coord n a) < c by unfold c; linarith)).and
        ((ht.add_const ε).eventually_const_lt (show c < f (coord n a) + ε by unfold c; linarith)))
  obtain ⟨R,hR,hb⟩ := nhds_basis_closedBall.mem_iff.mp ha'
  refine ⟨R,hR,fun r hr hr' => ?_⟩
  have hi := closedBall_subset_closedBall (x := a) hr'.le
  have hsub : coord n '' closedBall a r ⊆ Ω := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hb (hi hy)).1
  have hup : ∀ x ∈ coord n '' ball a r, f x ≤ c := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hb (hi (ball_subset_closedBall hy))).2.1.le
  apply (h a r c hr hc hsub hup).trans
  let D := (Subtype.val : Ω → Point n) ⁻¹' (coord n '' ball a r)
  have hD : MeasurableSet D :=
    ((coord n).toHomeomorph.isOpenMap _ isOpen_ball).measurableSet.preimage
      continuous_subtype_val.measurable
  change ENNReal.ofReal c * dx Ω D ≤ ν D
  have hfm : Measurable (fun x : Ω => ENNReal.ofReal (f x.val)) :=
    (hf.comp continuous_subtype_val).measurable.ennreal_ofReal
  unfold ν
  rw [← setLIntegral_const,add_apply,smul_apply,
      smul_eq_mul,dataMeasure,withDensity_apply _ hD,← setLIntegral_const,
      ← lintegral_add_left hfm]
  apply setLIntegral_mono' hD
  rintro x ⟨y,hy,he⟩
  rw [← ENNReal.ofReal_add (hp _) hε.le, ← he]
  exact ENNReal.ofReal_le_ofReal (hb (hi (ball_subset_closedBall hy))).2.2.le

end Hessian.Verified
