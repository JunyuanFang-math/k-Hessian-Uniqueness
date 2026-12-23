import Stability
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Approximation of finite data on open sets. Restrict the measure to a
compact exhaustion and regularize each restriction by a normalized bump
whose support is small enough to stay inside the open set. -/
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff Convolution
noncomputable section
namespace Hessian.Verified
variable {n : ℕ} {Ω : Set (Point n)}

namespace Density

variable (μ : Measure Ω) (K : Set Ω) (b : ContDiffBump (0 : Point n))

def smoothData (x : Point n) : ℝ := ∫ y : Ω in K, b.normed volume (y.val - x) ∂μ

theorem nonnegative (x : Point n) : 0 ≤ smoothData μ K b x :=
  integral_nonneg (fun _ => b.nonneg_normed _)

theorem supported : tsupport (smoothData μ K b) ⊆ cthickening b.rOut (Subtype.val '' K) := by
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  by_contra he
  apply hx
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  by_contra h
  have hball : y.val - x ∈ Function.support (b.normed volume) := h
  rw [b.support_normed_eq, mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at hball
  exact he (mem_cthickening_of_dist_le x y.val b.rOut _ ⟨y,hy,rfl⟩ hball.le)

variable [IsFiniteMeasure μ]

theorem smooth (ho : IsOpen Ω) (hK : IsCompact K) : ContDiff ℝ ∞ (smoothData μ K b) := by
  let ν := μ.map Subtype.val
  have he : smoothData μ K b =
      fun x => ∫ y in Subtype.val '' K, b.normed volume (y - x) ∂ν := by
    funext x
    unfold ν
    rw [ho.isOpenEmbedding_subtypeVal.measurableEmbedding.setIntegral_map,
      preimage_image_eq K Subtype.val_injective]
    rfl
  rw [he]
  exact ContDiff.parametric_integral (f := fun x y => b.normed volume (y - x))
    (hK.image continuous_subtype_val) (Subset.refl _) (measure_ne_top ν _)
    (b.contDiff_normed.comp (contDiff_snd.sub contDiff_fst))

theorem kernel_integrable :
    Integrable (fun z : Point n × Ω => b.normed volume (z.2.val - z.1)) (volume.prod μ) := by
  have hc : Continuous (fun z : Point n × Ω => b.normed volume (z.2.val - z.1)) :=
    b.continuous_normed.comp ((continuous_subtype_val.comp continuous_snd).sub continuous_fst)
  refine (integrable_prod_iff' hc.aestronglyMeasurable).2
    ⟨Eventually.of_forall fun y => b.integrable_normed.comp_sub_left y.val, ?_⟩
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (b.nonneg_normed _),
    integral_sub_left_eq_self, b.integral_normed]
  exact integrable_const _

theorem mass_identity :
    (∫ x, smoothData μ K b x) = μ.real K := by
  unfold smoothData
  rw [integral_integral_swap (f := fun x (y : Ω) => b.normed volume (y.val - x))
    (kernel_integrable (μ.restrict K) b)]
  simp_rw [integral_sub_left_eq_self, b.integral_normed]
  simp [measureReal_def]

theorem mass_le (ho : IsOpen Ω) :
    ((dx Ω).withDensity (fun x : Ω => ENNReal.ofReal (smoothData μ K b x.val))) univ ≤
      μ univ := by
  have he := ho.isOpenEmbedding_subtypeVal.measurableEmbedding
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← he.lintegral_map (fun x => ENNReal.ofReal (smoothData μ K b x)), dx, he.map_comap]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  have hi : Integrable (smoothData μ K b) := (kernel_integrable (μ.restrict K) b).integral_prod_left
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (nonnegative μ K b)),
    mass_identity, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ K)]
  exact measure_mono (subset_univ _)

variable {φ : Point n → ℝ} {C : ℝ}

theorem pair_integrable (hφ : Continuous φ) (hb : ∀ x, ‖φ x‖ ≤ C) :
    Integrable (fun z : Point n × Ω => b.normed volume (z.2.val - z.1) * φ z.1)
      (volume.prod μ) :=
  (kernel_integrable μ b).mul_bdd (hφ.comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall fun z => hb z.1)

def average (b : ContDiffBump (0 : Point n)) (φ : Point n → ℝ) (y : Point n) : ℝ :=
  ∫ x, b.normed volume (y - x) * φ x

theorem average_bound (hb : ∀ x, ‖φ x‖ ≤ C) (y : Point n) : ‖average b φ y‖ ≤ C := by
  have hi := ((b.integrable_normed (μ := volume)).comp_sub_left y).mul_const C
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun x => ?_)).trans_eq ?_
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (b.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_left (hb x) (b.nonneg_normed _)
  · rw [integral_mul_const, integral_sub_left_eq_self, b.integral_normed, one_mul]

theorem average_limit (hφ : Continuous φ) (y : Point n)
    {b : ℕ → ContDiffBump (0 : Point n)} (ht : Tendsto (fun i => (b i).rOut) atTop (𝓝 0)) :
    Tendsto (fun i => average (b i) φ y) atTop (𝓝 (φ y)) := by
  refine (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) ht hφ y).congr ?_
  intro i
  rw [convolution_lsmul_swap]
  rfl

theorem tested (ho : IsOpen Ω) (hK : IsCompact K) (hs : tsupport (smoothData μ K b) ⊆ Ω)
    (hφ : Continuous φ) (hb : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x : Ω, φ x.val ∂(dx Ω).withDensity
      (fun y : Ω => ENNReal.ofReal (smoothData μ K b y.val))) =
      ∫ y in K, average b φ y.val ∂μ := by
  have he := ho.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hmeas : Measurable (fun x : Ω => smoothData μ K b x.val) :=
    ((smooth μ K b ho hK).continuous.comp continuous_subtype_val).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (nonnegative μ K b _), smul_eq_mul]
  rw [← he.integral_map (fun x => smoothData μ K b x * φ x), dx, he.map_comap]
  have hout (x : Point n) (hx : x ∉ range (Subtype.val : Ω → Point n)) :
      smoothData μ K b x * φ x = 0 := by
    have hz : smoothData μ K b x = 0 := by
      by_contra h
      exact hx ⟨⟨x,hs (subset_tsupport _ h)⟩,rfl⟩
    rw [hz, zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  unfold smoothData average
  simp_rw [← integral_mul_const]
  exact integral_integral_swap (f := fun x (y : Ω) => b.normed volume (y.val - x) * φ x)
    (pair_integrable (μ.restrict K) b hφ hb)

theorem limit (ho : IsOpen Ω) (E : CompactExhaustion Ω)
    (B : ℕ → ContDiffBump (0 : Point n))
    (hs : ∀ i, tsupport (smoothData μ (E i) (B i)) ⊆ Ω)
    (ht : Tendsto (fun i => (B i).rOut) atTop (𝓝 0))
    (ψ : Ω → ℝ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun i => ∫ x, ψ x ∂(dx Ω).withDensity
      (fun y : Ω => ENNReal.ofReal (smoothData μ (E i) (B i) y.val))) atTop
        (𝓝 (∫ x, ψ x ∂μ)) := by
  let g := Function.extend Subtype.val ψ 0
  have hg : Continuous g := hc.continuous_extend_zero ho hψ
  have he (x : Ω) : g x.val = ψ x := Subtype.val_injective.extend_apply _ _ _
  obtain ⟨M,hM⟩ := (hc.extend_zero continuous_subtype_val).exists_bound_of_continuous hg
  let a (i : ℕ) : Ω → ℝ := (E i).indicator (fun y : Ω => average (B i) g y.val)
  have hlim : Tendsto (fun i => ∫ y, a i y ∂μ) atTop (𝓝 (∫ x, ψ x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M) _ (integrable_const M)
    · intro i
      filter_upwards with y
      by_cases hy : y ∈ E i
      · rw [show a i y = _ from indicator_of_mem hy _]
        exact average_bound (B i) hM _
      · rw [show a i y = 0 from indicator_of_notMem hy _, norm_zero]
        exact (norm_nonneg _).trans (hM y.val)
    · filter_upwards with y
      obtain ⟨j,hj⟩ := E.exists_mem y
      rw [← he y]
      refine (average_limit hg y.val ht).congr' ?_
      filter_upwards [eventually_ge_atTop j] with i hi
      symm
      exact indicator_of_mem (E.subset hi hj) _
    · intro i
      exact ((pair_integrable μ (B i) hg hM).integral_prod_right.indicator
        (E.isCompact i).measurableSet).aestronglyMeasurable
  refine hlim.congr fun i => ?_
  unfold a
  rw [integral_indicator (E.isCompact i).measurableSet,
    ← tested μ _ _ ho (E.isCompact i) (hs i) hg hM]
  simp only [he]

end Density

/-- Every finite nonnegative measure on an open set is a local weak limit of
smooth nonnegative densities compactly supported in the set. The mass of each
approximation is bounded by the mass of the prescribed measure. -/
theorem density_approx (ho : IsOpen Ω) (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃ f : ℕ → Point n → ℝ,
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) ∧ tsupport (f i) ⊆ Ω ∧
        (∀ x, 0 ≤ f i x)) ∧
      (∀ i, ((dx Ω).withDensity (fun x : Ω => ENNReal.ofReal (f i x.val))) univ ≤ μ univ) ∧
      ∀ ψ : Ω → ℝ, Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun i => ∫ x, ψ x ∂(dx Ω).withDensity (fun y : Ω => ENNReal.ofReal (f i y.val)))
          atTop (𝓝 (∫ x, ψ x ∂μ)) := by
  let _ := ho.locallyCompactSpace
  let E := CompactExhaustion.choice Ω
  have hE (i : ℕ) : IsCompact (Subtype.val '' E i) := (E.isCompact i).image continuous_subtype_val
  have hδ (i : ℕ) : ∃ δ : ℝ, 0 < δ ∧ cthickening δ (Subtype.val '' E i) ⊆ Ω :=
    (hE i).exists_cthickening_subset_open ho (by rintro _ ⟨x,_,rfl⟩; exact x.property)
  choose δ hpos hsub using hδ
  let r (i : ℕ) := min (δ i) (1 / ((i : ℝ) + 1))
  have hr (i : ℕ) : 0 < r i := lt_min (hpos i) (by positivity)
  let B (i : ℕ) : ContDiffBump (0 : Point n) :=
    ⟨r i / 2, r i, half_pos (hr i), half_lt_self (hr i)⟩
  have ht : Tendsto (fun i => (B i).rOut) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (hr i).le) (fun i => min_le_right _ _)
  let f (i : ℕ) := Density.smoothData μ (E i) (B i)
  have hs (i : ℕ) : tsupport (f i) ⊆ Ω :=
    (Density.supported μ (E i) (B i)).trans
      ((cthickening_mono (min_le_left _ _) _).trans (hsub i))
  refine ⟨f, ?_, fun i => Density.mass_le μ (E i) (B i) ho, Density.limit μ ho E B hs ht⟩
  intro i
  refine ⟨Density.smooth μ (E i) (B i) ho (E.isCompact i), ?_, hs i,
    Density.nonnegative μ (E i) (B i)⟩
  exact (hE i).cthickening.of_isClosed_subset (isClosed_tsupport _) (Density.supported μ (E i) (B i))

end Hessian.Verified
