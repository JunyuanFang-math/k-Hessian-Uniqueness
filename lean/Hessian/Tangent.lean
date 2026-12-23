import Hessian.Rescaling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Measure differentiation and passage to tangent measures in Lemma 4.2.
We use closed balls for differentiation and for mass bounds. Every fixed
compact set in the rescaled coordinates fits in the interior of one of
these balls. The normalization is any positive real sequence.
-/
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal
namespace Hessian.Tangent

noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]

variable (τ ν : Measure X)

/-- The finite representative of the Radon–Nikodym derivative. -/
def density (x : X) : ℝ := (τ.rnDeriv ν x).toReal

/-- Variation mass on a compact set via the Lebesgue decomposition. -/
def variation (x : X) (K : Set X) : ℝ :=
  (τ.singularPart ν).real K + ∫ y in K, ‖density τ ν y - density τ ν x‖ ∂ν

/-- Differentiation at x as used in (4.7), with the support condition. -/
def Good (x : X) : Prop :=
  (∀ᶠ r : ℝ in 𝓝[>] 0, 0 < ν.real (closedBall x r)) ∧
  Tendsto (fun r => variation τ ν x (closedBall x r) / ν.real (closedBall x r))
    (𝓝[>] 0) (𝓝 0)

variable [IsLocallyFiniteMeasure τ] [IsLocallyFiniteMeasure ν]

theorem ae_good : ∀ᵐ x ∂ν, Good τ ν x := by
  have hi : LocallyIntegrable (density τ ν) ν := fun x =>
    ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
      Measure.integrableOn_toReal_rnDeriv (isCompact_closedBall _ _).measure_lt_top.ne⟩
  let : IsFiniteMeasureOnCompacts (τ.singularPart ν) :=
    ⟨fun _ hK => (Measure.singularPart_le τ ν _).trans_lt hK.measure_lt_top⟩
  let v := Besicovitch.vitaliFamily ν
  filter_upwards [v.ae_eventually_measure_pos, v.ae_tendsto_average_norm_sub hi,
    Besicovitch.ae_tendsto_rnDeriv (τ.singularPart ν) ν,
    Measure.rnDeriv_eq_zero_of_mutuallySingular (Measure.mutuallySingular_singularPart τ ν)
      Measure.AbsolutelyContinuous.rfl] with x hpos hdiff hsing hzero
  have ht := Besicovitch.tendsto_filterAt ν x
  constructor
  · filter_upwards [ht.eventually hpos] with r hr
    exact ENNReal.toReal_pos hr.ne' (isCompact_closedBall x r).measure_lt_top.ne
  · have h := hdiff.comp ht
    change (τ.singularPart ν).rnDeriv ν x = 0 at hzero
    rw [hzero] at hsing
    have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsing
    simpa only [variation, add_div, Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_zero,
      zero_add, setAverage_eq, smul_eq_mul, measureReal_def, div_eq_inv_mul, mul_add] using h'.add h

/-- The variation mass controls every test function with the same bound,
including tests depending on the scale. -/
theorem test_bound (x : X) {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hf : Continuous f) (hs : ∀ y ∉ K, f y = 0)
    {C : ℝ} (hb : ∀ y, ‖f y‖ ≤ C) :
    ‖(∫ y, f y ∂τ) - density τ ν x * ∫ y, f y ∂ν‖ ≤ C * variation τ ν x K := by
  have hft : IntegrableOn f K τ := hf.continuousOn.integrableOn_compact hK
  have hfn : IntegrableOn f K ν := hf.continuousOn.integrableOn_compact hK
  have hd : IntegrableOn (density τ ν) K ν :=
    Measure.integrableOn_toReal_rnDeriv hK.measure_lt_top.ne
  have hid : (∫ y in K, f y ∂τ) =
      (∫ y in K, f y ∂τ.singularPart ν) + ∫ y in K, density τ ν y * f y ∂ν := by
    calc
      _ = ∫ y in K, f y ∂(τ.singularPart ν + ν.withDensity (τ.rnDeriv ν)) := by
          rw [Measure.singularPart_add_rnDeriv]
      _ = _ := by
          rw [Measure.restrict_add, integral_add_measure
            (hft.mono_measure (Measure.singularPart_le τ ν))
            (hft.mono_measure (Measure.withDensity_rnDeriv_le τ ν)),
            restrict_withDensity hK.measurableSet,
            integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
              (ae_restrict_of_ae (Measure.rnDeriv_lt_top τ ν))]
          rfl
  have hsing := norm_setIntegral_le_of_norm_le_const
    ((Measure.singularPart_le τ ν K).trans_lt hK.measure_lt_top) (fun y _ => hb y)
  have hc : Integrable (fun _ => density τ ν x) (ν.restrict K) :=
    integrableOn_const hK.measure_lt_top.ne
  have hbound : ‖(∫ y in K, density τ ν y * f y ∂ν) - density τ ν x *
        ∫ y in K, f y ∂ν‖ ≤ C * ∫ y in K, ‖density τ ν y - density τ ν x‖ ∂ν := by
    rw [← integral_const_mul, ← integral_sub (hd.mul_continuousOn hf.continuousOn hK)
      (Integrable.const_mul hfn _), ← integral_const_mul]
    apply norm_integral_le_of_norm_le ((Integrable.sub hd hc).norm.const_mul _)
    filter_upwards with y
    rw [← sub_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) hs,
      hid, add_sub_assoc, variation, mul_add]
  exact (norm_add_le _ _).trans (add_le_add hsing hbound)

/-- Coordinate change for blow-ups about x. -/
def zoom (x : X) (s : ℝ) (y : X) := s⁻¹ • (y - x)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem zoom_continuous (x : X) (s : ℝ) : Continuous (zoom x s) :=
  continuous_const.smul (continuous_id.sub continuous_const)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem zoom_ball (x : X) {s : ℝ} (hs : 0 < s) (R : ℝ) :
    zoom x s ⁻¹' closedBall 0 R = closedBall x (s * R) := by
  ext y
  simp only [mem_preimage, mem_closedBall, sub_zero, zoom, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs, dist_eq_norm]

/-- The positive factor c is the reciprocal of the denominator in (4.8). -/
def rescale (x : X) (s c : ℝ) (μ : Measure X) : Measure X :=
  ENNReal.ofReal c • μ.map (zoom x s)

omit [FiniteDimensional ℝ X] in
theorem rescale_mass (μ : Measure X) (x : X) {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (R : ℝ) :
    (rescale x s c μ).real (closedBall 0 R) = c * μ.real (closedBall x (s*R)) := by
  rw [rescale, measureReal_def, smul_apply,
    Measure.map_apply (zoom_continuous x s).measurable measurableSet_closedBall, zoom_ball x hs,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, measureReal_def]

omit [FiniteDimensional ℝ X] in
theorem rescale_integral (μ : Measure X) (x : X) {s c : ℝ} (hc : 0 ≤ c)
    {f : X → ℝ} (hf : Continuous f) :
    (∫ y, f y ∂rescale x s c μ) = c * ∫ y, f (zoom x s y) ∂μ := by
  rw [rescale, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul,
    integral_map (zoom_continuous x s).measurable.aemeasurable hf.aestronglyMeasurable]

/-- Estimate on one fixed rescaled ball without passage to the limit. -/
theorem rescale_bound (x : X) {s c R : ℝ} (hs : 0 < s) (hc : 0 ≤ c)
    {f : X → ℝ} (hf : Continuous f) (hsupp : tsupport f ⊆ closedBall 0 R)
    {C : ℝ} (hb : ∀ y, ‖f y‖ ≤ C) :
    ‖(∫ y, f y ∂rescale x s c τ) - density τ ν x * ∫ y, f y ∂rescale x s c ν‖ ≤
      C * (c * variation τ ν x (closedBall x (s*R))) := by
  have hf' := hf.comp (zoom_continuous x s)
  have hz : ∀ y ∉ closedBall x (s * R), f (zoom x s y) = 0 := by
    rw [← zoom_ball x hs]
    exact fun y hy => image_eq_zero_of_notMem_tsupport (fun h => hy (hsupp h))
  have hp := test_bound τ ν x (isCompact_closedBall _ _) hf' hz (fun y => hb (zoom x s y))
  rw [rescale_integral τ x hc hf, rescale_integral ν x hc hf, mul_left_comm (density τ ν x),
      ← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg hc, mul_left_comm C c]
  exact mul_le_mul_of_nonneg_left hp hc

/-- Local weak convergence, phrased on real-valued tests. -/
def Vague (μ : ℕ → Measure X) (β : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun j => ∫ y, f y ∂μ j) atTop (𝓝 (∫ y, f y ∂β))

/-- The local mass control needed for the rescaled variation estimate. -/
def Bounded (μ : ℕ → Measure X) : Prop :=
  ∀ R > (0:ℝ), ∃ M : ℝ, ∀ᶠ j in atTop, (μ j).real (closedBall 0 R) ≤ M

theorem rescale_finite (x : X) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    IsFiniteMeasureOnCompacts (rescale x s c τ) := by
  constructor
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine (measure_mono hR).trans_lt ?_
  rw [rescale, smul_apply, Measure.map_apply (zoom_continuous x s).measurable
    measurableSet_closedBall, zoom_ball x hs, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ _).measure_lt_top

/-- A continuous cutoff gives the mass bound, including for a dominated
sequence that is not yet known to converge. -/
theorem Vague.bounded_of_le {μ γ : ℕ → Measure X} {β : Measure X} (h : Vague μ β)
    (hfin : ∀ j, IsFiniteMeasureOnCompacts (μ j)) (hle : ∀ j, γ j ≤ μ j) :
    Bounded γ := by
  intro R _
  let f : X → ℝ := fun y => max 0 (R+1-‖y‖)
  have hf : Continuous f := continuous_const.max (continuous_const.sub continuous_norm)
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R+1))
    intro y hy
    rw [mem_closedBall, dist_zero_right]
    by_contra! hy'
    exact hy (max_eq_left (sub_nonpos.mpr hy'.le))
  refine ⟨(∫ y, f y ∂β) + 1, ?_⟩
  filter_upwards [(h f hf hs).eventually (gt_mem_nhds (lt_add_one _))] with j hj
  refine le_trans (ENNReal.toReal_mono
    (isCompact_closedBall _ _).measure_lt_top.ne (hle j _)) (le_trans ?_ hj.le)
  rw [← measureReal_def, ← integral_indicator_one measurableSet_closedBall]
  apply integral_mono ((integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne))
    (hf.integrable_of_hasCompactSupport hs)
  intro y
  by_cases hy : y ∈ closedBall (0 : X) R
  · rw [indicator_of_mem hy]
    change (1:ℝ) ≤ max 0 (R+1-‖y‖)
    rw [mem_closedBall, dist_zero_right] at hy
    exact le_max_of_le_right (by linarith)
  · rw [indicator_of_notMem hy]
    exact le_max_left _ _

variable {τ ν} {x : X} {s c : ℕ → ℝ} {β : Measure X}

omit [FiniteDimensional ℝ X] [IsLocallyFiniteMeasure τ] [IsLocallyFiniteMeasure ν] in
/-- The rescaled total variation vanishes on each fixed ball. The
normalizing factors c j need not be bounded. -/
theorem Good.variation_vanish (hx : Good τ ν x)
    (hs : ∀ j, 0 < s j) (hs0 : Tendsto s atTop (𝓝 0)) (hc : ∀ j, 0 ≤ c j)
    (hM : Bounded (fun j => rescale x (s j) (c j) ν)) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun j => c j * variation τ ν x (closedBall x (s j * R))) atTop (𝓝 0) := by
  obtain ⟨M, hM'⟩ := hM R hR
  have ht : Tendsto (fun j => s j * R) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hs0.mul_const R,
      Eventually.of_forall (fun j => mul_pos (hs j) hR)⟩
  have hlim := (hx.2.comp ht).mul_const M
  rw [zero_mul] at hlim
  have hn : ∀ j, 0 ≤ variation τ ν x (closedBall x (s j * R)) :=
    fun _ => add_nonneg measureReal_nonneg (integral_nonneg fun _ => norm_nonneg _)
  refine squeeze_zero' (Eventually.of_forall fun j => mul_nonneg (hc j) (hn j)) ?_ hlim
  filter_upwards [hM', ht.eventually hx.1] with j hj hpos
  rw [rescale_mass ν x (hs j) (hc j)] at hj
  simp only [Function.comp_apply]
  apply le_trans _ (mul_le_mul_of_nonneg_left hj (div_nonneg (hn j) hpos.le))
  rw [mul_left_comm, div_mul_cancel₀ _ hpos.ne']

theorem Good.test_vanish (hx : Good τ ν x)
    (hs : ∀ j, 0 < s j) (hs0 : Tendsto s atTop (𝓝 0)) (hc : ∀ j, 0 ≤ c j)
    (hM : Bounded (fun j => rescale x (s j) (c j) ν))
    {f : X → ℝ} (hf : Continuous f) (hcf : HasCompactSupport f) :
    Tendsto (fun j => (∫ y, f y ∂rescale x (s j) (c j) τ) -
      density τ ν x * ∫ y, f y ∂rescale x (s j) (c j) ν) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hcf.isCompact.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := hcf.exists_bound_of_continuous hf
  have ht := (hx.variation_vanish hs hs0 hc hM
    (lt_max_of_lt_right (b := R) one_pos)).const_mul C
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall ?_) ht
  exact fun j => rescale_bound τ ν x (hs j) (hc j) hf
    (hR.trans (closedBall_subset_closedBall (le_max_left _ _))) hC

/-- Every further measure differentiating at the same x has the expected
limit along the very same sequence of rescalings. -/
theorem Good.transfer (hx : Good τ ν x)
    (hs : ∀ j, 0 < s j) (hs0 : Tendsto s atTop (𝓝 0)) (hc : ∀ j, 0 ≤ c j)
    (hν : Vague (fun j => rescale x (s j) (c j) ν) β) :
    Vague (fun j => rescale x (s j) (c j) τ) (ENNReal.ofReal (density τ ν x) • β) := by
  have hM := hν.bounded_of_le (fun j => rescale_finite ν x (hs j) (c j)) (fun _ => le_rfl)
  intro f hf hf'
  have ht := (hx.test_vanish hs hs0 hc hM hf hf').add ((hν f hf hf').const_mul (density τ ν x))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (show 0 ≤ density τ ν x from
    ENNReal.toReal_nonneg), smul_eq_mul]
  simpa only [sub_add_cancel, zero_add] using ht

/-- If one rescaled Hessian measure is already known to converge and
dominates the common measure, the latter converges too. This removes the
need to extract another subsequence. -/
theorem Good.of_dominating (hx : Good τ ν x)
    (hs : ∀ j, 0 < s j) (hs0 : Tendsto s atTop (𝓝 0)) (hc : ∀ j, 0 ≤ c j)
    (hle : ν ≤ τ) (hd : 0 < density τ ν x)
    (hτ : Vague (fun j => rescale x (s j) (c j) τ) β) :
    Vague (fun j => rescale x (s j) (c j) ν) (ENNReal.ofReal (density τ ν x)⁻¹ • β) := by
  have hM : Bounded (fun j => rescale x (s j) (c j) ν) := by
    apply hτ.bounded_of_le (fun j => rescale_finite τ x (hs j) (c j))
    intro j K
    rw [rescale, rescale, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Measure.map_mono hle (zoom_continuous x (s j)).measurable K) zero_le
  intro f hf hf'
  have ht := ((hτ f hf hf').sub
    (hx.test_vanish hs hs0 hc hM hf hf')).const_mul (density τ ν x)⁻¹
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hd).le, smul_eq_mul]
  simpa only [sub_sub_cancel, inv_mul_cancel_left₀ hd.ne', sub_zero] using ht

theorem ae_density_ge_one (hle : ν ≤ τ) : ∀ᵐ x ∂ν, 1 ≤ density τ ν x := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν ν, Besicovitch.ae_tendsto_rnDeriv τ ν,
    Measure.rnDeriv_self ν, Measure.rnDeriv_lt_top τ ν] with x hν hτ hself hfin
  have h : ν.rnDeriv ν x ≤ τ.rnDeriv ν x :=
    le_of_tendsto_of_tendsto' hν hτ (fun r => ENNReal.div_le_div_right (hle _) _)
  rw [hself] at h
  simpa only [density, ENNReal.toReal_one] using ENNReal.toReal_mono hfin.ne h

/-- The simultaneous assertion of Lemma 4.2. For almost every x the
implication is valid for *all* choices of scales and limiting measure,
and all measures of the given countable family. -/
theorem ae_transfer_family (hle : ν ≤ τ) {ι : Type*} [Countable ι]
    (μ : ι → Measure X) [∀ i, IsLocallyFiniteMeasure (μ i)] :
    ∀ᵐ x ∂ν, 1 ≤ density τ ν x ∧ ∀ (s c : ℕ → ℝ), (∀ j, 0 < s j) →
      Tendsto s atTop (𝓝 0) → (∀ j, 0 ≤ c j) → ∀ γ : Measure X,
      Vague (fun j => rescale x (s j) (c j) τ) γ →
      ∃ β : Measure X, γ = ENNReal.ofReal (density τ ν x) • β ∧
      Vague (fun j => rescale x (s j) (c j) ν) β ∧
      ∀ i, Vague (fun j => rescale x (s j) (c j) (μ i))
        (ENNReal.ofReal (density (μ i) ν x) • β) := by
  have hall : ∀ᵐ x ∂ν, ∀ i, Good (μ i) ν x := ae_all_iff.mpr fun i => ae_good (μ i) ν
  filter_upwards [ae_good τ ν, ae_density_ge_one hle, hall] with x hx hd hμ
  refine ⟨hd, ?_⟩
  intro s c hs hs0 hc γ hγ
  have hpos := one_pos.trans_le hd
  have hν := hx.of_dominating hs hs0 hc hle hpos hγ
  refine ⟨_, ?_, hν, fun i => (hμ i).transfer hs hs0 hc hν⟩
  rw [smul_smul, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne',
    ENNReal.ofReal_one, one_smul]

/-- Compactly supported continuous tests determine a locally finite
measure. Approximate the indicator of K from its compact 1-neighborhood. -/
theorem Vague.unique {μ : ℕ → Measure X} (hτ : Vague μ τ) (hν : Vague μ ν) : τ = ν := by
  apply Measure.OuterRegular.ext_isOpen
  apply Measure.InnerRegularWRT.eq_of_innerRegularWRT_of_forall_eq Measure.Regular.innerRegular
    Measure.Regular.innerRegular
  intro K hK
  rcases K.eq_empty_or_nonempty with h|hne
  · simp [h]
  let f : ℕ → X → ℝ := fun n y => max 0 (1 - (n + 1 : ℝ) * infDist y K)
  have hf : ∀ n, Continuous (f n) := fun _ => continuous_const.max
    (continuous_const.sub (continuous_const.mul (continuous_infDist_pt K)))
  have hs : ∀ n, Function.support (f n) ⊆ cthickening 1 K := by
    intro n y hy
    apply thickening_subset_cthickening 1 K
    apply mem_thickening_iff.mpr
    apply (infDist_lt_iff hne).mp
    by_contra! h
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    exact hy (max_eq_left (by nlinarith))
  have hlim (ρ : Measure X) [IsLocallyFiniteMeasure ρ] :
      Tendsto (fun n => ∫ y, f n y ∂ρ) atTop (𝓝 (ρ.real K)) := by
    rw [← integral_indicator_one hK.measurableSet]
    apply tendsto_integral_of_dominated_convergence
      ((cthickening 1 K).indicator (fun _ => 1))
      (fun n => (hf n).aestronglyMeasurable)
      ((integrable_indicator_iff hK.cthickening.measurableSet).mpr
        (integrableOn_const hK.cthickening.measure_lt_top.ne))
    · intro n
      filter_upwards with y
      by_cases h : y ∈ cthickening 1 K
      · rw [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f n y from le_max_left _ _)]
        exact max_le zero_le_one (sub_le_self _ (mul_nonneg
          (add_nonneg (Nat.cast_nonneg n) zero_le_one) infDist_nonneg))
      · have hz : f n y = 0 := by by_contra hn; exact h (hs n hn)
        rw [indicator_of_notMem h, hz, norm_zero]
    · filter_upwards with y
      by_cases h : y ∈ K
      · simp [f, infDist_zero_of_mem h, indicator_of_mem h]
      rw [indicator_of_notMem h]
      have hp : 0 < infDist y K :=
        (infDist_pos_iff_notMem_closure hne).mp (by rwa [hK.isClosed.closure_eq])
      have ht : Tendsto (fun n : ℕ => (n:ℝ) * infDist y K) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hp
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
      exact (max_eq_left (by linarith : 1 - (n + 1 : ℝ) * infDist y K ≤ 0)).symm
  have heq : ∀ n, (∫ y, f n y ∂τ) = (∫ y, f n y ∂ν) := by
    intro n
    have hcf := HasCompactSupport.of_support_subset_isCompact hK.cthickening (hs n)
    exact tendsto_nhds_unique (hτ _ (hf n) hcf) (hν _ (hf n) hcf)
  exact (ENNReal.toReal_eq_toReal_iff' hK.measure_lt_top.ne hK.measure_lt_top.ne).mp
    (tendsto_nhds_unique ((hlim τ).congr' (Eventually.of_forall heq)) (hlim ν))

omit [FiniteDimensional ℝ X] [NormedSpace ℝ X] [BorelSpace X] in
theorem scaled_finite (μ : Measure X) [IsLocallyFiniteMeasure μ] (d : ℝ) :
    IsFiniteMeasureOnCompacts (ENNReal.ofReal d • μ) := by
  constructor
  intro K hK
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

open Hessian.Rescaling

variable {vol : ℕ → Measure X} {U V : ℕ → X → ℝ} {u v : X → ℝ}
    {H : (X → ℝ) → Measure X}

/-- Lemma 4.2 after the centered local L¹ limits and the corresponding
weak Hessian limits have been obtained. The Liouville hypotheses refer
only to the two limits. No tangent measure or pair identities are assumed. -/
theorem nonzero_pair [IsProbabilityMeasure (vol 0)]
    {σ : Measure X} [IsLocallyFiniteMeasure σ]
    [IsLocallyFiniteMeasure (H u)] [IsLocallyFiniteMeasure (H v)]
    (hτ : Good τ ν x) (hσ : Good σ ν x) (hle : ν ≤ τ) (ha : 0 < density τ ν x)
    (hs : ∀ j, 0 < s j) (hs0 : Tendsto s atTop (𝓝 0)) (hc : ∀ j, 0 ≤ c j)
    (hu : LocalL1 vol U u) (hv : LocalL1 vol V v)
    (hmeanu : ∀ j, (∫ y, U j y ∂vol 0) = 0)
    (hmeanv : ∀ j, (∫ y, V j y ∂vol 0) = 0)
    (hnorm : ∀ j, (∫ y, |U j y| ∂vol 0) + (∫ y, |V j y| ∂vol 0) = 1)
    (hU : Vague (fun j => rescale x (s j) (c j) τ) (H u))
    (hV : Vague (fun j => rescale x (s j) (c j) σ) (H v))
    (hlu : H u = 0 → ∃ a, ∀ᵐ y ∂vol 0, u y = a)
    (hlv : H v = 0 → ∃ b, ∀ᵐ y ∂vol 0, v y = b) :
    ∃ β : Measure X, IsLocallyFiniteMeasure β ∧ β ≠ 0 ∧
      Vague (fun j => rescale x (s j) (c j) ν) β ∧
      H u = ENNReal.ofReal (density τ ν x) • β ∧
      H v = ENNReal.ofReal (density σ ν x) • β ∧
      ∀ μ : Measure X, IsLocallyFiniteMeasure μ → Good μ ν x →
        Vague (fun j => rescale x (s j) (c j) μ) (ENNReal.ofReal (density μ ν x) • β) := by
  let β := ENNReal.ofReal (density τ ν x)⁻¹ • H u
  have hν : Vague (fun j => rescale x (s j) (c j) ν) β :=
    hτ.of_dominating hs hs0 hc hle ha hU
  let : IsFiniteMeasureOnCompacts β := scaled_finite (H u) _
  let : IsFiniteMeasureOnCompacts (ENNReal.ofReal (density σ ν x) • β) := scaled_finite β _
  have hp : H u = ENNReal.ofReal (density τ ν x) • β := by
    dsimp [β]
    rw [smul_smul, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
      ENNReal.ofReal_one, one_smul]
  have hq := hV.unique (hσ.transfer hs hs0 hc hν)
  exact ⟨β, inferInstance, nonzero_tangent hu hv hmeanu hmeanv hnorm hp hq hlu hlv,
    hν, hp, hq, fun _ _ h => h.transfer hs hs0 hc hν⟩

/-- The identification used in either branch of the density argument.
The PDE input here is weak continuity plus the change of variables for
the translated rescaled maximum, whenever it has a local L¹ limit. -/
theorem identifies_max [IsLocallyFiniteMeasure β] {m n t : ℕ → ℝ}
    (ρ : ℕ → Measure X) [∀ i, IsLocallyFiniteMeasure (ρ i)]
    (hρ : ∀ i, Good (ρ i) ν x)
    (hs : ∀ j, 0 < s j) (hs0 : Tendsto s atTop (𝓝 0)) (hc : ∀ j, 0 ≤ c j)
    (hν : Vague (fun j => rescale x (s j) (c j) ν) β)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hweak : ∀ (i : ℕ) (d : ℕ → ℝ) (w : X → ℝ),
      LocalL1 vol (fun j y =>
        uncenteredMax (U ∘ φ) (V ∘ φ) (m ∘ φ) (n ∘ φ) (t i) j y + d j) w →
      IsLocallyFiniteMeasure (H w) ∧
        Vague (fun j => rescale x (s (φ j)) (c (φ j)) (ρ i)) (H w)) :
    IdentifiesMax vol H β (U ∘ φ) (V ∘ φ) (m ∘ φ) (n ∘ φ) t (fun i => density (ρ i) ν x) := by
  intro i d w hw
  obtain ⟨hfin, hmax⟩ := hweak i d w hw
  let : IsFiniteMeasureOnCompacts (ENNReal.ofReal (density (ρ i) ν x) • β) := scaled_finite β _
  apply hmax.unique
  intro f hf hf'
  exact ((hρ i).transfer hs hs0 hc hν f hf hf').comp hφ.tendsto_atTop

end
end Hessian.Tangent

