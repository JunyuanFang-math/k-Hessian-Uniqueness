import Hessian.RegZoom
import Hessian.Liouville

/-! Weak convergence in Lemma 4.3 for smooth approximations on the whole
space. The limiting function may change sign and may have poles. -/
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff
noncomputable section
namespace Hessian.Reg
open TW2Bridge ClassicalBounds Conditional Liouville.Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)
local notation "D" => (univ : Set (Point (Fintype.card (Unit ⊕ ι))))

private def ballFn (f : Y → ℝ) : Point N → ℝ :=
  (f ∘ changeBasis ι) ∘ (coord N).symm

private theorem ballFn_op (f : Y → ℝ) (x : D) :
    Hessian.F k (ballFn f) x.val = op k f (spaceChart ι x) := by
  have he : ballFn f ∘ coord N = f ∘ changeBasis ι := by
    ext y
    simp [ballFn]
  have h := F_comp k (ballFn f) ((coord N).symm x.val)
  rw [he, ContinuousLinearEquiv.apply_symm_apply, changeBasis_F, ClassicalBounds.F,
      ← sig_pull] at h
  exact h.symm

omit [DecidableEq ι] in
/-- A real representative of an admissible field is locally integrable. -/
theorem ball_integrable (hk : 1 ≤ k) {b : FieldOn Y} {f : Y → ℝ}
    (hb : admissible k b) (he : ∀ᵐ y ∂volume, b y = (f y : EReal)) :
    LocallyIntegrable f volume := by
  have hi := (Approx.local_integrability hk isOpen_univ
    (show Phi k (b ∘ spaceChart ι) from hb)).2
  apply locallyIntegrable_iff.mpr
  intro K hK
  apply (((space_volume ι).restrict_preimage hK.measurableSet).integrable_comp_emb
    (spaceChart ι).measurableEmbedding).mp
  apply (hi _ ((spaceChart ι).isCompact_preimage.mpr hK)).integrable.congr
  filter_upwards [ae_restrict_of_ae ((space_volume ι).quasiMeasurePreserving.ae he)] with x hx
  simp only [Function.comp_apply, hx, EReal.toReal_coe]

private theorem ball_approx (hk : 1 ≤ k) {b : FieldOn Y} {f : Y → ℝ}
    (hb : admissible k b) (he : ∀ᵐ y ∂volume, b y = (f y : EReal))
    {m : ℕ → Y → ℝ} (hm : Liouville.Euclidean.Approximates k f m) :
    Hessian.Approximates k (b ∘ spaceChart ι) (fun i => ballFn (m i)) := by
  constructor
  · intro K hK
    obtain ⟨r,hr⟩ := (hK.image (spaceChart ι).continuous).isBounded.subset_ball 0
    let R := max r 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hs : K ⊆ (spaceChart ι) ⁻¹' ball 0 R :=
      image_subset_iff.mp (hr.trans (ball_subset_ball (le_max_left _ _)))
    have hi := ((ball_integrable hk hb he).integrableOn_isCompact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have ht := ENNReal.tendsto_ofReal (hm.2 R hR)
    rw [ENNReal.ofReal_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le)
    intro i
    have hmi : IntegrableOn (m i) (ball 0 R) volume := ((hm.1 i).1.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    dsimp only
    have hd : IntegrableOn (fun y => |m i y - f y|) (ball 0 R) volume := (hmi.sub hi).abs
    rw [ofReal_integral_eq_lintegral_ofReal hd
      (Eventually.of_forall (fun _ => abs_nonneg _))]
    rw [← ((space_volume ι).restrict_preimage measurableSet_ball).lintegral_comp_emb
      (spaceChart ι).measurableEmbedding]
    refine le_trans (lintegral_mono_set hs) (le_of_eq (lintegral_congr_ae ?_))
    filter_upwards [ae_restrict_of_ae ((space_volume ι).quasiMeasurePreserving.ae he)] with x hx
    simp only [Function.comp_apply, hx, EReal.toReal_coe]
    rfl
  · intro _ _
    refine Eventually.of_forall fun i x _ => ⟨?_, ?_⟩
    · exact ((((hm.1 i).1.of_le (by simp)).comp (changeBasis ι).contDiff).comp
        (coord N).symm.contDiff).contDiffAt
    · intro j hj hjk
      change 0 ≤ Hessian.F j (ballFn (m i)) x.val
      rw [ballFn_op (m i) x]
      exact ((hm.1 i).2 _).2 j hj hjk

/-- Weak continuity for every smooth admissible approximation in the
coordinates of the ball problem, including the lower bound on open sets. -/
theorem ball_weak (hk : 1 ≤ k) (hkn : k ≤ N) {b : FieldOn Y} {f : Y → ℝ}
    (hb : admissible k b) (he : ∀ᵐ y ∂volume, b y = (f y : EReal))
    {m : ℕ → Y → ℝ} (hm : Liouville.Euclidean.Approximates k f m) :
    LocalWeak (fun i => volume.withDensity (fun x => ENNReal.ofReal (op k (m i) x)))
      (spaceMeasure k b) := by
  have hg := hessian_graph hk hkn isOpen_univ (show Phi k (b ∘ spaceChart ι) from hb)
  have hw := hg.weak _ (ball_approx hk hb he hm)
  have hid (S : Set Y) (hS : MeasurableSet S) (i : ℕ) :
      volume.withDensity (fun x => ENNReal.ofReal (op k (m i) x)) S =
      smoothMeasure k D (ballFn (m i)) (spaceChart ι ⁻¹' S) := by
    rw [withDensity_apply _ hS, smoothMeasure,
      withDensity_apply _ (hS.preimage (spaceChart ι).measurable),
      ← ((space_volume ι).restrict_preimage hS).lintegral_comp_emb
        (spaceChart ι).measurableEmbedding]
    simp_rw [ballFn_op]
  constructor
  · intro K hK
    simp only [hid K hK.measurableSet, spaceMeasure,
      Measure.map_apply (spaceChart ι).measurable hK.measurableSet]
    exact hw.1 _ ((spaceChart ι).isCompact_preimage.mpr hK)
  · intro U hU
    simp only [hid U hU.measurableSet, spaceMeasure,
      Measure.map_apply (spaceChart ι).measurable hU.measurableSet]
    exact hw.2 _ (hU.preimage (spaceChart ι).continuous)

end Hessian.Reg
