import Hessian.RegChartSpace

/-! Smooth densities and compact upper bounds for Hessian measures in
the coordinates of the proportionality lemma. The coordinate change
preserves volume and the elementary symmetric functions of the Hessian. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Reg
open TW2Bridge ClassicalBounds Conditional

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)
local notation "D" => (univ : Set (Point (Fintype.card (Unit ⊕ ι))))

private def pullFn (f : Y → ℝ) : Point N → ℝ :=
  (f ∘ changeBasis ι) ∘ (coord N).symm

private theorem pull_F (f : Y → ℝ) (x : D) :
    Hessian.F k (pullFn f) x.val = ClassicalBounds.F k f (spaceChart ι x) := by
  have he : pullFn f ∘ coord N = f ∘ changeBasis ι := by
    ext y
    simp [pullFn]
  have h := F_comp k (pullFn f) ((coord N).symm x.val)
  rw [he, ContinuousLinearEquiv.apply_symm_apply, changeBasis_F] at h
  exact h.symm

omit [DecidableEq ι] in
private theorem space_lintegral {K : Set Y} (hK : IsCompact K) (a : Y → ℝ≥0∞) :
    (∫⁻ y in K, a y) =
      ∫⁻ x in spaceChart ι ⁻¹' K, a (spaceChart ι x) ∂dx D := by
  rw [← ((space_volume ι).restrict_preimage hK.measurableSet).map_eq,
    (spaceChart ι).measurableEmbedding.lintegral_map]

private theorem pull_approximates {u : FieldOn D} {f : ℕ → Y → ℝ} {g : Y → ℝ}
    (hs : ∀ m, good k (f m))
    (he : ∀ᵐ x ∂dx D, u x = (g (spaceChart ι x) : EReal))
    (hl : LocalL1 volume (fun m x => ↑(f m x)) (fun x => ↑(g x))) :
    Approximates k u (fun m => pullFn (f m)) := by
  constructor
  · intro K hK
    have hK' := hK.image (spaceChart ι).continuous
    refine (hl _ hK').congr' (Eventually.of_forall fun m => ?_)
    rw [space_lintegral hK', preimage_image_eq K (spaceChart ι).injective]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with x hx
    rw [hx]
    rfl
  · intro _ _
    refine Eventually.of_forall fun m x _ => ⟨?_, ?_⟩
    · exact (((hs m).two.comp (changeBasis ι).contDiff).comp
        (coord N).symm.contDiff).contDiffAt
    · intro l _ hlk
      change 0 ≤ Hessian.F l (pullFn (f m)) x.val
      rw [pull_F (f m) x]
      exact (hs m).sign hlk _

/-- The compact upper bound needed for the highest order in Lemma 3.1
follows from the graph of the limiting field alone. -/
theorem smooth_upper {u : FieldOn D} {μ : Measure D} (hg : HasHessian k u μ)
    {f : ℕ → Y → ℝ} {g : Y → ℝ} (hs : ∀ m, good k (f m))
    (he : ∀ᵐ x ∂dx D, u x = (g (spaceChart ι x) : EReal))
    (hl : LocalL1 volume (fun m x => ↑(f m x)) (fun x => ↑(g x))) :
    ∃ ν : ℕ → Measure Y, (∀ m, IsFiniteMeasureOnCompacts (ν m)) ∧
      (∀ m K, IsCompact K → (ν m).real K = ∫ x in K, ClassicalBounds.F k (f m) x) ∧
      UpperOnCompacts ν (μ.map (spaceChart ι)) := by
  let ν := fun m => volume.withDensity (fun x => ENNReal.ofReal (ClassicalBounds.F k (f m) x))
  have hv (m : ℕ) (K : Set Y) (hK : IsCompact K) :
      ν m K = ENNReal.ofReal (∫ x in K, ClassicalBounds.F k (f m) x) := by
    rw [show ν m K = _ from withDensity_apply _ hK.measurableSet]
    exact (ofReal_integral_eq_lintegral_ofReal
      (((hs m).cF k).continuousOn.integrableOn_compact hK)
      (Eventually.of_forall ((hs m).sign le_rfl))).symm
  refine ⟨ν, ?_, ?_, ?_⟩
  · intro m
    constructor
    intro K hK
    rw [hv m K hK]
    exact ENNReal.ofReal_lt_top
  · intro m K hK
    rw [Measure.real, hv m K hK, ENNReal.toReal_ofReal]
    exact integral_nonneg ((hs m).sign le_rfl)
  · intro K hK
    have hw := (hg.weak _ (pull_approximates hs he hl)).1 _
      ((spaceChart ι).isCompact_preimage.mpr hK)
    have hid (m : ℕ) : ν m K = smoothMeasure k D (pullFn (f m)) (spaceChart ι ⁻¹' K) := by
      rw [show ν m K = _ from withDensity_apply _ hK.measurableSet,
        space_lintegral hK, smoothMeasure,
        withDensity_apply _ (hK.measurableSet.preimage (spaceChart ι).measurable)]
      simp_rw [pull_F]
    simp only [hid, Measure.map_apply (spaceChart ι).measurable hK.measurableSet]
    exact hw

end Hessian.Reg
