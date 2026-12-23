import Hessian.RegSubmean
import Hessian.Conditional
import Hessian.Entire

/-! Recover convergence to minus infinity at every pole from volume-a.e.
convergence of the decreasing approximations in Section 3. -/
open MeasureTheory Filter Topology Metric Set
noncomputable section
namespace Hessian.Conditional
open ClassicalBounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- Decreasing smooth approximations with only volume-a.e. convergence. -/
def AERegularization (k : ℕ) (A : (Space ι → ℝ) → Prop) : Prop :=
  ∀ {f}, A f → Measurable f → (∀ᵐ x ∂volume, f x < 0) →
    LocallyIntegrable f volume ∧ ∃ u : ℕ → Space ι → ℝ, (∀ m, good k (u m)) ∧ Antitone u ∧
    ∀ᵐ x ∂volume, Tendsto (fun m => u m x) atTop (𝓝 (f x))

/-- At a pole, the upper semicontinuous representative is arbitrarily
negative on sufficiently small balls. Pass to the limit in each fixed
ball integral and apply the submean inequality at its center. -/
theorem at_pole {u : ℕ → Space ι → ℝ} {f : Space ι → ℝ} {v : FieldOn (Space ι)}
    (hk : 1 ≤ k) (hu : ∀ m, good k (u m)) (ha : Antitone u)
    (hi : LocallyIntegrable f volume)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun m => u m x) atTop (𝓝 (f x)))
    (hv : UpperSemicontinuous v) (he : ∀ᵐ x ∂volume, v x = (f x : EReal))
    {x : Space ι} (hx : v x = ⊥) : Tendsto (fun m => u m x) atTop atBot := by
  apply tendsto_atBot.mpr
  intro b
  have hb : v x < (↑(b - 1) : EReal) := by
    rw [hx]
    exact bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hv x _ hb)
  have hvol : 0 < volume.real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have hfi : IntegrableOn f (ball x r) volume :=
    (hi.integrableOn_isCompact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hlim : Tendsto (fun m => ∫ y in ball x r, u m y) atTop (𝓝 (∫ y in ball x r, f y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => |f y|)
      (fun m => (hu m).1.continuous.aestronglyMeasurable) hfi.abs ?_ (ae_restrict_of_ae hl)
    intro m
    apply ae_restrict_of_ae
    filter_upwards [hl] with y hy
    have hle : f y ≤ u m y :=
      le_of_tendsto hy ((eventually_ge_atTop m).mono fun i hi => ha hi y)
    rw [Real.norm_eq_abs, abs_of_neg ((hu m).2.1 y), abs_of_neg (hle.trans_lt ((hu m).2.1 y))]
    exact neg_le_neg hle
  have hbound : (∫ y in ball x r, f y) < volume.real (ball x r) * b := by
    calc
      _ ≤ ∫ _ in ball x r, b - 1 := by
        apply integral_mono_ae hfi (integrableOn_const measure_ball_lt_top.ne)
        filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_ball] with y hy hy'
        exact (EReal.coe_lt_coe_iff.mp (hy.symm.trans_lt (hball hy'))).le
      _ = volume.real (ball x r) * (b - 1) := by rw [setIntegral_const, smul_eq_mul]
      _ < _ := mul_lt_mul_of_pos_left (sub_lt_self _ zero_lt_one) hvol
  filter_upwards [hlim.eventually (gt_mem_nhds hbound)] with m hm
  exact (mul_le_mul_iff_right₀ hvol).mp ((good_submean hk (hu m) x hr).trans hm.le)

variable {A : (Space ι → ℝ) → Prop} {H : (Space ι → ℝ) → Measure (Space ι)}
    {P : (Space ι → ℝ) → Set (Space ι)} {B : FieldOn (Space ι) → Prop}
    {M : FieldOn (Space ι) → Measure (Space ι)}

/-- A pole is defined by the upper semicontinuous representative in the
entire-space theory. No separate convergence hypothesis at poles is needed. -/
theorem AERegularization.regularization (reg : AERegularization k A) (hk : 1 ≤ k)
    (E : Locality.EntireInputs volume A H P B M) : Regularization k A P := by
  intro f hf hm hn
  obtain ⟨hi, u, hu, ha, hl⟩ := reg hf hm hn
  obtain ⟨v, hv, he, hp⟩ := E.lift hf
  refine ⟨hi, u, hu, ha, hl, ?_⟩
  rw [hp]
  exact fun _ hx => at_pole hk hu ha hi hl (E.rules.upper hv) he hx

end Hessian.Conditional
