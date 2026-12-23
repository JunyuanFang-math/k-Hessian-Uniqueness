import Hessian.TW2Green
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Dilation of the interior integral estimates from the pair of balls
of radii one and two to any pair of concentric balls. -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace TW2

variable {n k j : ℕ} {q R : ℝ} {u : FieldFn n} {x : Space n}

private def dilate (x : Space n) (R : ℝ) (y : Space n) := x + R • y

private theorem dilate_mem (hR : 0 < R) (y : Space n) (r : ℝ) :
    dilate x R y ∈ ball x (r * R) ↔ y ∈ ball 0 r := by
  rw [mem_ball, mem_ball, dist_zero_right, dist_eq_norm, dilate, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_comm r]
  exact mul_lt_mul_iff_right₀ hR

private theorem dilate_indicator (x : Space n) (hR : 0 < R) (r : ℝ) (f : FieldFn n) :
    (ball 0 r).indicator (f ∘ dilate x R) =
      fun y => (ball x (r*R)).indicator f (x + R • y) := by
  funext y
  change _ = (ball x (r*R)).indicator f (dilate x R y)
  by_cases hy : y ∈ ball 0 r
  · rw [indicator_of_mem hy, indicator_of_mem ((dilate_mem hR y r).mpr hy)]
    rfl
  · rw [indicator_of_notMem hy, indicator_of_notMem (mt (dilate_mem hR y r).mp hy)]

private theorem dilate_integral (x : Space n) (hR : 0 < R) (r : ℝ) (f : FieldFn n) :
    (∫ y in ball 0 r, f (dilate x R y)) =
      (R ^ n)⁻¹ * ∫ z in ball x (r*R), f z := by
  change (∫ y in ball 0 r, (f ∘ dilate x R) y) = _
  rw [← integral_indicator measurableSet_ball, dilate_indicator x hR r f]
  let g := (ball x (r*R)).indicator f
  rw [Measure.integral_comp_smul_of_nonneg volume (fun z => g (x + z)) R (hR := hR.le),
    integral_add_left_eq_self, smul_eq_mul,
    show Module.finrank ℝ (Space n) = n by simp [Space]]
  exact congrArg ((R ^ n)⁻¹ * ·) (integral_indicator measurableSet_ball)

private theorem dilate_deriv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : Space n → Y} {y : Space n} (hg : DifferentiableAt ℝ g (dilate x R y)) :
    fderiv ℝ (g ∘ dilate x R) y = R • fderiv ℝ g (dilate x R y) := by
  have hd : HasFDerivAt (dilate x R) (R • ContinuousLinearMap.id ℝ (Space n)) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).fun_const_smul R).const_add x
  rw [(hg.hasFDerivAt.comp y hd).fderiv]
  ext z
  simp

private theorem dilate_hessian {U : Set (Space n)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) {y : Space n} (hy : dilate x R y ∈ U) :
    hess (u ∘ dilate x R) y = R^2 • hess u (dilate x R y) := by
  have hd : Continuous (dilate x R) := by unfold dilate; fun_prop
  have he : fderiv ℝ (u ∘ dilate x R) =ᶠ[𝓝 y] R • ((fderiv ℝ u) ∘ dilate x R) := by
    filter_upwards [hd.continuousAt.preimage_mem_nhds (hU.mem_nhds hy)] with z hz
    exact dilate_deriv ((hu.differentiableOn (by norm_num) _ hz).differentiableAt
      (hU.mem_nhds hz))
  have hd' := ((hu.fderiv_of_isOpen (m := 1) hU le_rfl).differentiableOn one_ne_zero _
    hy).differentiableAt (hU.mem_nhds hy)
  have hT : HasFDerivAt (dilate x R) (R • ContinuousLinearMap.id ℝ (Space n)) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).fun_const_smul R).const_add x
  have h₂ := (he.fderiv_eq (𝕜 := ℝ)).trans
    ((hd'.hasFDerivAt.comp y hT).const_smul R).fderiv
  ext i l
  simp [hess, h₂, sq, mul_assoc]

private theorem minors_smul (A : Mat n) (c : ℝ) (j : ℕ) :
    minors j (c • A) = c ^ j * minors j A := by
  match j with
  | 0 => simp [minors]
  | 1 => simp [minors, Matrix.trace_smul]
  | j+2 =>
    rw [minors, minors, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply, Matrix.det_smul,
      Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]

private theorem dilate_input (hR : 0 < R) (hu : Input k (ball x (2*R)) u) :
    Input k (ball 0 2) (u ∘ dilate x R) := by
  have hm : MapsTo (dilate x R) (ball 0 2) (ball x (2*R)) := fun y hy =>
    (dilate_mem hR y 2).mpr hy
  have hd : ContDiff ℝ 2 (dilate x R) := contDiff_const.add (contDiff_id.const_smul R)
  refine ⟨⟨hu.smooth.1.comp hd.contDiffOn hm, ?_⟩, fun y hy => hu.nonpos _ (hm hy), ?_⟩
  · intro y hy
    have h := hu.smooth.2 _ (hm hy)
    rw [dilate_hessian isOpen_ball hu.smooth.1 (hm hy)]
    refine ⟨h.1.smul (by simp [IsSelfAdjoint]), ?_⟩
    intro i hi hk
    rw [minors_smul]
    exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (h.2 i hi hk)
  · rw [← integrable_indicator_iff measurableSet_ball, dilate_indicator x hR 2 u]
    exact ((hu.finite.integrable_indicator measurableSet_ball).comp_add_left x).comp_smul hR.ne'

private theorem dilate_size (x : Space n) (hR : 0 < R) (u : FieldFn n) :
    size (ball 0 2) (u ∘ dilate x R) = volume.real (ball (0 : Space n) 2) *
      (size (ball x (2*R)) u / volume.real (ball x (2*R))) := by
  have hm : volume.real (ball (0 : Space n) 2) =
      (R ^ n)⁻¹ * volume.real (ball x (2*R)) := by
    simpa only [setIntegral_one_eq_measureReal] using
      dilate_integral x hR 2 (fun _ => (1 : ℝ))
  have hvol : 0 < volume.real (ball x (2*R)) :=
    ENNReal.toReal_pos (measure_ball_pos volume x (by positivity : 0 < 2*R)).ne'
      measure_ball_lt_top.ne
  rw [hm, mul_assoc, mul_div_cancel₀ _ hvol.ne']
  exact dilate_integral x hR 2 (fun y => |u y|)

private theorem dilate_grad (hR : 0 < R) (hu : Input k (ball x (2*R)) u) (j : ℕ) (q : ℝ) :
    gradMass j q (ball x R) u = R ^ ((n : ℝ) - 2*j - q) *
      gradMass j q (ball 0 1) (u ∘ dilate x R) := by
  let g := fun z => ‖fderiv ℝ u z‖ ^ q * F j u z
  have he : gradMass j q (ball 0 1) (u ∘ dilate x R) =
      (R ^ q * (R^2)^j) * (∫ y in ball 0 1, g (dilate x R y)) := by
    rw [gradMass, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    have hm : dilate x R y ∈ ball x (2 * R) :=
      (dilate_mem hR y 2).mpr (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hy)
    have hdu := (hu.smooth.1.differentiableOn (by norm_num) _ hm).differentiableAt
      (isOpen_ball.mem_nhds hm)
    dsimp only [g, F]
    rw [dilate_deriv hdu, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      Real.mul_rpow hR.le (norm_nonneg _), dilate_hessian isOpen_ball hu.smooth.1 hm, minors_smul]
    ring
  have hcancel : R ^ ((n : ℝ) - 2*j - q) * (R ^ q * (R^2)^j) * (R ^ n)⁻¹ = 1 := by
    rw [Real.rpow_sub hR, Real.rpow_sub hR, Real.rpow_natCast,
      Real.rpow_mul_natCast hR.le, Real.rpow_two]
    have hq := Real.rpow_pos_of_pos hR q
    field_simp
  rw [he, dilate_integral x hR 1 g, one_mul, ← mul_assoc, ← mul_assoc, hcancel, one_mul]
  rfl

private theorem unit_interior (n : ℕ) : Interior (ball (0 : Space n) 1) (ball 0 2) :=
  ⟨isOpen_ball, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    closure_ball_subset_closedBall,
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))⟩

/-- A single constant works for all centers, radii, and input functions. -/
theorem grad_bound_ball (hb : GradBound n k j q) (_hq : 0 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Space n) (R : ℝ), 0 < R → ∀ {u : FieldFn n},
      Input k (ball x (2*R)) u →
      gradMass j q (ball x R) u ≤ C * R ^ ((n : ℝ) - 2*j - q) *
        (size (ball x (2*R)) u / volume.real (ball x (2*R))) ^ ((j : ℝ)+q) := by
  obtain ⟨D,hD,h⟩ := hb _ _ isOpen_ball (unit_interior n)
  have hv : 0 ≤ volume.real (ball (0 : Space n) 2) := ENNReal.toReal_nonneg
  refine ⟨D * volume.real (ball (0 : Space n) 2) ^ ((j : ℝ)+q),
    mul_nonneg hD (Real.rpow_nonneg hv _), ?_⟩
  intro x R hR u hu
  have a := h _ (dilate_input hR hu)
  have hv' : 0 ≤ volume.real (ball x (2*R)) := ENNReal.toReal_nonneg
  rw [dilate_size x hR u, Real.mul_rpow hv (div_nonneg (size_nonneg _ _) hv')] at a
  rw [dilate_grad hR hu j q]
  exact (mul_le_mul_of_nonneg_left a (Real.rpow_nonneg hR.le _)).trans_eq (by ring)

/-- The mass estimate at any available order follows by setting the exponent to zero. -/
theorem mass_bound_ball_of_grad (hb : GradBound n k j 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Space n) (R : ℝ), 0 < R → ∀ {u : FieldFn n},
      Input k (ball x (2*R)) u →
      mass j (ball x R) u ≤ C * R ^ ((n : ℝ) - 2*j) *
        (size (ball x (2*R)) u / volume.real (ball x (2*R))) ^ j := by
  simpa only [gradMass, mass, Real.rpow_zero, one_mul, sub_zero, add_zero,
    Real.rpow_natCast] using grad_bound_ball hb le_rfl

/-- In particular the unscaled mass estimate suffices at order j. -/
theorem mass_bound_ball (hb : MassBound n j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Space n) (R : ℝ), 0 < R → ∀ {u : FieldFn n},
      Input j (ball x (2*R)) u →
      mass j (ball x R) u ≤ C * R ^ ((n : ℝ) - 2*j) *
        (size (ball x (2*R)) u / volume.real (ball x (2*R))) ^ j := by
  have hg : GradBound n j j 0 := by
    simpa only [GradBound, MassBound, gradMass, mass, Real.rpow_zero, one_mul,
      add_zero, Real.rpow_natCast] using hb
  exact mass_bound_ball_of_grad hg

end TW2
