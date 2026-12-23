import Hessian.Rescaling

/-!
Dyadic oscillation argument of Lemma 4.1. P i denotes normalized
volume on the ball of radius 2⁻ⁱ times the initial radius. We prove
the average inequalities for arbitrary probability measures satisfying
the dyadic domination property.
-/
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal
namespace Hessian.Oscillation
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- The mean absolute displacement from b. -/
def dev (P : Measure X) (u : X → ℝ) (b : ℝ) : ℝ := ∫ x, |u x - b| ∂P

def osc (P : Measure X) (u : X → ℝ) : ℝ := dev P u (∫ x, u x ∂P)

/-- The sum D of the two mean oscillations. -/
def D (P : Measure X) (u v : X → ℝ) : ℝ := osc P u + osc P v

variable {P Q : Measure X} {u v : X → ℝ} {C : ℝ}

theorem osc_nonneg (P : Measure X) (u : X → ℝ) : 0 ≤ osc P u :=
  integral_nonneg fun _ => abs_nonneg _

theorem mean_step [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hu : Integrable u P) (hC : 0 ≤ C) (hle : Q ≤ ENNReal.ofReal C • P) :
    |(∫ x, u x ∂Q) - (∫ x, u x ∂P)| ≤ C * osc P u := by
  let a := ∫ x, u x ∂P
  have hQ : Integrable u Q := (hu.smul_measure ENNReal.ofReal_ne_top).mono_measure hle
  have ha : (∫ x, u x ∂Q) - a = ∫ x, (u x - a) ∂Q := by
    simp [integral_sub hQ (integrable_const a)]
  rw [ha]
  refine abs_integral_le_integral_abs.trans ?_
  have h := integral_mono_measure hle
    (Eventually.of_forall fun x => abs_nonneg (u x - a))
    ((hu.sub (integrable_const a)).abs.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul] at h
  exact h

theorem shift_center [IsProbabilityMeasure P] (hu : Integrable u P) (b : ℝ) :
    dev P u b ≤ osc P u + |(∫ x, u x ∂P) - b| := by
  let a := ∫ x, u x ∂P
  have h := integral_mono (μ := P) ((hu.sub (integrable_const b)).abs)
    (((hu.sub (integrable_const a)).abs).add (integrable_const |a-b|))
    (fun x => abs_sub_le (u x) a b)
  simp only [Pi.add_apply] at h
  rw [integral_add ((hu.sub (integrable_const a)).abs) (integrable_const |a-b|)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  exact h

variable {μ : ℕ → Measure X} [∀ i, IsProbabilityMeasure (μ i)]

theorem dyadic_step (hu : ∀ i, Integrable u (μ i)) (hv : ∀ i, Integrable v (μ i))
    (hC : 0 ≤ C) (hle : ∀ i, μ (i+1) ≤ ENNReal.ofReal C • μ i) (i : ℕ) :
    |(∫ x, u x ∂μ (i+1)) - (∫ x, u x ∂μ i)| +
    |(∫ x, v x ∂μ (i+1)) - (∫ x, v x ∂μ i)| ≤ C * D (μ i) u v := by
  rw [D, mul_add]
  exact add_le_add (mean_step (hu i) hC (hle i)) (mean_step (hv i) hC (hle i))

/-- At a pole, the selected records give the estimate (4.4) for the
actual oscillations. q = √2 gives the exponent 1/2 in the text. -/
theorem records (hu : ∀ i, Integrable u (μ i))
    (hpole : Tendsto (fun i => ∫ x, u x ∂μ i) atTop atBot)
    (hC : 0 ≤ C) (hle : ∀ i, μ (i+1) ≤ ENNReal.ofReal C • μ i)
    {q : ℝ} (hq : 1 < q) (v : X → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, 0 < D (μ (φ j)) u v ∧ ∀ l ≤ φ j,
      D (μ (φ j - l)) u v ≤ q ^ l * D (μ (φ j)) u v := by
  have hstep := fun i => (mean_step (hu i) hC (hle i)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (osc_nonneg (μ i) v)) hC)
  simpa only [one_div, inv_inv] using Rescaling.record_scales (D := fun i => D (μ i) u v)
    hpole hC hstep (inv_pos.mpr (zero_lt_one.trans hq)) (inv_lt_one_of_one_lt₀ hq)

/-- The constant for the geometric series. -/
def geom (C q : ℝ) := C * q / (q - 1)

/-- Telescope the paired mean displacements across l nested balls. -/
theorem telescope {A B G : ℕ → ℝ} {q : ℝ} {i : ℕ} (hC : 0 ≤ C) (hq : 1 < q)
    (hstep : ∀ r, |A (r+1) - A r| + |B (r+1) - B r| ≤ C * G r)
    (hrec : ∀ l ≤ i, G (i-l) ≤ q^l * G i) (l : ℕ) (hl : l ≤ i) :
    |A i - A (i-l)| + |B i - B (i-l)| ≤ geom C q * (q^l - 1) * G i := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := hstep (i-(l+1))
    rw [show i-(l+1)+1 = i-l by omega] at h
    have ht := h.trans (mul_le_mul_of_nonneg_left (hrec _ hl) hC)
    have hk : geom C q * (q - 1) = C * q := div_mul_cancel₀ _ (by linarith)
    have heq : geom C q * (q^(l+1) - 1) * G i =
        geom C q * (q^l - 1) * G i + C * (q^(l+1) * G i) := by
      rw [pow_succ]
      linarith only [congrArg (fun t => t * q^l * G i) hk]
    rw [heq]
    linarith only [abs_sub_le (A i) (A (i-l)) (A (i-(l+1))),
      abs_sub_le (B i) (B (i-l)) (B (i-(l+1))), ih (by omega), ht]

/-- Normalization by the common scale in Lemma 4.1. -/
def centered (P : Measure X) (u : X → ℝ) (H : ℝ) (x : X) : ℝ :=
  (u x - ∫ y, u y ∂P) / H

theorem mean_zero [IsProbabilityMeasure P] (hu : Integrable u P) (H : ℝ) :
    (∫ x, centered P u H x ∂P) = 0 := by
  simp [centered, integral_div, integral_sub hu (integrable_const _)]

theorem centered_abs (P Q : Measure X) (u : X → ℝ) {H : ℝ} (hH : 0 < H) :
    (∫ x, |centered P u H x| ∂Q) = dev Q u (∫ y, u y ∂P) / H := by
  simp only [centered, abs_div, abs_of_pos hH, integral_div, dev]

theorem unit (h : 0 < D P u v) :
    (∫ x, |centered P u (D P u v) x| ∂P) +
      (∫ x, |centered P v (D P u v) x| ∂P) = 1 := by
  rw [centered_abs _ _ _ h, centered_abs _ _ _ h, ← add_div]
  exact div_self h.ne'

/-- Dyadic enlargement bound with a constant independent of i and l. -/
theorem growth (hu : ∀ i, Integrable u (μ i)) (hv : ∀ i, Integrable v (μ i))
    (hC : 0 ≤ C) (hle : ∀ i, μ (i+1) ≤ ENNReal.ofReal C • μ i)
    {q : ℝ} (hq : 1 < q) {i : ℕ} (hH : 0 < D (μ i) u v)
    (hrec : ∀ l ≤ i, D (μ (i-l)) u v ≤ q^l * D (μ i) u v) (l : ℕ) (hl : l ≤ i) :
    (∫ x, |centered (μ i) u (D (μ i) u v) x| ∂μ (i-l)) +
      (∫ x, |centered (μ i) v (D (μ i) u v) x| ∂μ (i-l)) ≤ (1 + geom C q) * q^l := by
  have ht := telescope (A := fun r => ∫ x, u x ∂μ r) (B := fun r => ∫ x, v x ∂μ r)
    (G := fun r => D (μ r) u v) hC hq (dyadic_step hu hv hC hle) hrec l hl
  have ha := shift_center (hu (i-l)) (∫ x, u x ∂μ i)
  have hb := shift_center (hv (i-l)) (∫ x, v x ∂μ i)
  rw [abs_sub_comm] at ha hb
  have hg : 0 ≤ geom C q := div_nonneg (mul_nonneg hC (zero_lt_one.trans hq).le) (by linarith)
  rw [centered_abs _ _ _ hH, centered_abs _ _ _ hH, ← add_div, div_le_iff₀ hH]
  have h := hrec l hl
  change osc _ _ + osc _ _ ≤ _ at h
  linarith only [ht, ha, hb, h, mul_nonneg hg hH.le]

section Balls
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
    (V : Measure Y) [V.IsAddHaarMeasure] (x : Y)

def normalized (r : ℝ) : Measure Y := (V (ball x r))⁻¹ • V.restrict (ball x r)

omit [BorelSpace Y] in
theorem probability {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (normalized V x r) := by
  constructor
  rw [normalized, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_ball_pos V x hr).ne' measure_ball_lt_top.ne

theorem double_domination {r R : ℝ} (hr : 0 < r) (hlo : r/2 ≤ R) (hhi : R ≤ r) :
    normalized V x R ≤ ENNReal.ofReal ((2:ℝ)^Module.finrank ℝ Y) • normalized V x r := by
  let e := ENNReal.ofReal ((2:ℝ)^Module.finrank ℝ Y)
  have hhalf : 0 < r / 2 := by positivity
  have h : V (ball x r) = e * V (ball x (r/2)) := by
    rw [Measure.addHaar_ball_of_pos V x hr, Measure.addHaar_ball_of_pos V x hhalf,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^Module.finrank ℝ Y),
      ← mul_pow, show 2 * (r / 2) = r by ring]
  have h' : e * (V (ball x r))⁻¹ = (V (ball x (r/2)))⁻¹ := by
    calc
      _ = e * (V (ball x r))⁻¹ * (V (ball x (r/2)) * (V (ball x (r/2)))⁻¹) := by
        rw [ENNReal.mul_inv_cancel (measure_ball_pos V x hhalf).ne' measure_ball_lt_top.ne, mul_one]
      _ = ((e * V (ball x (r/2))) * (V (ball x r))⁻¹) * (V (ball x (r/2)))⁻¹ := by ac_rfl
      _ = _ := by rw [← h, ENNReal.mul_inv_cancel (measure_ball_pos V x hr).ne'
                        measure_ball_lt_top.ne, one_mul]
  rw [normalized, normalized, smul_smul, h']
  intro K
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul (ENNReal.inv_le_inv.mpr (measure_mono (ball_subset_ball hlo)))
    (Measure.restrict_mono_set V (ball_subset_ball hhi) K) zero_le zero_le

theorem half_domination {r : ℝ} (hr : 0 < r) :
    normalized V x (r/2) ≤ ENNReal.ofReal ((2:ℝ)^Module.finrank ℝ Y) • normalized V x r :=
  double_domination V x hr le_rfl (by linarith)


/-- Change of variables in normalized ball averages. -/
theorem normalized_map {s : ℝ} (hs : 0 < s) (R : ℝ) :
    (normalized V 0 R).map (fun y => x + s • y) = normalized V x (s*R) := by
  let T : Y → Y := fun y => x + s • y
  let e := ENNReal.ofReal |(s ^ Module.finrank ℝ Y)⁻¹|
  have he : e ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (by positivity))
  have ht : Measurable T := (measurable_id.const_smul s).const_add x
  have hm : V.map T = e • V := by
    change V.map ((fun y => x + y) ∘ (fun y => s • y)) = e • V
    have ha : Measurable (fun y : Y => x + y) := measurable_id.const_add x
    have hs' : Measurable (fun y : Y => s • y) := measurable_id.const_smul s
    rw [← Measure.map_map ha hs', V.map_addHaar_smul hs.ne',
      Measure.map_smul _ ha.aemeasurable, map_add_left_eq_self]
  have hp : T ⁻¹' ball x (s*R) = ball 0 R := by
    ext y
    simp only [T, mem_preimage, mem_ball, dist_self_add_left, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs, mul_lt_mul_iff_right₀ hs]
  have hv : V (ball 0 R) = e * V (ball x (s*R)) := by
    rw [← hp, ← Measure.map_apply ht measurableSet_ball, hm, smul_apply, smul_eq_mul]
  change (normalized V 0 R).map T = _
  rw [normalized, normalized, Measure.map_smul _ ht.aemeasurable, hv, ← hp,
    ← Measure.restrict_map ht measurableSet_ball, hm, Measure.restrict_smul, smul_smul,
    ENNReal.mul_inv (.inl he) (.inl ENNReal.ofReal_ne_top), mul_comm e⁻¹,
    ENNReal.inv_mul_cancel_right he ENNReal.ofReal_ne_top]

theorem normalized_integral {s : ℝ} (hs : 0 < s) (R : ℝ) {f : Y → ℝ} (hf : Measurable f) :
    (∫ y, f (x + s • y) ∂normalized V 0 R) = ∫ y, f y ∂normalized V x (s*R) := by
  have ht : Measurable (fun y : Y => x + s • y) := (measurable_id.const_smul s).const_add x
  rw [← normalized_map V x hs, integral_map ht.aemeasurable hf.aestronglyMeasurable]

def radius (r : ℝ) (i : ℕ) := r * ((1:ℝ)/2)^i

theorem radius_pos {r : ℝ} (hr : 0 < r) (i : ℕ) : 0 < radius r i := by
  unfold radius
  positivity

theorem radius_enlarge (r : ℝ) {l i : ℕ} (hl : l ≤ i) :
    radius r i * 2^l = radius r (i-l) := by
  unfold radius
  rw [show ((1:ℝ)/2)^i = (1/2)^(i-l) * (1/2)^l by rw [← pow_add, Nat.sub_add_cancel hl],
    mul_assoc, mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
    one_pow, mul_one]

theorem radius_tendsto (r : ℝ) : Tendsto (radius r) atTop (𝓝 0) := by
  unfold radius
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul r

def dyads (r : ℝ) (i : ℕ) := normalized V x (radius r i)

def blow (r : ℝ) (i : ℕ) (H : ℝ) (u : Y → ℝ) (y : Y) :=
  centered (dyads V x r i) u H (x + radius r i • y)

variable {u v : Y → ℝ} {r : ℝ}

/-- Upper semicontinuity at a pole forces the dyadic averages to tend to
minus infinity. The real representative u agrees with the extended-valued
function z only almost everywhere on the initial ball. -/
theorem pole_means (hr : 0 < r) (hiu : IntegrableOn u (ball x r) V)
    {z : Y → EReal} (hz : UpperSemicontinuousAt z x) (hp : z x = ⊥)
    (hrep : ∀ᵐ y ∂V.restrict (ball x r), (u y : EReal) = z y) :
    Tendsto (fun i => ∫ y, u y ∂dyads V x r i) atTop atBot := by
  apply tendsto_atBot.mpr
  intro b
  have h := upperSemicontinuousAt_iff.mp hz (b : EReal) (by rw [hp]; exact EReal.bot_lt_coe b)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [(radius_tendsto r).eventually (gt_mem_nhds hε)] with i hi
  have hri : radius r i ≤ r := mul_le_of_le_one_right hr.le
    (pow_le_one₀ (by norm_num) (by norm_num))
  have hball := ball_subset_ball (x := x) hri
  have hrestrict : ∀ᵐ y ∂V.restrict (ball x (radius r i)), u y ≤ b := by
    filter_upwards [hrep.filter_mono (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set V hball)).ae_le,
      ae_restrict_mem measurableSet_ball] with y hy hy'
    exact EReal.coe_le_coe_iff.mp (hy.trans_le (show z y < (b : EReal) from
      hsub (ball_subset_ball hi.le hy')).le)
  have hnorm : u ≤ᵐ[dyads V x r i] (fun _ => b) := by
    rw [EventuallyLE, ae_iff, dyads, normalized, smul_apply, smul_eq_mul,
      ae_iff.mp hrestrict, mul_zero]
  let : IsProbabilityMeasure (dyads V x r i) := probability V x (radius_pos hr i)
  have hi' : Integrable u (dyads V x r i) := Integrable.smul_measure
    (hiu.mono_set hball) (ENNReal.inv_ne_top.mpr (measure_ball_pos V x (radius_pos hr i)).ne')
  simpa using integral_mono_ae hi' (integrable_const b) hnorm

/-- Actual Euclidean balls and affine rescalings. The only analytic input
beyond local integrability is divergence of the dyadic averages at x. -/
theorem scales (hr : 0 < r) (hu : Measurable u) (hv : Measurable v)
    (hiu : IntegrableOn u (ball x r) V) (hiv : IntegrableOn v (ball x r) V)
    (hpol : Tendsto (fun i => ∫ y, u y ∂dyads V x r i) atTop atBot) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j => radius r (φ j)) atTop (𝓝 0) ∧
      ∀ j, let i := φ j
           let H := D (dyads V x r i) u v
           let U := blow V x r i H u
           let W := blow V x r i H v
           0 < H ∧ (∫ y, U y ∂normalized V 0 1) = 0 ∧
            (∫ y, W y ∂normalized V 0 1) = 0 ∧
            (∫ y, |U y| ∂normalized V 0 1) + (∫ y, |W y| ∂normalized V 0 1) = 1 ∧
            ∀ l ≤ i, (∫ y, |U y| ∂normalized V 0 (2^l)) +
              (∫ y, |W y| ∂normalized V 0 (2^l)) ≤
              (1 + geom ((2:ℝ)^Module.finrank ℝ Y) (Real.sqrt 2)) * Real.sqrt 2 ^ l := by
  let P := dyads V x r
  let C := (2:ℝ)^Module.finrank ℝ Y
  have hC : 0 ≤ C := by unfold C; positivity
  have hq : 1 < Real.sqrt 2 := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)
  let : ∀ i, IsProbabilityMeasure (P i) := fun i => probability V x (radius_pos hr i)
  have hle : ∀ i, P (i+1) ≤ ENNReal.ofReal C • P i := by
    intro i
    have h : radius r (i+1) = radius r i / 2 := by unfold radius; rw [pow_succ]; ring
    unfold P dyads
    rw [h]
    exact half_domination V x (radius_pos hr i)
  have hi (f : Y → ℝ) (hf : IntegrableOn f (ball x r) V) (i : ℕ) : Integrable f (P i) := by
    have hri : radius r i ≤ r := mul_le_of_le_one_right hr.le
      (pow_le_one₀ (by norm_num) (by norm_num))
    apply Integrable.smul_measure (hf.mono_set (ball_subset_ball hri))
    exact ENNReal.inv_ne_top.mpr (measure_ball_pos V x (radius_pos hr i)).ne'
  obtain ⟨φ, hφ, hrec⟩ := records (μ := P) (hi u hiu) hpol hC hle hq v
  refine ⟨φ, hφ, (radius_tendsto r).comp hφ.tendsto_atTop, ?_⟩
  intro j
  let i := φ j
  let H := D (P i) u v
  have hH : 0 < H := (hrec j).1
  have hmeas (f : Y → ℝ) (hf : Measurable f) :
      Measurable (centered (P i) f H) := (hf.sub_const _).div_const _
  have hz (f : Y → ℝ) (hf : Measurable f) (hif : Integrable f (P i)) :
      (∫ y, blow V x r i H f y ∂normalized V 0 1) = 0 := by
    unfold blow
    rw [normalized_integral V x (radius_pos hr i) 1 (hmeas f hf), mul_one]
    exact mean_zero hif H
  have hab (f : Y → ℝ) (hf : Measurable f) (l : ℕ) (hl : l ≤ i) :
      (∫ y, |blow V x r i H f y| ∂normalized V 0 (2^l)) =
        ∫ y, |centered (P i) f H y| ∂P (i-l) := by
    have hm : Measurable (fun y => |centered (P i) f H y|) := by
      simpa only [Real.norm_eq_abs] using (hmeas f hf).norm
    have h := normalized_integral V x (radius_pos hr i) (2^l) hm
    rw [radius_enlarge r hl] at h
    exact h
  refine ⟨hH, hz u hu (hi u hiu i), hz v hv (hi v hiv i), ?_, ?_⟩
  · simpa only [pow_zero, Nat.sub_zero] using
      (congrArg₂ (· + ·) (hab u hu 0 (Nat.zero_le _)) (hab v hv 0 (Nat.zero_le _))).trans (unit hH)
  · intro l hl
    exact (congrArg₂ (· + ·) (hab u hu l hl) (hab v hv l hl)).trans_le
      (growth (hi u hiu) (hi v hiv) hC hle hq hH (hrec j).2 l hl)


/-- Interpolation between dyadic balls for the limiting functions. -/
theorem all_radii {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ l : ℕ, Integrable u (normalized V 0 (2^l)))
    (hv : ∀ l : ℕ, Integrable v (normalized V 0 (2^l)))
    (hd : ∀ l : ℕ, (∫ y, |u y| ∂normalized V 0 (2^l)) +
      (∫ y, |v y| ∂normalized V 0 (2^l)) ≤ C * Real.sqrt 2 ^ l)
    {R : ℝ} (hR : 1 ≤ R) :
    (∫ y, |u y| ∂normalized V 0 R) + (∫ y, |v y| ∂normalized V 0 R) ≤
      ((2:ℝ)^Module.finrank ℝ Y * C * Real.sqrt 2) * Real.sqrt R := by
  obtain ⟨l, hl, hupp⟩ := exists_nat_pow_near hR (by norm_num : (1:ℝ) < 2)
  let e := (2:ℝ)^Module.finrank ℝ Y
  have he : 0 ≤ e := by unfold e; positivity
  have hle := double_domination V 0 (by positivity : (0:ℝ) < 2^(l+1))
    (by rw [pow_succ]; linarith : (2:ℝ)^(l+1)/2 ≤ R) hupp.le
  have hbound (f : Y → ℝ) (hf : Integrable f (normalized V 0 (2^(l+1)))) :
      (∫ y, |f y| ∂normalized V 0 R) ≤ e * ∫ y, |f y| ∂normalized V 0 (2^(l+1)) := by
    have h := integral_mono_measure hle (Eventually.of_forall fun y => abs_nonneg (f y))
      (hf.abs.smul_measure ENNReal.ofReal_ne_top)
    rw [integral_smul_measure, ENNReal.toReal_ofReal he, smul_eq_mul] at h
    exact h
  have hsq : Real.sqrt 2 ^ l ≤ Real.sqrt R := by
    have h := Real.sqrt_le_sqrt hl
    rwa [show (2:ℝ)^l = (Real.sqrt 2 ^ l)^2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)], Real.sqrt_sq (by positivity)] at h
  apply (add_le_add (hbound u (hu _)) (hbound v (hv _))).trans
  rw [← mul_add]
  apply (mul_le_mul_of_nonneg_left (hd (l+1)) he).trans
  rw [pow_succ]
  calc
    _ = (e * C * Real.sqrt 2) * Real.sqrt 2 ^ l := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg he hC) (Real.sqrt_nonneg _))

/-- (4.3) for any locally L¹ convergent sequence with the preceding
unit-ball normalization and eventual dyadic bound. Any subsequence of
the scales in `scales` retains these estimates. -/
theorem limit_normalization {U W : ℕ → Y → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu : Rescaling.LocalL1 (fun l => normalized V 0 (2^l)) U u)
    (hv : Rescaling.LocalL1 (fun l => normalized V 0 (2^l)) W v)
    (hmeanu : ∀ j, (∫ y, U j y ∂normalized V 0 1) = 0)
    (hmeanv : ∀ j, (∫ y, W j y ∂normalized V 0 1) = 0)
    (hnorm : ∀ j, (∫ y, |U j y| ∂normalized V 0 1) + (∫ y, |W j y| ∂normalized V 0 1) = 1)
    (hg : ∀ l : ℕ, ∀ᶠ j in atTop, (∫ y, |U j y| ∂normalized V 0 (2^l)) +
      (∫ y, |W j y| ∂normalized V 0 (2^l)) ≤ C * Real.sqrt 2 ^ l) :
    (∫ y, u y ∂normalized V 0 1) = 0 ∧ (∫ y, v y ∂normalized V 0 1) = 0 ∧
    (∫ y, |u y| ∂normalized V 0 1) + (∫ y, |v y| ∂normalized V 0 1) = 1 ∧
    ∀ R ≥ 1, (∫ y, |u y| ∂normalized V 0 R) + (∫ y, |v y| ∂normalized V 0 R) ≤
      ((2:ℝ)^Module.finrank ℝ Y * C * Real.sqrt 2) * Real.sqrt R := by
  have ht (l : ℕ) := (hu.abs.integrals l).add (hv.abs.integrals l)
  have hu0 := hu.integrals 0
  have hv0 := hv.integrals 0
  have ht0 := ht 0
  simp only [pow_zero, hmeanu, hmeanv, hnorm] at hu0 hv0 ht0
  exact ⟨tendsto_nhds_unique hu0 tendsto_const_nhds,
    tendsto_nhds_unique hv0 tendsto_const_nhds, tendsto_nhds_unique ht0 tendsto_const_nhds,
    fun _ hR => all_radii V hC hu.lim hv.lim (fun l => le_of_tendsto (ht l) (hg l)) hR⟩

end Balls
end
end Hessian.Oscillation

