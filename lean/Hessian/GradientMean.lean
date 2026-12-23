import Hessian.Liouville

/-! Interpolation of a local gradient bound. The maximum of the absolute
value times a power of the distance to the boundary controls the supremum
on an interior ball. A smaller ball about a maximizer controls this maximum
by the integral on the original ball. -/
open Metric MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Hessian.Gradient

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasurableSpace X] [BorelSpace X] (V : Measure X) [V.IsAddHaarMeasure]
local notation "n" => Module.finrank ℝ X

private theorem mean_lower {R r : ℝ} (hR : 0 < R) (hr : 0 < r) {x : X}
    (hsub : ball x r ⊆ ball 0 R) {p : X → ℝ} (hp : ContinuousOn p (closedBall 0 R))
    {b : ℝ} (hl : ∀ y ∈ ball x r, b ≤ |p y|) :
    r^n * b ≤ R^n * Liouville.mean V p R := by
  have hi : IntegrableOn (fun y => |p y|) (ball 0 R) V :=
    (hp.abs.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hbound : V.real (ball x r) * b ≤ ∫ y in ball 0 R, |p y| ∂V := by
    calc
      _ = ∫ _ in ball x r, b ∂V := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in ball x r, |p y| ∂V :=
        setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (hi.mono_set hsub)
          measurableSet_ball hl
      _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall fun _ h => hsub h)
  have hV : 0 < (V (ball (0 : X) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos V 0 one_pos).ne' measure_ball_lt_top.ne
  rw [measureReal_def, Measure.addHaar_ball_of_pos V x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at hbound
  rw [Liouville.mean, Oscillation.normalized, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, Measure.addHaar_ball_of_pos V 0 hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  apply le_of_mul_le_mul_left _ hV
  calc
    _ = r^n * (V (ball (0 : X) 1)).toReal * b := by ring
    _ ≤ _ := hbound
    _ = _ := by field_simp

private def LocalBound (C R : ℝ) (p : X → ℝ) : Prop :=
  ∀ x : X, ∀ r : ℝ, 0 < r → closedBall x r ⊆ ball 0 R →
    ∀ M : ℝ, 0 < M → (∀ y ∈ closedBall x r, |p y| ≤ M) → ‖fderiv ℝ p x‖ ≤ C * M / r

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem local_bound {C R : ℝ} {p : X → ℝ} (hg : LocalBound C R p)
    {x : X} {r : ℝ} (hr : 0 < r) (hs : closedBall x r ⊆ ball 0 R)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y ∈ closedBall x r, |p y| ≤ M) :
    ‖fderiv ℝ p x‖ ≤ C * M / r := by
  have ht : Tendsto (fun t : ℝ => C * t / r) (𝓝[>] M) (𝓝 (C * M / r)) :=
    ((continuous_const.mul continuous_id).div_const r).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hm : M < t := ht
  exact hg x r hr hs t (hM.trans_lt hm) (fun y hy => (hb y hy).trans hm.le)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem near_max {C R : ℝ} (hC : 1 ≤ C)
    {p : X → ℝ} (hd : ∀ y ∈ ball 0 R, DifferentiableAt ℝ p y)
    (hg : LocalBound C R p) {x : X}
    (hm : ∀ z ∈ closedBall 0 R, (R - dist z 0)^n * |p z| ≤ (R - dist x 0)^n * |p x|)
    {d : ℝ} (hdx : d = R - dist x 0) (hpos : 0 < d)
    {A : ℝ} (hA : A = 8 * C * 2^n) :
    ball x (d/A) ⊆ ball 0 R ∧ ∀ y ∈ ball x (d/A), |p x|/2 ≤ |p y| := by
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hA' : 4 ≤ A := by
    have h : 1 ≤ C * 2^n := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))
    linarith
  have hAp : 0 < A := by linarith
  have h4 : 0 < d/4 := by positivity
  have hi : ball x (d/A) ⊆ ball x (d/4) :=
    ball_subset_ball (div_le_div_of_nonneg_left hpos.le (by norm_num) hA')
  have hs : ball x (d/4) ⊆ ball 0 R := by
    intro z hz
    exact mem_ball.mpr (by linarith [mem_ball.mp hz, dist_triangle z x 0])
  have hgrad (y : X) (hy : y ∈ ball x (d/4)) :
      ‖fderiv ℝ p y‖ ≤ C * (2^n * |p x|) / (d/4) := by
    have hdist (z : X) (hz : z ∈ closedBall y (d/4)) : d/2 ≤ R - dist z 0 := by
      linarith [mem_closedBall.mp hz, mem_ball.mp hy, dist_triangle z y x, dist_triangle z x 0]
    have hs' : closedBall y (d/4) ⊆ ball 0 R :=
      fun z hz => mem_ball.mpr (by linarith [hdist z hz])
    apply local_bound hg h4 hs' (by positivity)
    intro z hz
    apply le_of_mul_le_mul_left _ (pow_pos (half_pos hpos) n)
    calc
      _ ≤ (R - dist z 0)^n * |p z| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos hpos).le (hdist z hz) n)
          (abs_nonneg _)
      _ ≤ _ := hm z (ball_subset_closedBall (hs' hz))
      _ = (d/2)^n * (2^n * |p x|) := by
        rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ (by norm_num), hdx]
  refine ⟨hi.trans hs, ?_⟩
  intro y hy
  have h := (convex_ball x (d/4)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hd z (hs hz)) hgrad (mem_ball_self h4) (hi hy)
  have hlow : ‖p y - p x‖ ≤ |p x|/2 := by
    calc
      _ ≤ _ := h
      _ ≤ C * (2^n * |p x|) / (d/4) * (d/A) := by
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (mem_ball.mp hy).le (by positivity)
      _ = _ := by rw [hA]; field_simp; ring
  rw [Real.norm_eq_abs,abs_sub_comm] at hlow
  linarith [abs_sub_abs_le_abs_sub (p x) (p y)]

private theorem interior_sup {C R : ℝ} (hC : 1 ≤ C) (hR : 0 < R) {p : X → ℝ}
    (hp : ContinuousOn p (closedBall 0 R))
    (hd : ∀ y ∈ ball 0 R, DifferentiableAt ℝ p y)
    (hg : LocalBound C R p) {A : ℝ} (hA : A = 8 * C * 2^n)
    {z : X} (hz : z ∈ ball 0 (3*R/4)) :
    |p z| ≤ 4^n * (2 * A^n) * Liouville.mean V p R := by
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hAp : 0 < A := by rw [hA]; positivity
  have hm0 : 0 ≤ Liouville.mean V p R := integral_nonneg fun _ => abs_nonneg _
  have hc : ContinuousOn (fun x => (R - dist x 0)^n * |p x|) (closedBall 0 R) :=
    ((continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn).pow n).mul hp.abs
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0 : X) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR.le⟩ hc
  let d := R - dist x 0
  have hd0 : 0 ≤ d := sub_nonneg.mpr (mem_closedBall.mp hx)
  have hmax : d^n * |p x| ≤ R^n * (2 * A^n) * Liouville.mean V p R := by
    rcases hd0.eq_or_lt with h | h
    · have hn : n ≠ 0 := by
        rcases subsingleton_or_nontrivial X with hs | hs
        · have hx0 : x = 0 := Subsingleton.elim _ _
          simp only [d, hx0, dist_self, sub_zero] at h
          exact (hR.ne h).elim
        · exact Module.finrank_pos.ne'
      rw [← h, zero_pow hn, zero_mul]
      positivity
    · obtain ⟨hsub,hl⟩ := near_max hC hd hg (x := x) (fun y hy => hm hy) rfl h hA
      have hlow := mean_lower V hR (div_pos h hAp) hsub hp hl
      calc
        _ = (d / A)^n * (|p x| / 2) * (2 * A^n) := by rw [div_pow]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hlow (by positivity : 0 ≤ 2 * A^n)
        _ = _ := by ring
  have hz' : R/4 ≤ R - dist z 0 := by linarith [mem_ball.mp hz]
  have hz'' : z ∈ closedBall 0 R := mem_closedBall.mpr (by linarith)
  apply le_of_mul_le_mul_left _ (pow_pos (by positivity : 0 < R/4) n)
  calc
    _ ≤ (R - dist z 0)^n * |p z| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz' n) (abs_nonneg _)
    _ ≤ d^n * |p x| := hm hz''
    _ ≤ _ := hmax
    _ = _ := by rw [div_pow]; field_simp

/-- A local supremum gradient estimate implies a scale-invariant estimate
in terms of the mean absolute value on the entire ball. -/
theorem mean_bound (C : ℝ) (hC : 1 ≤ C) :
    ∃ D : ℝ, ∀ R : ℝ, 0 < R → ∀ p : X → ℝ, ContinuousOn p (closedBall 0 R) →
      (∀ x ∈ ball 0 R, DifferentiableAt ℝ p x) →
      (∀ x : X, ∀ r : ℝ, 0 < r → closedBall x r ⊆ ball 0 R →
        ∀ M : ℝ, 0 < M → (∀ y ∈ closedBall x r, |p y| ≤ M) → ‖fderiv ℝ p x‖ ≤ C * M / r) →
      ∀ y ∈ ball 0 (R/2), ‖fderiv ℝ p y‖ ≤ D/R * Liouville.mean V p R := by
  let A := 8 * C * 2^n
  let B := 4^n * (2 * A^n)
  refine ⟨4 * C * B, ?_⟩
  intro R hR p hp hd hg y hy
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hB : 0 < B := by unfold B A; positivity
  have hm0 : 0 ≤ Liouville.mean V p R := integral_nonneg fun _ => abs_nonneg _
  have hs : closedBall y (R/4) ⊆ ball 0 (3*R/4) := by
    intro z hz
    exact mem_ball.mpr (by linarith [mem_closedBall.mp hz, mem_ball.mp hy, dist_triangle z y 0])
  have hs' := hs.trans (ball_subset_ball (show 3*R/4 ≤ R by linarith))
  have hb (z : X) (hz : z ∈ closedBall y (R/4)) : |p z| ≤ B * Liouville.mean V p R :=
    interior_sup V hC hR hp hd hg rfl (hs hz)
  refine (local_bound hg (by positivity : 0 < R/4) hs' (mul_nonneg hB.le hm0) hb).trans_eq ?_
  ring

end Hessian.Gradient
