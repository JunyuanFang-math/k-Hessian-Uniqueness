import Hessian.WindowSubmean

/-! Identification of the upper relaxed limit. For a point y near x,
the submean estimate on the ball of half the radius about y is bounded by
the oscillation on the original ball about x and the local L¹ error.
Lebesgue differentiation deals with the oscillation. -/
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
noncomputable section
namespace Hessian.Reg
open Conditional

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι

omit [DecidableEq ι] in
private theorem oscillation_bound {x y : Y} {r R : ℝ} (hr : 0 < r)
    (hy : y ∈ ball x (r/2)) (hR : closedBall x r ⊆ ball 0 R)
    {u f : Y → ℝ} (hu : IntegrableOn u (ball 0 R) volume)
    (hf : LocallyIntegrable f volume)
    (hs : volume.real (ball y (r/2)) * u y ≤ ∫ z in ball y (r/2), u z)
    (c : ℝ) :
    volume.real (ball x (r/2)) * (u y - c) ≤
      (∫ z in ball 0 R, |u z - f z|) + ∫ z in closedBall x r, |f z - c| := by
  let S := ball y (r/2)
  have hsx : S ⊆ closedBall x r := by
    intro z hz
    exact mem_closedBall.mpr (by linarith [dist_triangle z y x,mem_ball.mp hz,mem_ball.mp hy])
  have hsR := hsx.trans hR
  have hi := (hf.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have h₁ : IntegrableOn (fun z => |u z - f z|) (ball 0 R) volume := (hu.sub hi).abs
  have hc : IntegrableOn (fun _ : Y => c) (closedBall x r) volume :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have h₂ : IntegrableOn (fun z => |f z - c|) (closedBall x r) volume :=
    ((hf.integrableOn_isCompact (isCompact_closedBall x r)).sub hc).abs
  have hvol : volume.real (ball x (r/2)) = volume.real S := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume x (half_pos hr),
      Measure.addHaar_ball_of_pos volume y (half_pos hr)]
  calc
    _ ≤ ∫ z in S, u z - c := by
      rw [integral_sub (hu.mono_set hsR) (hc.mono_set hsx),
        setIntegral_const, smul_eq_mul, hvol, mul_sub]
      exact sub_le_sub hs le_rfl
    _ ≤ ∫ z in S, |u z - f z| + |f z - c| := by
      apply integral_mono ((hu.mono_set hsR).sub (hc.mono_set hsx))
        ((h₁.mono_set hsR).add (h₂.mono_set hsx))
      exact fun z => (le_abs_self _).trans (abs_sub_le _ (f z) _)
    _ ≤ _ := by
      rw [integral_add (h₁.mono_set hsR) (h₂.mono_set hsx)]
      exact add_le_add
        (setIntegral_mono_set h₁ (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall fun _ h => hsR h))
        (setIntegral_mono_set h₂ (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall fun _ h => hsx h))

variable {p : ℕ → Space ι → ℝ} {f : Space ι → ℝ}
variable (hk : 1 ≤ k)
    (hp : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, window k (0 : Space ι) R (p i))
    (hi : LocallyIntegrable f volume)
    (hl : ∀ R : ℝ, 0 < R → Tendsto (fun i => ∫ y in ball 0 R, |p i y - f y|) atTop (𝓝 0))

include hk hp hi hl in
theorem window_relaxed_bound (x : Y) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    relaxed p x ≤ ↑(c + (volume.real (ball x (r/2)))⁻¹ *
      ∫ z in closedBall x r, |f z - c|) := by
  let R := dist x 0 + r + 1
  have hR : 0 < R := by unfold R; positivity
  have hsub : closedBall x r ⊆ ball 0 R := by
    intro z hz
    exact mem_ball.mpr (by unfold R; linarith [dist_triangle z x 0,mem_closedBall.mp hz])
  let V := volume.real (ball x (r/2))
  have hv : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos volume x (half_pos hr)).ne' measure_ball_lt_top.ne
  let A := ∫ z in closedBall x r, |f z - c|
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real h
  have hb₁ : c + V⁻¹ * A < b := EReal.coe_lt_coe_iff.mp hb
  have hb₂ : 0 < V * (b-c) - A :=
    sub_pos.mpr ((inv_mul_lt_iff₀ hv).mp (by linarith only [hb₁] : V⁻¹ * A < b-c))
  apply hb'.not_ge
  apply relaxed_le
  refine ⟨ball x (r/2),ball_mem_nhds _ (half_pos hr),?_⟩
  filter_upwards [hp (R+1) (by positivity), (hl R hR).eventually_lt_const hb₂] with i hw herr y hy
  have hcont : ContinuousOn (p i) (closedBall 0 R) := fun z hz =>
    (hw z (closedBall_subset_ball (lt_add_one R) hz)).1.continuousAt.continuousWithinAt
  have hu : IntegrableOn (p i) (ball 0 R) volume :=
    (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hw' : window k y (r/2+1) (p i) := by
    intro z hz
    apply hw
    apply mem_ball.mpr
    unfold R
    linarith [dist_triangle z y x,dist_triangle z x 0,mem_ball.mp hz,mem_ball.mp hy]
  have hs := window_submean hk hw' (half_pos hr) (lt_add_one _)
  have hest : V * (p i y - c) ≤ (∫ z in ball 0 R, |p i z - f z|) + A :=
    oscillation_bound hr hy hsub hu hi hs c
  have hle : p i y - c ≤ b - c := le_of_mul_le_mul_left (by linarith only [hest,herr]) hv
  linarith only [hle]

include hk hp hi hl in
theorem window_relaxed_finite (x : Y) : relaxed p x ≠ ⊤ :=
  ((window_relaxed_bound hk hp hi hl x one_pos 0).trans_lt (EReal.coe_lt_top _)).ne

include hk hp hi hl in
theorem window_relaxed_ae : ∀ᵐ x ∂volume, relaxed p x = ↑(f x) := by
  let v := Besicovitch.vitaliFamily (volume : Measure Y)
  filter_upwards [window_relaxed_lower hp hi hl, v.ae_tendsto_average_norm_sub hi]
    with x hlo hx
  refine le_antisymm ?_ hlo
  let C := (2:ℝ)^Module.finrank ℝ Y
  have ht := ((hx.comp (Besicovitch.tendsto_filterAt volume x)).const_mul C).const_add (f x)
  simp only [mul_zero, add_zero] at ht
  apply ge_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp ht)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  have hvol : volume.real (closedBall x r) = C * volume.real (ball x (r/2)) := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall volume x hr'.le,
      Measure.addHaar_ball_of_pos volume x (half_pos hr'), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    unfold C
    rw [← mul_assoc, ← mul_pow, show 2 * (r / 2) = r by ring]
  simp only [Function.comp_apply, Real.norm_eq_abs, setAverage_eq, smul_eq_mul,hvol]
  have hC : 0 < C := by unfold C; positivity
  convert window_relaxed_bound hk hp hi hl x hr' (f x) using 1
  congr 2
  rw [mul_inv,← mul_assoc,← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul]

end Hessian.Reg
