import Hessian.WindowLp

/-! Transfer local compactness of smooth functions to graphs on expanding
balls. The limits in the conclusion use normalized volume. -/
open MeasureTheory Metric Set Filter Topology
noncomputable section
namespace Hessian.Reg
open Conditional Zoom
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "B" => ball (0 : Space ι)
variable {p u : ℕ → Space ι → ℝ}

theorem window_bounds
    (hp : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, window k 0 R (p i))
    (hi : ∀ l i, Integrable (u i) (balls volume l))
    (hb : ∀ l, ∃ C : ℝ, ∀ᶠ i in atTop, (∫ y, |u i y| ∂balls volume l) ≤ C)
    (he : ∀ R : ℝ, 0 < R → Tendsto (fun i => ∫ x in B R, |p i x-u i x|) atTop (𝓝 0))
    (R : ℝ) (hr : 0 < R) :
    ∃ C : ℝ, ∀ᶠ i in atTop, (∫ x in B R, |p i x|) ≤ C := by
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
  obtain ⟨C,hC⟩ := hb l
  refine ⟨1 + volume.real (B (2^l)) * C,?_⟩
  filter_upwards [hC,(he R hr).eventually_lt_const zero_lt_one,
    hp (R+1) (by linarith)] with i hci hei hpi
  have ha := (dyadic_int l).mp (hi l i)
  have ht := abs_triangle (window_integrable hpi (show R < R+1 by linarith))
    (ha.mono_set (ball_subset_ball hl.le))
    (integrableOn_const (C := (0:ℝ)) measure_ball_lt_top.ne)
  simp only [sub_zero] at ht
  refine ht.trans (add_le_add hei.le ?_)
  refine le_trans (setIntegral_mono_set ha.abs (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ hx => ball_subset_ball hl.le hx)) ?_
  rw [dyadic_eq]
  exact mul_le_mul_of_nonneg_left hci measureReal_nonneg

theorem window_transfer
    (hp : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, window k 0 R (p i))
    (hi : ∀ l i, Integrable (u i) (balls volume l))
    (he : ∀ R : ℝ, 0 < R → Tendsto (fun i => ∫ x in B R, |p i x-u i x|) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (h : ∀ R : ℝ, 0 < R → Tendsto (fun z : ℕ × ℕ =>
      ∫ x in B R, |p (φ z.1) x - p (φ z.2) x|) atTop (𝓝 0)) :
    ∃ f : Y → ℝ, Measurable f ∧ Rescaling.LocalL1 (balls volume) (u ∘ φ) f := by
  apply complete_local (fun l i => hi l (φ i))
  intro l
  let R := (2:ℝ)^l
  have hr : 0 < R := by unfold R; positivity
  have he' := (he R hr).comp hφ.tendsto_atTop
  have fst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have snd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hh := ((he'.comp fst).add (h R hr)).add (he'.comp snd)
  simp only [zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  have hpi : ∀ᶠ i in atTop, IntegrableOn (p (φ i)) (B R) volume :=
    (hφ.tendsto_atTop.eventually (hp (R+1) (by linarith))).mono fun _ hw =>
      window_integrable hw (by linarith)
  filter_upwards [fst.eventually hpi,snd.eventually hpi] with z ha hb
  have ha' := (dyadic_int l).mp (hi l (φ z.1))
  have hb' := (dyadic_int l).mp (hi l (φ z.2))
  have h₁ := abs_triangle ha' ha hb
  simp_rw [abs_sub_comm (u (φ z.1) _) (p (φ z.1) _)] at h₁
  exact (abs_triangle ha' hb hb').trans (add_le_add h₁ le_rfl)

end Hessian.Reg
