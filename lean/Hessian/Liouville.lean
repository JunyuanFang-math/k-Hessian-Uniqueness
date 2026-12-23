import Hessian.Oscillation
import Hessian.Chain
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
namespace Hessian.Liouville
open Oscillation

/-! Lemma 4.3 from the smooth Dirichlet theorem and interior estimates.
We use a second zero-boundary Dirichlet solution (with constant right-hand
side) in place of the explicit quadratic barrier. Passing to a subsequence
almost everywhere lets us apply the gradient estimate without distribution
theory. The generic part applies to any admissible operator with these inputs. -/

section Limits
variable {X : Type*} [MeasurableSpace X] {P : Measure X}
    {u : X → ℝ} {f : ℕ → X → ℝ}

theorem subsequence (hu : Integrable u P) (hf : ∀ i, Integrable (f i) P)
    (ht : Tendsto (fun i => ∫ y, |f i y - u y| ∂P) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ y ∂P, Tendsto (fun i => f (φ i) y) atTop (𝓝 (u y)) := by
  apply TendstoInMeasure.exists_seq_tendsto_ae
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have h (i : ℕ) : eLpNorm (f i - u) 1 P =
      ENNReal.ofReal (∫ y, |f i y - u y| ∂P) := by
    rw [eLpNorm_one_eq_lintegral_eNorm ((hf i).sub hu).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm ((hf i).sub hu)]
    simp [Real.norm_eq_abs]
  simp_rw [h]
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht

theorem small_of_pow {k : ℕ} {s b : ℕ → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hb : Tendsto b atTop (𝓝 0))
    (hle : ∀ i, s i ^ k ≤ b i) : Tendsto s atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (hs i), ?_⟩
  intro a ha
  filter_upwards [hb.eventually_lt_const (pow_pos ha k)] with i hi
  exact lt_of_pow_lt_pow_left₀ k ha.le ((hle i).trans_lt hi)

theorem squeeze_l1 {m z q : ℕ → X → ℝ} (hu : Integrable u P)
    (hf : ∀ i, Integrable (f i) P) (hm : ∀ i, Integrable (m i) P)
    (hz : ∀ i, Integrable (z i) P) (hq : ∀ i, Integrable (q i) P)
    (hcmp : ∀ i, ∀ᵐ y ∂P, f i y + z i y ≤ m i y ∧ m i y + q i y ≤ f i y)
    (ht : Tendsto (fun i => ∫ y, |m i y - u y| ∂P) atTop (𝓝 0))
    (hzt : Tendsto (fun i => ∫ y, |z i y| ∂P) atTop (𝓝 0))
    (hqt : Tendsto (fun i => ∫ y, |q i y| ∂P) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ y, |f i y - u y| ∂P) atTop (𝓝 0) := by
  have ht' := (ht.add hzt).add hqt
  simp only [add_zero] at ht'
  refine tendsto_const_nhds.squeeze ht' (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro i
  have h1 := ((hm i).sub hu).abs
  have h2 := (hz i).abs
  have h3 := (hq i).abs
  dsimp only
  erw [← integral_add h1 h2, ← integral_add (h1.add h2) h3]
  apply integral_mono_ae (((hf i).sub hu).abs) ((h1.add h2).add h3)
  filter_upwards [hcmp i] with y hy
  change |f i y - u y| ≤ |m i y - u y| + |z i y| + |q i y|
  apply abs_le.mpr
  constructor
  · linarith [neg_le_abs (m i y - u y), neg_le_abs (q i y), abs_nonneg (z i y), hy.2]
  · linarith [le_abs_self (m i y - u y), neg_le_abs (z i y), abs_nonneg (q i y), hy.1]

end Limits

section Interior
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
    {V : Measure Y} [V.IsAddHaarMeasure]
    {u : Y → ℝ} {C : ℝ}

def mean (V : Measure Y) (f : Y → ℝ) (R : ℝ) := ∫ x, |f x| ∂normalized V 0 R

omit [NormedSpace ℝ Y] [BorelSpace Y] [FiniteDimensional ℝ Y] [V.IsAddHaarMeasure] in
theorem mean_tendsto {f : ℕ → Y → ℝ} {R : ℝ}
    (hu : IntegrableOn u (ball 0 R) V) (hf : ∀ m, IntegrableOn (f m) (ball 0 R) V)
    (ht : Tendsto (fun m => ∫ y in ball 0 R, |f m y - u y| ∂V) atTop (𝓝 0)) :
    Tendsto (fun m => mean V (f m) R) atTop (𝓝 (mean V u R)) := by
  have h : Rescaling.LocalL1 (fun _ => V.restrict (ball 0 R)) f u :=
    ⟨fun _ => hf, fun _ => hu, fun _ => ht⟩
  simp only [mean, normalized, integral_smul_measure, smul_eq_mul]
  exact (h.abs.integrals 0).const_mul _

omit [FiniteDimensional ℝ Y] [V.IsAddHaarMeasure] in
/-- The interior gradient estimate passes to a pointwise estimate on
a set of full measure for each fixed outer ball. -/
theorem on_ball {R : ℝ} (hR : 0 < R) {f : ℕ → Y → ℝ}
    (hu : IntegrableOn u (ball 0 R) V) (hf : ∀ m, IntegrableOn (f m) (ball 0 R) V)
    (ht : Tendsto (fun m => ∫ y in ball 0 R, |f m y - u y| ∂V) atTop (𝓝 0))
    (hd : ∀ m, ∀ x ∈ ball 0 (R/2), DifferentiableAt ℝ (f m) x)
    (hg : ∀ m, ∀ x ∈ ball 0 (R/2), ‖fderiv ℝ (f m) x‖ ≤ C/R * mean V (f m) R) :
    ∃ S : Set Y, (∀ᵐ x ∂V, x ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ∈ ball 0 (R/2) → y ∈ ball 0 (R/2) →
        ‖u y - u x‖ ≤ C/R * mean V u R * ‖y-x‖ := by
  obtain ⟨φ, hφ, hh⟩ := subsequence (P := V.restrict (ball 0 R)) hu hf ht
  have he := (ae_restrict_iff' measurableSet_ball).mp hh
  refine ⟨{x | x ∈ ball 0 R → Tendsto (fun i => f (φ i) x) atTop (𝓝 (u x))}, he, ?_⟩
  intro x hx y hy hxr hyr
  have sub : ball (0 : Y) (R/2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have ht' := ((mean_tendsto hu hf ht).comp hφ.tendsto_atTop).const_mul (C/R)
  exact le_of_tendsto_of_tendsto' (((hy (sub hyr)).sub (hx (sub hxr))).norm)
    (ht'.mul_const ‖y-x‖)
    (fun i => (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
      (hd (φ i)) (hg (φ i)) hxr hyr)

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y] in
/-- Countably many radii suffice, so the exceptional null sets do not
interfere with the limit at infinity. -/
theorem constant (hg : Tendsto (fun R : ℝ => mean V u R / R) atTop (𝓝 0))
    (hb : ∀ R ≥ (1:ℝ), ∃ S : Set Y, (∀ᵐ x ∂V, x ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ∈ ball 0 (R/2) → y ∈ ball 0 (R/2) →
        ‖u y - u x‖ ≤ C/R * mean V u R * ‖y-x‖) :
    ∃ c : ℝ, ∀ᵐ x ∂V, u x = c := by
  let R := fun n : ℕ => (n:ℝ) + 1
  have hR : Tendsto R atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  choose S hS hs using fun n => hb (R n) (by simp [R])
  have ha : ∀ᵐ x ∂V, ∀ n, x ∈ S n := ae_all_iff.mpr hS
  obtain ⟨x, hx⟩ := ha.exists
  refine ⟨u x, ha.mono fun y hy => ?_⟩
  have he : Tendsto (fun n => C / R n * mean V u (R n) * ‖y - x‖) atTop (𝓝 0) := by
    have h := ((hg.comp hR).const_mul C).mul_const ‖y-x‖
    simp only [mul_zero, zero_mul] at h
    exact h.congr' (Eventually.of_forall fun i => by simp only [Function.comp_apply]; ring)
  have hv : ‖u y - u x‖ ≤ 0 := by
    apply ge_of_tendsto he
    filter_upwards [hR.eventually (eventually_gt_atTop (2 * dist x 0)),
      hR.eventually (eventually_gt_atTop (2 * dist y 0))] with n hnx hny
    exact hs n x (hx n) y (hy n) (mem_ball.mpr (by linarith)) (mem_ball.mpr (by linarith))
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hv (norm_nonneg _)))

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [V.IsAddHaarMeasure] [BorelSpace Y] in
theorem sublinear
    (hg : ∃ B : ℝ, ∀ R ≥ (1 : ℝ), mean V u R ≤ B * Real.sqrt R) :
    Tendsto (fun R : ℝ => mean V u R / R) atTop (𝓝 0) := by
  obtain ⟨B, hb⟩ := hg
  have ht := Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul B
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
    exact div_nonneg (integral_nonneg fun _ => abs_nonneg _) ht'.le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht'
    rw [Pi.inv_apply, ← Real.sqrt_div_self, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hb t ht') (zero_le_one.trans ht')

end Interior

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]

/-- The first alternative follows the manuscript. The second only
needs existence with positive constant right-hand sides, together with
a one-sided L¹ bound for two functions with identical boundary values. -/
def SolutionInputs (V : Measure Y) (k : ℕ) (F : (Y → ℝ) → Y → ℝ)
    (B : ℝ → (Y → ℝ) → Prop) : Prop :=
  (∀ R : ℝ, 0 < R → ∀ f g : Y → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    (∀ y ∈ closedBall 0 R, 0 < g y) →
    ∃ p, B R p ∧ (∀ y ∈ sphere 0 R, p y = f y) ∧ ∀ y ∈ ball 0 R, F p y = g y) ∨
  ((∀ R : ℝ, 0 < R → ∀ f : Y → ℝ, ContDiff ℝ ∞ f → ∀ c : ℝ, 0 < c →
    ∃ p, B R p ∧ (∀ y ∈ sphere 0 R, p y = f y) ∧ ∀ y ∈ ball 0 R, F p y = c) ∧
  (∀ R : ℝ, 0 < R → ∃ L : ℝ, ∀ p w, B R p → B R w → (∀ y ∈ sphere 0 R, p y = w y) →
    IntegrableOn (F p) (ball 0 R) V →
    (∫ y in ball 0 R, max (w y - p y) 0 ∂V)^k ≤ L * ∫ y in ball 0 R, F p y ∂V))

/-- Smooth right-hand sides and comparison are only needed on balls.
A denotes admissibility of the entire limit, and B that of the C²
functions on a ball. F is the smooth Hessian operator, H the limit
measure. The sequence in regularize represents standard mollification.
The final clause is weak continuity on the compact closure of each ball. -/
structure Theory (V : Measure Y) (k : ℕ) (H : (Y → ℝ) → Measure Y) (A : (Y → ℝ) → Prop) where
  F : (Y → ℝ) → Y → ℝ
  B : ℝ → (Y → ℝ) → Prop
  C : ℝ
  reg : ∀ {R : ℝ} {p}, 0 < R → B R p →
    ContinuousOn p (closedBall 0 R) ∧ (∀ y ∈ ball 0 R, DifferentiableAt ℝ p y) ∧
    (∀ y ∈ ball 0 R, 0 ≤ F p y)
  sum : ∀ {R : ℝ} {p q}, 0 < R → B R p → B R q →
    B R (p+q) ∧ ∀ y ∈ ball 0 R, F p y + F q y ≤ F (p+q) y
  comparison : ∀ {R : ℝ} {p q}, 0 < R → B R p → B R q →
    (∀ y ∈ sphere 0 R, p y ≤ q y) → (∀ y ∈ ball 0 R, F q y ≤ F p y) →
    ∀ y ∈ ball 0 R, p y ≤ q y
  dirichlet : SolutionInputs V k F B
  mass : ∀ R : ℝ, 0 < R → ∃ L : ℝ, ∀ p, B R p → (∀ y ∈ sphere 0 R, p y = 0) →
    IntegrableOn (F p) (ball 0 R) V →
    (∫ y in ball 0 R, |p y| ∂V)^k ≤ L * ∫ y in ball 0 R, F p y ∂V
  gradient : ∀ R : ℝ, 0 < R → ∀ p, B R p → ∀ c : ℝ, 0 < c →
    (∀ y ∈ ball 0 R, F p y = c) →
    ∀ y ∈ ball 0 (R/2), ‖fderiv ℝ p y‖ ≤ C/R * mean V p R
  regularize : ∀ u, A u → ∀ R : ℝ, 0 < R → IntegrableOn u (ball 0 R) V ∧
    ∃ m : ℕ → Y → ℝ, (∀ i, B R (m i) ∧ ContDiff ℝ ∞ (m i) ∧ ContDiff ℝ ∞ (F (m i))) ∧
      Tendsto (fun i => ∫ y in ball 0 R, |m i y - u y| ∂V) atTop (𝓝 0) ∧
      ∀ a : ℝ, H u (closedBall 0 R) < ENNReal.ofReal a →
        ∀ᶠ i in atTop, (∫ y in ball 0 R, F (m i) y ∂V) < a

variable [BorelSpace Y] [FiniteDimensional ℝ Y]
    {V : Measure Y} [V.IsAddHaarMeasure] {k : ℕ} {H : (Y → ℝ) → Measure Y} {A : (Y → ℝ) → Prop}

namespace Theory
variable (T : Theory V k H A)

theorem integrable {R : ℝ} (hR : 0 < R) {p : Y → ℝ} (hp : T.B R p) :
    IntegrableOn p (ball 0 R) V :=
  ((T.reg hR hp).1.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall

omit [BorelSpace Y] [FiniteDimensional ℝ Y] [V.IsAddHaarMeasure] in
theorem mass_vanish {R : ℝ} (hR : 0 < R) {p : ℕ → Y → ℝ} (hp : ∀ i, T.B R (p i))
    (hz : ∀ i, ∀ y ∈ sphere 0 R, p i y = 0)
    (hi : ∀ i, IntegrableOn (T.F (p i)) (ball 0 R) V)
    (ht : Tendsto (fun i => ∫ y in ball 0 R, T.F (p i) y ∂V) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ y in ball 0 R, |p i y| ∂V) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := T.mass R hR
  have h := ht.const_mul L
  rw [mul_zero] at h
  exact small_of_pow (k := k) (fun _ => integral_nonneg fun _ => abs_nonneg _) h
    (fun i => hL _ (hp i) (hz i) (hi i))

/-- Construct the approximations with constant right-hand side and
prove strong convergence by the two smooth comparisons. -/
theorem replacement {u : Y → ℝ} (hu : A u) (hz : H u = 0)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn u (ball 0 R) V ∧ ∃ p : ℕ → Y → ℝ, (∀ i, T.B R (p i)) ∧
      (∀ i, ∀ y ∈ ball 0 R, T.F (p i) y = 1 / ((i:ℝ) + 1)) ∧
      Tendsto (fun i => ∫ y in ball 0 R, |p i y - u y| ∂V) atTop (𝓝 0) := by
  obtain ⟨hI, m, hm, hlim, hw⟩ := T.regularize u hu R hR
  have hm' := fun i => (hm i).1
  have hFm (i : ℕ) : ContinuousOn (T.F (m i)) (closedBall 0 R) ∧
      (∀ y ∈ closedBall 0 R, 0 ≤ T.F (m i) y) := by
    have hc := (hm i).2.2.continuous
    refine ⟨hc.continuousOn, ?_⟩
    rw [← closure_ball (0:Y) hR.ne']
    exact closure_minimal (s := ball 0 R) (t := {y | 0 ≤ T.F (m i) y})
      (fun y hy => (T.reg hR (hm' i)).2.2 y hy) (isClosed_le continuous_const hc)
  have hF : Tendsto (fun i => ∫ y in ball 0 R, T.F (m i) y ∂V) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le ?_, ?_⟩
    · exact setIntegral_nonneg measurableSet_ball fun y hy => (hFm i).2 y (ball_subset_closedBall hy)
    · intro a ha
      exact hw a (by simpa only [hz, FunLike.coe_zero, Pi.zero_apply] using ENNReal.ofReal_pos.mpr ha)
  let e := fun i : ℕ => 1 / ((i:ℝ)+1)
  have he : ∀ i, 0 < e i := fun i => by unfold e; positivity
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have constsmall : Tendsto (fun i => ∫ _ in ball (0:Y) R, e i ∂V) atTop (𝓝 0) := by
    simp only [setIntegral_const, smul_eq_mul]
    simpa only [mul_zero] using he0.const_mul (V.real (ball 0 R))
  rcases T.dirichlet with D|⟨D,M⟩
  case inr =>
    choose p hp hpb hpf using fun i => D R hR (m i) (hm i).2.1 (e i) (he i)
    obtain ⟨L,hL⟩ := M R hR
    have bound {a b : ℕ → Y → ℝ} (ha : ∀ i, T.B R (a i)) (hb : ∀ i, T.B R (b i))
        (hab : ∀ i, ∀ y ∈ sphere 0 R, a i y = b i y)
        (hi : ∀ i, IntegrableOn (T.F (a i)) (ball 0 R) V)
        (ht : Tendsto (fun i => ∫ y in ball 0 R, T.F (a i) y ∂V) atTop (𝓝 0)) :
        Tendsto (fun i => ∫ y in ball 0 R, |-(max (b i y - a i y) 0)| ∂V) atTop (𝓝 0) := by
      simp only [abs_neg, abs_of_nonneg (le_max_right _ (0:ℝ))]
      have ht' := ht.const_mul L
      rw [mul_zero] at ht'
      exact small_of_pow (k := k) (fun _ => integral_nonneg fun _ => le_max_right _ _) ht'
        (fun i => hL _ _ (ha i) (hb i) (hab i) (hi i))
    have hi (i : ℕ) : IntegrableOn (T.F (m i)) (ball 0 R) V :=
      ((hFm i).1.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hpI (i : ℕ) : IntegrableOn (T.F (p i)) (ball 0 R) V :=
      (integrableOn_const measure_ball_lt_top.ne (C := e i)).congr_fun
        (fun y hy => (hpf i y hy).symm) measurableSet_ball
    have hpF : Tendsto (fun i => ∫ y in ball 0 R, T.F (p i) y ∂V) atTop (𝓝 0) :=
      constsmall.congr' (Eventually.of_forall fun i =>
        setIntegral_congr_fun measurableSet_ball (fun y hy => (hpf i y hy).symm))
    have ht := bound hm' hp (fun i y hy => (hpb i y hy).symm) hi hF
    have hs := bound hp hm' hpb hpI hpF
    have ip := fun i => T.integrable hR (hp i)
    have im := fun i => T.integrable hR (hm' i)
    refine ⟨hI,p,hp,hpf,squeeze_l1 (P := V.restrict (ball 0 R)) hI ip im
      (fun i => (((ip i).sub (im i)).sup (integrable_zero _ _ _)).neg)
      (fun i => (((im i).sub (ip i)).sup (integrable_zero _ _ _)).neg) ?_ hlim ht hs⟩
    intro i
    filter_upwards with y
    change p i y + -(max (p i y - m i y) 0) ≤ m i y ∧
      m i y + -(max (m i y - p i y) 0) ≤ p i y
    constructor
    · linarith [le_max_left (p i y - m i y) (0:ℝ)]
    · linarith [le_max_left (m i y - p i y) (0:ℝ)]
  choose p hp hpb hpf using fun i =>
    D R hR (m i) (fun _ => e i) (hm i).2.1 contDiff_const (fun _ _ => he i)
  choose q hq hqb hqf using fun i =>
    D R hR (fun _ => 0) (fun _ => e i) contDiff_const contDiff_const (fun _ _ => he i)
  choose z hz' hzb hzf using fun i =>
    D R hR (fun _ => 0) (fun y => T.F (m i) y + e i)
      contDiff_const ((hm i).2.2.add contDiff_const)
      (fun y hy => add_pos_of_nonneg_of_pos ((hFm i).2 y hy) (he i))
  have hi (i : ℕ) : IntegrableOn (T.F (m i)) (ball 0 R) V :=
    ((hFm i).1.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have heI (i : ℕ) : IntegrableOn (fun _ => e i) (ball (0:Y) R) V :=
    integrableOn_const measure_ball_lt_top.ne
  have hqt : Tendsto (fun i => ∫ y in ball 0 R, |q i y| ∂V) atTop (𝓝 0) := by
    apply T.mass_vanish hR hq hqb (fun i => (heI i).congr_fun (fun y hy => (hqf i y hy).symm) measurableSet_ball)
    apply constsmall.congr'
    exact Eventually.of_forall fun i =>
      setIntegral_congr_fun measurableSet_ball (fun y hy => (hqf i y hy).symm)
  have hzt : Tendsto (fun i => ∫ y in ball 0 R, |z i y| ∂V) atTop (𝓝 0) := by
    apply T.mass_vanish hR hz' hzb (fun i =>
      ((hi i).add (heI i)).congr_fun (fun y hy => (hzf i y hy).symm) measurableSet_ball)
    have hl := hF.add constsmall
    rw [add_zero] at hl
    apply hl.congr'
    refine Eventually.of_forall fun i => ?_
    dsimp only
    rw [← integral_add (hi i) (heI i)]
    exact setIntegral_congr_fun measurableSet_ball fun y hy => (hzf i y hy).symm
  refine ⟨hI, p, hp, hpf, squeeze_l1 (P := V.restrict (ball 0 R)) hI
    (fun i => T.integrable hR (hp i)) (fun i => T.integrable hR (hm' i))
    (fun i => T.integrable hR (hz' i)) (fun i => T.integrable hR (hq i)) ?_ hlim hzt hqt⟩
  intro i
  have h₁ := T.sum hR (hp i) (hz' i)
  have h₂ := T.sum hR (hm' i) (hq i)
  have hc₁ := T.comparison hR h₁.1 (hm' i)
    (fun y hy => by simp [hpb i y hy, hzb i y hy])
    (fun y hy => le_trans (by rw [hpf i y hy, hzf i y hy]; linarith [he i]) (h₁.2 y hy))
  have hc₂ := T.comparison hR h₂.1 (hp i)
    (fun y hy => by simp [hpb i y hy, hqb i y hy])
    (fun y hy => le_trans (by
      rw [hpf i y hy, hqf i y hy]
      exact le_add_of_nonneg_left ((hFm i).2 y (ball_subset_closedBall hy))) (h₂.2 y hy))
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact ⟨hc₁ x hx, hc₂ x hx⟩

include T in
/-- Lemma 4.3 for functions of sublinear growth in the mean. -/
theorem liouville {u : Y → ℝ} (hu : A u) (hz : H u = 0)
    (hg : Tendsto (fun R : ℝ => mean V u R / R) atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ᵐ x ∂V, u x = c := by
  apply constant (C := T.C) hg
  intro R hr
  have hR := zero_lt_one.trans_le hr
  obtain ⟨hi, p, hp, he, ht⟩ := T.replacement hu hz hR
  apply on_ball hR hi (fun i => T.integrable hR (hp i)) ht
  · intro i x hx
    exact (T.reg hR (hp i)).2.1 x (ball_subset_ball (by linarith : R/2 ≤ R) hx)
  · exact fun i => T.gradient R hR _ (hp i) _ (by positivity) (he i)

include T in
/-- Direct form of the implication used in the tangent proof. -/
theorem on_unit {u : Y → ℝ} (hu : A u) (hz : H u = 0)
    (hg : ∃ C : ℝ, ∀ R ≥ (1 : ℝ), (∫ x, |u x| ∂normalized V 0 R) ≤ C * Real.sqrt R) :
    ∃ c : ℝ, ∀ᵐ x ∂normalized V 0 1, u x = c := by
  obtain ⟨c, hc⟩ := T.liouville hu hz (sublinear hg)
  exact ⟨c, Measure.ae_smul_measure (ae_restrict_of_ae hc) _⟩

end Theory

namespace Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "X" => EuclideanSpace ℝ ι

/-- Express the Hessian in the standard coordinate directions indexed by
`Fin (Fintype.card ι)`, as in `ClassicalBounds.pull` for `Unit ⊕ ι`. -/
def D2 (f : X → ℝ) (x : X) : Mat (Fintype.card ι) :=
  Matrix.of fun i j => fderiv ℝ (fderiv ℝ f) x
    (EuclideanSpace.single ((Fintype.equivFin ι).symm i) 1)
    (EuclideanSpace.single ((Fintype.equivFin ι).symm j) 1)

def op (k : ℕ) (f : X → ℝ) (x : X) := Hessian.sigma k (D2 f x)

def smooth (k : ℕ) (R : ℝ) (f : X → ℝ) : Prop :=
  ContinuousOn f (closedBall 0 R) ∧ ContDiffOn ℝ ∞ f (ball 0 R) ∧
    ∀ y ∈ ball 0 R, Chain.Admissible k (D2 f y)

theorem op_smooth (k : ℕ) {f : X → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (op k f) := by
  have h₁ : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := h₁.fderiv_right (by simp)
  change ContDiff ℝ ∞ (fun x => op k f x)
  simp only [op, Hessian.sigma, Matrix.det_apply', Matrix.submatrix_apply, D2, Matrix.of_apply]
  apply ContDiff.sum
  intro S _
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact (h₂.clm_apply contDiff_const).clm_apply contDiff_const

theorem add {R : ℝ} {f g : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball 0 R)) (hg : ContDiffOn ℝ ∞ g (ball 0 R)) {x : X}
    (hx : x ∈ ball 0 R) : D2 (f+g) x = D2 f x + D2 g x := by
  have hi : ∀ p : X → ℝ, ContDiffOn ℝ ∞ p (ball 0 R) →
      DifferentiableAt ℝ (fderiv ℝ p) x := fun _ h =>
    ((h.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds hx)
  have he : fderiv ℝ (f+g) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact fderiv_add ((hf.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hy))
      ((hg.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hy))
  unfold D2
  rw [he.fderiv_eq, fderiv_add (hi f hf) (hi g hg)]
  rfl

/-- Smooth entire approximations and their local L¹ convergence. -/
def Approximates (k : ℕ) (u : X → ℝ) (m : ℕ → X → ℝ) :=
  (∀ i, ContDiff ℝ ∞ (m i) ∧ ∀ x, Chain.Admissible k (D2 (m i) x)) ∧
  ∀ R > 0, Tendsto (fun i => ∫ x in ball 0 R, |m i x - u x|) atTop (𝓝 0)

/-- The precise classical inputs on Euclidean balls. The class A consists of
volume representatives of entire k-convex functions. The measure H is the
associated Hessian measure. The two are parameters, as in the tangent argument.
The comparison principle is for smooth admissible functions. The smooth
Dirichlet theorem, zero-boundary estimate, and interior gradient bound are
the ball cases of [12, Theorem 3.2, (6.3), Corollary 3.4]. The last two fields
are the mollification and weak continuity results of [12, §§1–2]. -/
structure BallInputs (k : ℕ) (H : (X → ℝ) → Measure X) (A : (X → ℝ) → Prop) : Prop where
  comparison : ∀ R : ℝ, 0 < R → ∀ p q : X → ℝ, smooth k R p → smooth k R q →
    (∀ y ∈ sphere 0 R, p y ≤ q y) → (∀ y ∈ ball 0 R, op k q y ≤ op k p y) →
    ∀ y ∈ ball 0 R, p y ≤ q y
  dirichlet : SolutionInputs (volume : Measure X) k (op k) (smooth k)
  mass : ∀ R : ℝ, 0 < R → ∃ L : ℝ, ∀ p : X → ℝ, smooth k R p → (∀ y ∈ sphere 0 R, p y = 0) →
    IntegrableOn (op k p) (ball 0 R) volume →
    (∫ y in ball 0 R, |p y|)^k ≤ L * ∫ y in ball 0 R, op k p y
  gradient : ∃ C : ℝ, ∀ R : ℝ, 0 < R → ∀ p : X → ℝ, smooth k R p → ∀ c : ℝ, 0 < c →
    (∀ y ∈ ball 0 R, op k p y = c) →
    ∀ y ∈ ball 0 (R/2), ‖fderiv ℝ p y‖ ≤ C/R * mean volume p R
  mollify : ∀ u, A u →
    (∀ R : ℝ, 0 < R → IntegrableOn u (ball 0 R) volume) ∧ ∃ m, Approximates k u m
  weak : ∀ u, A u → ∀ m, Approximates k u m →
    LocalWeak (fun i => volume.withDensity (fun x => ENNReal.ofReal (op k (m i) x))) (H u)

variable {J : (EuclideanSpace ℝ ι → ℝ) → Measure (EuclideanSpace ℝ ι)}
    {P : (EuclideanSpace ℝ ι → ℝ) → Prop}

/-- Derive all abstract hypotheses from the concrete ball results and
the same mixed positivity principle used in the Hessian chain rule. -/
def BallInputs.toTheory (T : BallInputs k J P) (hk : 1 ≤ k)
    (hmix : Chain.MixedPositivity (Fintype.card ι) k) : Theory volume k J P where
  B := smooth k
  F := op k
  C := T.gradient.choose
  comparison := fun hR hp hq => T.comparison _ hR _ _ hp hq
  dirichlet := T.dirichlet
  mass := T.mass
  gradient := T.gradient.choose_spec
  reg := by
    intro R f _ hf
    exact ⟨hf.1, fun y hy =>
      (hf.2.1.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hy),
      fun y hy => (hf.2.2 y hy).2 k hk le_rfl⟩
  sum := by
    intro R f g _ hf hg
    refine ⟨⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩, ?_⟩
    · intro x hx
      rw [add hf.2.1 hg.2.1 hx]
      exact (hf.2.2 x hx).add (hg.2.2 x hx) hmix
    · intro x hx
      unfold op
      rw [add hf.2.1 hg.2.1 hx]
      exact hmix _ _ (hf.2.2 x hx) (hg.2.2 x hx) k hk le_rfl
  regularize := by
    intro u hu R hR
    obtain ⟨hi, m, hm⟩ := T.mollify u hu
    have hw := T.weak u hu m hm
    have hs (i : ℕ) := (hm.1 i).1
    have hF (i : ℕ) := op_smooth k (hs i)
    refine ⟨hi R hR, m, fun i =>
      ⟨⟨(hs i).continuous.continuousOn, (hs i).contDiffOn, fun y _ => (hm.1 i).2 y⟩,
        hs i, hF i⟩, hm.2 R hR, ?_⟩
    intro a ha
    filter_upwards [(limsup_le_iff).mp (hw.1 _ (isCompact_closedBall 0 R)) _ ha] with i hi'
    have hp (x : X) : 0 ≤ op k (m i) x := ((hm.1 i).2 x).2 k hk le_rfl
    have hj : IntegrableOn (op k (m i)) (ball 0 R) volume :=
      ((hF i).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    apply (ENNReal.ofReal_lt_ofReal_iff'.mp _).1
    rw [ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall hp),
      ← withDensity_apply _ measurableSet_ball]
    exact lt_of_le_of_lt (measure_mono ball_subset_closedBall) hi'

theorem BallInputs.liouville (T : BallInputs k J P) (hk : 1 ≤ k)
    (hmix : Chain.MixedPositivity (Fintype.card ι) k) {u : X → ℝ} (hu : P u) (hz : J u = 0)
    (hg : Tendsto (fun R : ℝ => mean volume u R / R) atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ᵐ x ∂volume, u x = c :=
  (T.toTheory hk hmix).liouville hu hz hg

end Euclidean
end Hessian.Liouville
