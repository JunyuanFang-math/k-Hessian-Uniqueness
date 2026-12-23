import Hessian.EstUpper
import Hessian.EstTransfer
import Hessian.ApproxDecreasing
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Monotonicity of smooth radial averages of an entire admissible function.
For any two radii a single decreasing approximation is needed only on the
larger closed ball. The representative in the integrals is real-valued and
agrees almost everywhere with the upper semicontinuous representative. -/

open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace Hessian.Reg
open TW2Bridge

variable {n k : ℕ}
local notation "X" => TW2.Space n
local notation "Ω" => (Set.univ : Set (Point n))
variable {f : TW2.Space n → ℝ} {u : FieldOn (Set.univ : Set (Point n))}

theorem scaled_ae {p : X → Prop} (h : ∀ᵐ z ∂volume, p z) (x : X) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ z ∂volume, p (x + t • z) :=
  (Measure.quasiMeasurePreserving_smul volume ht.ne').ae
    ((quasiMeasurePreserving_add_left volume x).ae h)

theorem scale_mem (x : X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {z : X}
    (hz : z ∈ closedBall (0 : X) 1) : x + s • z ∈ closedBall x t := by
  rw [mem_closedBall, dist_zero_right] at hz
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hs]
  exact (mul_le_of_le_one_right hs hz).trans hst

theorem wt_integrable (hi : LocallyIntegrable f volume) (r : ℝ) (x : X) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun z : X => TW2.transition.q r z * f (x + t • z)) (closedBall (0 : X) 1) volume := by
  have hi' := (hi.integrableOn_isCompact (isCompact_closedBall x t)).integrable_indicator
    measurableSet_closedBall
  refine IntegrableOn.continuousOn_mul (TW2.transition.cq r).continuousOn ?_
    (isCompact_closedBall _ _)
  refine (((hi'.comp_add_left x).comp_smul ht.ne').integrableOn).congr_fun ?_
    measurableSet_closedBall
  exact fun z hz => indicator_of_mem (scale_mem x ht.le le_rfl hz) _

/-- In Euclidean coordinates one local smooth sequence works on the entire
closed ball on which the two averages are taken. -/
private theorem window (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Phi k u) (x : X) (t : ℝ) :
    ∃ v : ℕ → X → ℝ, (∀ i, ContDiff ℝ 2 (v i)) ∧
      (∀ i, ∀ y ∈ closedBall x t, 0 ≤ TW2.F 1 (v i) y) ∧
      (∀ y ∈ closedBall x t, Antitone fun i => v i y) ∧
      ∀ y ∈ closedBall x t, Tendsto (fun i => (v i y : EReal)) atTop
        (𝓝 (u ⟨coord n y, mem_univ _⟩)) := by
  let K := chart Ω ⁻¹' closedBall x t
  have hK : IsCompact K := chart_compact isOpen_univ (isCompact_closedBall x t)
    (fun _ _ => mem_univ _)
  obtain ⟨a, ha, hc, hm, hl⟩ := TW2.decreasing_approximation hk hkn isOpen_univ hu K hK
  have he (y : X) (hy : y ∈ closedBall x t) : (⟨coord n y, mem_univ _⟩ : Ω) ∈ K := by
    simpa only [K, mem_preimage, chart, ContinuousLinearEquiv.symm_apply_apply] using hy
  refine ⟨fun i => a i ∘ coord n, fun i => ((ha i).of_le (by simp)).comp (coord n).contDiff,
    ?_, fun y hy => hm _ (he y hy), fun y hy => hl _ (he y hy)⟩
  intro i y hy
  rw [F_comp]
  exact hc i _ (he y hy) 1 le_rfl hk

private theorem real_tendsto {g : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun i => (g i : EReal)) atTop (𝓝 (a : EReal))) :
    Tendsto g atTop (𝓝 a) := by
  simpa only [Function.comp_def, EReal.toReal_coe] using
    (EReal.tendsto_toReal (EReal.coe_ne_top a) (EReal.coe_ne_bot a)).comp h

/-- The two endpoint functions dominate the integrands. -/
private theorem window_limit (hf : ∀ᵐ x ∂volume, u ⟨coord n x, mem_univ _⟩ = (f x : EReal))
    (hi : LocallyIntegrable f volume) {v : ℕ → X → ℝ} (hv : ∀ i, ContDiff ℝ 2 (v i))
    {x : X} {t : ℝ} (hm : ∀ y ∈ closedBall x t, Antitone fun i => v i y)
    (hl : ∀ y ∈ closedBall x t, Tendsto (fun i => (v i y : EReal)) atTop
      (𝓝 (u ⟨coord n y, mem_univ _⟩)))
    (r : ℝ) {s : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    Tendsto (fun i => TW2.meanAt r (v i) x s) atTop (𝓝 (TW2.meanAt r f x s)) := by
  let w (g : X → ℝ) (z : X) := TW2.transition.q r z * g (x + s • z)
  let K := closedBall (0 : X) 1
  have hw (i) : Integrable (w (v i)) (volume.restrict K) :=
    wt_integrable (hv i).continuous.locallyIntegrable r x hs
  have hwf : Integrable (w f) (volume.restrict K) := wt_integrable hi r x hs
  have hlim : ∀ᵐ z ∂volume.restrict K, Tendsto (fun i => w (v i) z) atTop (𝓝 (w f z)) := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (scaled_ae hf x hs)] with z hz h
    have hl' := hl _ (scale_mem x hs.le hst hz)
    rw [h] at hl'
    exact (real_tendsto hl').const_mul _
  refine tendsto_integral_of_dominated_convergence
    (fun z => ‖w f z‖ + ‖w (v 0) z‖)
    (fun i => (hw i).aestronglyMeasurable) (hwf.norm.add (hw 0).norm) ?_ hlim
  intro i
  filter_upwards [hlim, ae_restrict_mem measurableSet_closedBall] with z hz hz'
  have hmono : Antitone fun j => w (v j) z := fun _ _ hh =>
    mul_le_mul_of_nonneg_left (hm _ (scale_mem x hs.le hst hz') hh) (TW2.weight_nonneg r z)
  have ha : w f z ≤ w (v i) z :=
    le_of_tendsto hz ((eventually_ge_atTop i).mono fun _ h => hmono h)
  have hb : w (v i) z ≤ w (v 0) z := hmono (Nat.zero_le i)
  simp only [Real.norm_eq_abs]
  exact abs_le.mpr ⟨(neg_le_neg (le_add_of_nonneg_right (abs_nonneg _))).trans
    ((neg_abs_le _).trans ha), hb.trans ((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _)))⟩

/-- Radial averages are nondecreasing in their scale at every center,
including a pole of the representative. -/
theorem mean_mono (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Phi k u)
    (hf : ∀ᵐ x ∂volume, u ⟨coord n x, mem_univ _⟩ = (f x : EReal))
    (hi : LocallyIntegrable f volume) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (x : X) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    TW2.meanAt r f x s ≤ TW2.meanAt r f x t := by
  have ht := hs.trans_le hst
  obtain ⟨v,hv,hΔ,hm,hl⟩ := window hk hkn hu x t
  apply le_of_tendsto_of_tendsto' (window_limit hf hi hv hm hl r hs hst)
    (window_limit hf hi hv hm hl r ht le_rfl)
  intro i
  have h := TW2.meanAt_mono (hv i) hr hr1 x ht
    (fun _ ha _ hz => hΔ i _ (scale_mem x ha.1 ha.2 hz))
  exact h ⟨hs.le,hst⟩ (right_mem_Icc.mpr ht.le) hst

/-- At every point where the representative equals the specified finite
value, the average is bounded below by that value times the mass. -/
theorem mean_lower (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Phi k u)
    (hf : ∀ᵐ x ∂volume, u ⟨coord n x, mem_univ _⟩ = (f x : EReal))
    (hi : LocallyIntegrable f volume) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (x : X) {a : ℝ} (hx : u ⟨coord n x, mem_univ _⟩ = (a : EReal)) {t : ℝ} (ht : 0 < t) :
    (∫ z in closedBall (0 : X) 1, TW2.transition.q r z) * a ≤ TW2.meanAt r f x t := by
  obtain ⟨v,hv,hΔ,hm,hl⟩ := window hk hkn hu x t
  have hx' := hl x (mem_closedBall_self ht.le)
  rw [hx] at hx'
  apply le_of_tendsto_of_tendsto' ((real_tendsto hx').const_mul _)
    (window_limit hf hi hv hm hl r ht le_rfl)
  intro i
  exact TW2.mean_lower (hv i) hr hr1 x ht
    (fun _ ha _ hz => hΔ i _ (scale_mem x ha.1 ha.2 hz))

end Hessian.Reg
