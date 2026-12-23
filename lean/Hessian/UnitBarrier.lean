import Hessian.UnitBarrierShift

/-! A strict subsolution for the ball problem and a two-sided boundary estimate.
The constants are uniform for right-hand sides bounded above. -/
open Metric Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Reg
open Conditional Liouville.Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "X" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

omit [DecidableEq ι] in
def barrier (f : X → ℝ) (t : ℝ) (y : X) : ℝ :=
  f y + t / 2 * (‖y‖^2 - 1)

omit [DecidableEq ι] in
theorem barrier_trace (f : X → ℝ) (t : ℝ) (y : X) (hy : y ∈ sphere 0 1) :
    barrier f t y = f y := by
  simp [barrier, ← dist_zero_right y, mem_sphere.mp hy]

omit [DecidableEq ι] in
theorem barrier_smooth {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    ContDiff ℝ ∞ (barrier f t) :=
  hf.add (contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const))

theorem barrier_D2 {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) (y : X) :
    D2 (barrier f t) y = D2 f y + t • 1 := by
  let q := fun z : X => t / 2 * (‖z‖^2 - 1)
  have hq : ContDiff ℝ ∞ q :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)
  have hy : y ∈ ball (0 : X) (‖y‖ + 1) := by simp
  change D2 (f + q) y = _
  rw [Liouville.Euclidean.add hf.contDiffOn hq.contDiffOn hy, radial_D2]

/-- A smooth strict subsolution with the prescribed trace, with simultaneous
strict inequalities in all orders. The inequalities hold on the closed ball. -/
theorem strict_subsolution (hkn : k ≤ N) {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ∃ t : ℝ, 0 < t ∧ smooth k 1 (barrier f t) ∧
      (∀ y ∈ sphere 0 1, barrier f t y = f y) ∧
      ∀ y ∈ closedBall 0 1, ∀ j : ℕ, 1 ≤ j → j ≤ k → |c| < op j (barrier f t) y := by
  have h₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  have hA : Continuous (D2 f) := by
    apply continuous_matrix
    intro i j
    exact (h₂.continuous.clm_apply continuous_const).clm_apply continuous_const
  obtain ⟨t,ht,h⟩ := uniform_large_shift (isCompact_closedBall 0 1) hkn hA c
  have hb := barrier_smooth hf t
  have he (y : X) (hy : y ∈ closedBall 0 1) (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
      |c| < op j (barrier f t) y := by
    rw [op,barrier_D2 hf]
    exact h y hy j hj hjk
  refine ⟨t,ht,⟨hb.continuous.continuousOn,hb.contDiffOn,?_⟩,barrier_trace f t,he⟩
  intro y hy
  refine ⟨?_,fun j hj hjk => (abs_nonneg c).trans
    (he y (ball_subset_closedBall hy) j hj hjk).le⟩
  ext i j
  exact hb.contDiffAt.isSymmSndFDerivAt (by simp) _ _

/-- A strict subsolution for a continuous right-hand side on the closed ball. -/
theorem strict_subsolution_for (hk : 1 ≤ k) (hkn : k ≤ N)
    {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContinuousOn g (closedBall 0 1)) :
    ∃ u : X → ℝ, ContDiff ℝ ∞ u ∧ smooth k 1 u ∧
      (∀ y ∈ sphere 0 1, u y = f y) ∧ (∀ y ∈ closedBall 0 1, g y < op k u y) := by
  obtain ⟨c,hc⟩ := (isCompact_closedBall 0 1).bddAbove_image hg
  obtain ⟨t,_,hu,hb,he⟩ := strict_subsolution hkn hf c
  exact ⟨_,barrier_smooth hf t,hu,hb,fun y hy =>
    lt_of_le_of_lt ((hc ⟨y,hy,rfl⟩).trans (le_abs_self c)) (he y hy k hk le_rfl)⟩

/-- Smooth lower and upper barriers for the normalized equation. The
upper barrier has strictly negative Laplacian throughout the ball. -/
theorem unit_barriers (hk : 1 ≤ k) (hkn : k ≤ N) {f : X → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ u v : X → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      (∀ y ∈ sphere 0 1, u y = f y ∧ v y = f y) ∧
      (∀ y ∈ ball 0 1, Chain.Admissible k (D2 u y) ∧ 1 ≤ op k u y) ∧
      (∀ y ∈ ball 0 1, op 1 v y < 0) := by
  obtain ⟨t,_,hu,hut,hs⟩ := strict_subsolution hkn hf 1
  obtain ⟨s,_,_,hvt,hv⟩ := strict_subsolution hkn hf.neg 0
  let w := barrier (-f) s
  refine ⟨barrier f t,-w,barrier_smooth hf t,(barrier_smooth hf.neg s).neg,?_,?_,?_⟩
  · intro y hy
    exact ⟨hut y hy,by rw [Pi.neg_apply,show w y = (-f) y from hvt y hy,Pi.neg_apply,neg_neg]⟩
  · intro y hy
    exact ⟨hu.2.2 y hy,(le_abs_self _).trans (hs y (ball_subset_closedBall hy) k hk le_rfl).le⟩
  · intro y hy
    have hd : fderiv ℝ (-w) = -fderiv ℝ w := funext fun _ => fderiv_neg
    have he : D2 (-w) y = -D2 w y := by
      unfold D2
      rw [hd,fderiv_neg]
      rfl
    have hx : 0 < op 1 w y :=
      (abs_nonneg _).trans_lt (hv y (ball_subset_closedBall hy) 1 le_rfl hk)
    rw [op, Sigma.sigma_one] at hx
    rw [op, he, Sigma.sigma_one, Matrix.trace_neg]
    exact neg_lt_zero.mpr hx

end Hessian.Reg

