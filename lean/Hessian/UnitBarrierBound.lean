import Hessian.UnitBarrier

/-! A two-sided bound for admissible solutions with a fixed trace. -/
open Metric Set
open scoped ContDiff
noncomputable section
namespace Hessian.Reg
open Conditional Liouville.Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "X" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

private theorem smooth_add {u v : X → ℝ} (hkn : k ≤ N) (hu : smooth k 1 u)
    (hv : smooth k 1 v) : smooth k 1 (u + v) := by
  refine ⟨hu.1.add hv.1,hu.2.1.add hv.2.1, fun y hy => ?_⟩
  rw [Liouville.Euclidean.add hu.2.1 hv.2.1 hy]
  exact (hu.2.2 y hy).add (hv.2.2 y hy) (ConeAddition.mixed hkn)

private theorem maximum_zero (hk : 1 ≤ k) (hkn : k ≤ N) {p : X → ℝ}
    (hp : smooth k 1 p) (hb : ∀ y ∈ sphere 0 1, p y = 0) :
    ∀ y ∈ ball 0 1, p y ≤ 0 := by
  have hz (y : X) : D2 (fun _ => 0) y = 0 := by
    ext i j
    simp [D2]
  have hs (j : ℕ) (hj : 1 ≤ j) : sigma j (0 : Mat N) = 0 := by
    have h := Chain.sigma_smul j (1 : Mat N) (0 : ℝ)
    simpa [zero_pow (by omega : j ≠ 0)] using h
  have hq : smooth k 1 (fun _ : X => 0) := by
    refine ⟨continuousOn_const,contDiffOn_const,fun y _ => ?_⟩
    rw [hz]
    exact ⟨by simp,fun j hj _ => (hs j hj).ge⟩
  refine comparison hk hkn 1 zero_lt_one p _ hp hq (fun y hy => (hb y hy).le) ?_
  intro y hy
  rw [op,hz,hs k hk]
  exact (hp.2.2 y hy).2 k hk le_rfl

/-- Fixed smooth boundary data admit one estimate for all admissible smooth
solutions with right-hand side bounded above by c. For the upper estimate
we apply the maximum principle to p plus a barrier with trace −f. -/
theorem barrier_estimate (hk : 1 ≤ k) (hkn : k ≤ N) {f : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : X → ℝ, smooth k 1 p →
      (∀ y ∈ sphere 0 1, p y = f y) → (∀ y ∈ ball 0 1, op k p y ≤ c) →
      ∀ y ∈ closedBall 0 1, |p y - f y| ≤ C * (1 - ‖y‖^2) := by
  obtain ⟨t,ht,hu,hut,hs⟩ := strict_subsolution hkn hf c
  obtain ⟨s,hs',hv,hvt,_⟩ := strict_subsolution hkn hf.neg 0
  refine ⟨(t+s)/2,by positivity,fun p hp hb he y hy => ?_⟩
  have ha : 0 ≤ 1 - ‖y‖^2 := by
    have hn := mem_closedBall.mp hy
    rw [dist_zero_right] at hn
    nlinarith [norm_nonneg y]
  rcases (mem_closedBall.mp hy).lt_or_eq with hy'|hy'
  · have hi := mem_ball.mpr hy'
    have h₁ := comparison hk hkn 1 zero_lt_one _ p hu hp
      (fun z hz => (hut z hz).le.trans (hb z hz).ge)
      (fun z hz => (he z hz).trans ((le_abs_self c).trans
        (hs z (ball_subset_closedBall hz) k hk le_rfl).le)) y hi
    have h₂ := maximum_zero hk hkn (smooth_add hkn hp hv) (by
      intro z hz
      rw [Pi.add_apply,hb z hz,hvt z hz,add_neg_cancel]) y hi
    simp only [Pi.add_apply,barrier] at h₁ h₂
    exact abs_le.mpr ⟨by linarith [mul_nonneg hs'.le ha],by linarith [mul_nonneg ht.le ha]⟩
  · rw [hb y (mem_sphere.mpr hy'),sub_self,abs_zero]
    exact mul_nonneg (by positivity) ha

end Hessian.Reg
