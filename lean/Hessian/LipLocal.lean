import Hessian.LipLocalMean

/-! An upper bound for the maximizing displacement in the envelope. The
competitors in a smaller ball provide control even for approximants with
large negative values at the center. -/
open MeasureTheory Metric Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Hessian.Reg.Perron
open Conditional Liouville.Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
local notation "Y" => Space ι
local notation "N" => Fintype.card (Unit ⊕ ι)

private theorem localize_gap {n : ℕ} {a R M c r K W : ℝ} (ha : 0 < a)
    (hR : 0 < R) (hM : 0 < M) (hc : 0 < c) (hc1 : c ≤ 1)
    (hr : r = a * (R * c)) (hrR : r ≤ R)
    (hK : K = 3 * 3^n / a^(n+1)) (hW : W = K * M / R / c^(n+2)) :
    (3*R)^n * M < r^n * (W*r - 3^n*M) := by
  have hk : 0 < K := by rw [hK]; positivity
  have hw : 0 < W := by rw [hW]; positivity
  have hp : 0 < r := by rw [hr]; positivity
  have hmain : 3 * ((3*R)^n*M) = r^n * (W*r) * c := by
    rw [hW,hK,hr,mul_pow,mul_pow,mul_pow,pow_succ,pow_succ,pow_succ]
    field_simp
  have hsub : r^n * (3^n*M) ≤ (3*R)^n * M := by
    calc
      _ ≤ R^n * (3^n*M) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hp.le hrR _) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hbig := hmain.le.trans (mul_le_of_le_one_right
    (by positivity : 0 ≤ r^n * (W*r)) hc1)
  rw [mul_sub]
  linarith only [hbig,hsub, show 0 < (3*R)^n * M by positivity]

/-- A sufficiently large coefficient makes the displacement small relative
to R times the boundary weight. The same coefficient works for every
approximant whose mean absolute value is bounded by M. -/
theorem localize (hk : 1 ≤ k) (_hkn : k ≤ N) {J θ : ℝ} (hJ : 0 < J) (ht : 0 < θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R M : ℝ, 0 < R → 0 < M → ∀ h : Y → ℝ, ContDiff ℝ ∞ h →
      (∀ z, Chain.Admissible k (D2 h z)) → Liouville.mean volume h (3*R) ≤ M →
      ∀ x ∈ ball (0 : Y) R, ∀ y ∈ closedBall (0 : Y) (2*R),
      IsMaxOn (fun z => h z - cost R (K*M) J x (dist z x)) (closedBall 0 (2*R)) y →
      y ∈ ball (0 : Y) (2*R) ∧ dist y x ≤ θ * (R * chi R x) := by
  let a := min θ 1 / 4
  have ha : 0 < a := div_pos (lt_min ht zero_lt_one) (by norm_num)
  have ha1 : 4*a ≤ 1 := by unfold a; linarith [min_le_right θ (1:ℝ)]
  have hat : 4*a ≤ θ := by unfold a; linarith [min_le_left θ (1:ℝ)]
  let K := 3 * 3^N / a^(N+1)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro R M hR hM h hh had hm x hx y hy hmax
  have hc : 0 < chi R x := by
    have hx' : ‖x‖ < R := by simpa using mem_ball.mp hx
    exact sub_pos.mpr ((div_lt_one (sq_pos_of_pos hR)).mpr
      (sq_lt_sq' (by linarith [norm_nonneg x]) hx'))
  have hc1 : chi R x ≤ 1 := sub_le_self _ (by positivity)
  let r := a * (R * chi R x)
  have hr : 0 < r := by unfold r; positivity
  have hr4 : 4*r ≤ R := by
    rw [show 4*r = 4*a*(R*chi R x) by unfold r; ring]
    exact (mul_le_of_le_one_left (by positivity) ha1).trans
      (mul_le_of_le_one_right hR.le hc1)
  have hsub : ball x r ⊆ ball 0 (2*R) := fun z hz =>
    mem_ball.mpr (by linarith [dist_triangle z x 0,mem_ball.mp hx,mem_ball.mp hz])
  let W := weight R (K*M) x
  have hw : 0 < W := by unfold W weight; positivity
  have hb : 0 < bend R (K*M) J x := div_pos (mul_pos hJ hw) (mul_pos hR hc)
  have hup : h y ≤ 3^N * M := (localize_max_bound hk hR hh had hy).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))
  have hd : dist y x ≤ 4*r := by
    by_contra! hfar
    have hyc : 2*(W*r) ≤ cost R (K*M) J x (dist y x) := by
      refine le_trans ?_ (le_max_left _ _)
      change 2*(W*r) ≤ W * dist y x / 2
      linarith only [mul_le_mul_of_nonneg_left hfar.le hw.le]
    have hlo : ∀ z ∈ ball x r, W*r - 3^N*M ≤ |h z| := by
      intro z hz
      have hzc : cost R (K*M) J x (dist z x) ≤ W*r := by
        have hp := mul_le_mul_of_nonneg_left (mem_ball.mp hz).le hw.le
        exact max_le (by change W * dist z x / 2 ≤ W*r; linarith [mul_pos hw hr])
          ((sub_le_self _ (mul_nonneg hb.le (sq_nonneg _))).trans hp)
      have hz' : h z - cost R (K*M) J x (dist z x) ≤
          h y - cost R (K*M) J x (dist y x) := hmax (ball_subset_closedBall (hsub hz))
      linarith only [hz',hyc,hzc,hup,neg_le_abs (h z)]
    have he := localize_min_bound hr (by positivity : 0 < 3*R) hh.continuous
      (hsub.trans (ball_subset_ball (by linarith))) hlo
    exact (localize_gap (n := N) ha hR hM hc hc1 (r := r) rfl (by linarith)
      (K := K) rfl (W := W) rfl).not_ge
        (he.trans (mul_le_mul_of_nonneg_left hm (by positivity)))
  refine ⟨mem_ball.mpr (by linarith [dist_triangle y x 0,mem_ball.mp hx]),hd.trans ?_⟩
  unfold r
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hat (by positivity)

end Hessian.Reg.Perron
